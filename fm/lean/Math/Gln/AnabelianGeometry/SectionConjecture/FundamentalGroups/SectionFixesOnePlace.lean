import Gln.AnabelianGeometry.SectionConjecture.FundamentalGroups.FiniteRamification

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
open scoped IntermediateField Classical Cardinal
open Filter Module NumberField IsDedekindDomain

theorem BEnd.trdeg_le {K Y L : Type} [Field K] [Field Y] [Field L] [Algebra K Y] [Algebra Y L] [Algebra K L] [IsScalarTower K Y L]
    [Algebra.IsAlgebraic Y L] (hY : IsCurve K Y) : Algebra.trdeg K L ≤ 1 := by
  obtain ⟨u, -, hu⟩ := hY.finite
  have h : Algebra.IsAlgebraic (Algebra.adjoin K {u}) Y := IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance
  rw [← trdeg_add_eq K Y (A := L), trdeg_eq_zero (R := Y) (A := L), add_zero]
  simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk K ({u} : Set Y)

theorem BEnd.eq_top {K T L : Type} [Field K] [Field T] [Field L] [Algebra K T] [Algebra K L] (h : Algebra.trdeg K L ≤ 1)
    (φ : T →ₐ[K] L) {t : T} (ht : Transcendental K t) (c : ValuationSubring L) (hc : c.comap φ.toRingHom = ⊤) : c = ⊤ := by
  let _ := φ.toRingHom.toAlgebra
  have : IsScalarTower K T L := .of_algebraMap_eq fun a => (φ.commutes a).symm
  have : Algebra.Transcendental K T := ⟨t, ht⟩
  have h0 : Algebra.trdeg T L = 0 := by
    by_contra h0
    have h1 := add_le_add (Cardinal.one_le_iff_ne_zero.2 (trdeg_pos K T).ne') (Cardinal.one_le_iff_ne_zero.2 h0)
    rw [trdeg_add_eq] at h1
    have := h1.trans h
    norm_num at this
  have := trdeg_eq_zero_iff.1 h0
  have hm (a : T) : φ.toRingHom a ∈ c.toSubring := (hc.symm ▸ trivial : a ∈ c.comap φ.toRingHom)
  let _ : Algebra T c := (φ.toRingHom.codRestrict c.toSubring hm).toAlgebra
  have : IsScalarTower T c L := .of_algebraMap_eq fun _ => rfl
  refine eq_top_iff.2 fun x _ => ?_
  have hx : IsIntegral c x := (Algebra.IsIntegral.isIntegral (R := T) x).tower_top
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hx
  exact y.2

theorem BEnd.fixes (hM : M) {K Y : Type} [Field K] [CharZero K] [Field Y] [Algebra K Y] {S : Set (ValuationSubring Y)}
    (hK : #K ≤ 𝔠) (hY : IsCurve K Y) (hS : S.Finite) (hS' : ∀ v ∈ S, IsPlace K v)
    (hn : ∃ x y : geo K Y (unr K Y S), x * y ≠ y * x) (c : ValuationSubring (unr K Y S)) (hc : c.comap (algebraMap Y _) ∈ S)
    (γ : FundamentalGroupOutside K Y S) (hγ : (stab Y c ⊓ geo K Y _).map (MulAut.conj γ).toMonoidHom = stab Y c ⊓ geo K Y _) (x) : γ x ∈ c ↔ x ∈ c := by
  have hg (g δ : FundamentalGroupOutside K Y S) (hδ : δ ∈ geo K Y (unr K Y S)) : g * δ * g⁻¹ ∈ geo K Y (unr K Y S) := by
    rw [geo, mem_fixingSubgroup_iff] at hδ ⊢
    intro y hy
    rw [mul_smul, mul_smul, hδ (g⁻¹ • y) (IsAlgebraic.algHom ((g⁻¹).restrictScalars K).toAlgHom hy), smul_inv_smul]
  have e : c.comap γ.toAlgHom.toRingHom = c := by
    refine hM.cusp K Y S _ _ hK hY hS hS' hn ?_ hc ?_
    · convert hc using 1
      ext y
      simp
    · ext δ
      have h1 : δ ∈ stab Y (c.comap γ.toAlgHom.toRingHom) ↔ γ * δ * γ⁻¹ ∈ stab Y c := by
        constructor
        · intro h y
          simpa using h (γ⁻¹ y)
        · intro h y
          simpa using h (γ y)
      have h2 : δ ∈ geo K Y (unr K Y S) ↔ γ * δ * γ⁻¹ ∈ geo K Y (unr K Y S) :=
        ⟨hg γ δ, fun h => by simpa [mul_assoc] using hg γ⁻¹ _ h⟩
      rw [Subgroup.mem_inf, h1, h2, ← Subgroup.mem_inf, ← hγ]
      rw [show γ * δ * γ⁻¹ = (MulAut.conj γ).toMonoidHom δ from rfl, Subgroup.mem_map_iff_mem (MulAut.conj γ).injective, hγ]
  exact (SetLike.ext_iff.1 e x)

theorem end_holds : End := by
  intro hL hH hE hPt hFR hM hQ hD hC _ K F _ _ _ _ hF hg ι s hs
  have hK : #K ≤ 𝔠 := by
    have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
    exact Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨X, β, hX⟩ := hE K F ι s hF hg hs
    obtain ⟨g, hg2, hT⟩ := hX.type
    obtain ⟨Y, _, _, S, hY, hS, hS', ι', α, inj, hr, hpr, hcu⟩ := hL K X g hg2 hT (fun v j res hres => by
      obtain ⟨F', _, _, i, hi⟩ := hC.ex K F (v.adicCompletion K) hF
      obtain ⟨⟨z, hz⟩, -⟩ := hPt K F ι s hF hg hs v j res hres
      obtain ⟨x, -, hx⟩ := hX.loc _ F' i j res z (hD.padic K v).1 hres hi hz
      exact ⟨F', _, _, _, hx⟩) (hFR K F ι s hF hg hs X β hX)
    have hα : Function.Surjective α := fun γ => (hr γ).2 ⟨_, rfl⟩
    have hid : Function.Injective (ContinuousMonoidHom.id (Gal K)) := fun _ _ h => h
    obtain ⟨φ, hφ⟩ := hH K F Y S ι ι' (β.comp α) hF (hM.nonAb K F hK hF hg) hY hS hS' (hX.onto.comp hα) (fun γ a b hab => by
      rw [FiniteRamification₄.over ι' hid hpr (γ := γ) (τ := X.pr (α γ)) rfl] at hab
      rw [← ι'.toRingHom.injective hab]
      exact hX.pr _ a)
    have hn : ∃ x y : geo K Y (unr K Y S), x * y ≠ y * x := by
      obtain ⟨a, b, c, hT, -⟩ := hT
      obtain ⟨P, _, _, t, -, -, x, y, hxy⟩ := hQ.nonAb _ g 1 2 a b c hT hg2 Nat.prime_two
      obtain ⟨f, -, hf, -⟩ := FiniteRamification₄.geo_onto ι' hid hr hpr
      obtain ⟨x, rfl⟩ := hf x
      obtain ⟨y, rfl⟩ := hf y
      exact ⟨x, y, fun h => hxy (by rw [← map_mul, h, map_mul])⟩
    obtain ⟨I, hI, hsec⟩ := hX.sec
    rw [hcu] at hI
    obtain ⟨_, ⟨_, ⟨c, hc, rfl⟩, rfl⟩, rfl⟩ := hI
    refine ⟨c.comap φ.toRingHom, ⟨fun h => (hS' _ hc).ne ?_, fun a => ?_⟩, fun σ x => ?_⟩
    · obtain ⟨t, ht, -⟩ := hF.finite
      have ht' : Transcendental K (algebraMap F (unr K F ∅) t) :=
        (transcendental_algebraMap_iff (algebraMap F _).injective).2 ht
      rw [BEnd.eq_top (BEnd.trdeg_le hY) φ ht' c h]
      rfl
    · have := (hS' _ hc).mem a
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at this
      simpa using this
    · obtain ⟨γ, hγ, hN⟩ := hsec σ
      obtain ⟨γ, rfl⟩ := hα γ
      have hN' : (stab Y c ⊓ geo K Y _).map (MulAut.conj γ).toMonoidHom = stab Y c ⊓ geo K Y _ := by
        apply Subgroup.map_injective (f := α.toMonoidHom) inj
        refine Eq.trans ?_ hN
        simp only [Subgroup.map_map]
        congr 1
        ext δ
        simp
      have := BEnd.fixes hM hK hY hS hS' hn c hc γ hN' (φ x)
      rw [← hφ] at this
      rw [← hγ]
      exact this
  · rintro w w' ⟨hw, h⟩ ⟨hw', h'⟩
    obtain ⟨m, hm⟩ := Ideal.exists_maximal (𝓞 K)
    let v : HeightOneSpectrum (𝓞 K) := ⟨m, hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField K)⟩
    let j : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K) := IsAlgClosed.lift
    obtain ⟨res, hres⟩ := hD.res K v j
    exact (hPt K F ι s hF hg hs v j res hres).2 w w' hw hw' h h'

end SectionsAndComplements.FunctionField₂
