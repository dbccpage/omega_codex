import Gln.AnabelianGeometry.SectionConjecture.AlmostAllPlaces.Defs
import Gln.AnabelianGeometry.SectionConjecture.Completions.DecompositionAndInertia
import Gln.AnabelianGeometry.SectionConjecture.FundamentalGroups.LocalPoints
import Gln.AnabelianGeometry.SectionConjecture.FundamentalGroups.SectionFixesOnePlace

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
open scoped IntermediateField Classical Cardinal
open Filter Module NumberField IsDedekindDomain

theorem pAe_of_p (hP : P) : PAe := fun K _ _ _ _ _ _ _ => .of_forall fun v F' _ _ _ _ hF' hn => by
  obtain ⟨-, p, _, _, _⟩ := completion_decomposition_inertia.padic K v
  exact hP p _ F' hF' hn

theorem ptAe_of (hP : PAe) (hM : M) (hB : B) (hU : U) (hC : ConstExt) (hD : D) : PtAe := by
  intro K F _ _ _ _ ι s hF hg hs
  refine (hP K F hF hg).mono fun v hv j res hr => ?_
  have hk := (hD.padic K v).1
  obtain ⟨F', _, _, i, hi⟩ := hC.ex K F (v.adicCompletion K) hF
  obtain ⟨hF', hg', -⟩ := hC.curve K F _ F' i hF hi
  have : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
  exact SectionLocalPoints.point ι s j hB hU hC hk hF hi (hv F' i hi hF' (hM.nonAb _ F' hk hF' (hg.trans hg'))) hs hr

theorem AlmostAllPlaces.infinite_places (K : Type) [Field K] [NumberField K] : Infinite (HeightOneSpectrum (𝓞 K)) := by
  have h (p : Nat.Primes) : ∃ v : HeightOneSpectrum (𝓞 K), ((p : ℕ) : 𝓞 K) ∈ v.asIdeal := by
    have := Fact.mk p.2
    obtain ⟨m, hm, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) (Ideal.span {((p : ℕ) : ℤ)})
    exact ⟨⟨m, hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField K)⟩,
      by simpa using (Ideal.mem_of_liesOver m _ _).1 (Ideal.mem_span_singleton_self ((p : ℕ) : ℤ))⟩
  choose v hv using h
  refine .of_injective v fun p q e => Subtype.ext (by_contra fun hne => (v q).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_))
  obtain ⟨a, b, hab⟩ := ((Nat.coprime_primes p.2 q.2).2 hne).cast (R := 𝓞 K)
  exact hab ▸ add_mem (Ideal.mul_mem_left _ _ (e ▸ hv p)) (Ideal.mul_mem_left _ _ (hv q))

open CompletionDecomposition in
open scoped Valued in
theorem AlmostAllPlaces.inertia {K : Type} [Field K] [NumberField K] (O : ValuationSubring (AlgebraicClosure K)) (hO : O ≠ ⊤) :
    ∃ (v : HeightOneSpectrum (𝓞 K)) (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K)) (O' : ValuationSubring _),
      (v.asIdeal.absNorm : AlgebraicClosure K) ∈ O.nonunits ∧ Arch O' ∧ O'.comap j.toRingHom = O ∧
      ∀ σ : Gal K, Inertial O σ → ∃ τ : Gal (v.adicCompletion K), Inertial O' τ ∧ ∀ a, j (σ a) = τ (j a) := by
  obtain ⟨v, hv⟩ := exists_centre (K := K) O hO
  let Ω := AlgebraicClosure (v.adicCompletion K)
  let _ := spectralNorm.normedField (v.adicCompletion K) Ω
  let _ := spectralNorm.normedAlgebra (v.adicCompletion K) Ω
  have : IsUltrametricDist Ω := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm
  have hn (x : K) : ‖algebraMap K Ω x‖ = ‖FinitePlace.embedding v x‖ := by
    rw [IsScalarTower.algebraMap_apply K (v.adicCompletion K) Ω]
    exact spectralNorm_extends _
  have hv' := eq_atPrime v ((ball Ω).comap (algebraMap K Ω)) (fun r => mem_ball.2 ((hn _).trans_le (FinitePlace.norm_le_one K v r)))
    fun r => by rw [mem_nonunits_comap, mem_nonunits_ball, hn, FinitePlace.norm_lt_one_iff_mem]
  let j₀ : AlgebraicClosure K →ₐ[K] Ω := IsAlgClosed.lift
  obtain ⟨g, hg⟩ := exists_conj (F := K) (w := O) (w' := (ball Ω).comap j₀.toRingHom) fun a => by
    change a ∈ O.comap _ ↔ j₀ _ ∈ ball Ω
    rw [← hv, hv', j₀.commutes]; rfl
  have hj : (ball Ω).comap (j₀.comp g.toAlgHom).toRingHom = O := ValuationSubring.ext _ _ hg
  obtain ⟨r, hr, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  refine ⟨v, j₀.comp g.toAlgHom, ball Ω, ?_, arch_ball, hj, fun σ hσ => ?_⟩
  · rw [← hj, mem_nonunits_comap, mem_nonunits_ball]
    have := (hn _).trans_lt ((FinitePlace.norm_lt_one_iff_mem K v _).2 (Ideal.absNorm_mem v.asIdeal))
    rwa [map_natCast, map_natCast, ← map_natCast (j₀.comp g.toAlgHom).toRingHom] at this
  exact exists_inertial (v.denseRange_algebraMap K) (fun τ x => (spectralNorm_eq_of_equiv τ x).symm) (algebraMap _ K r) (by simpa using h0)
    ((hn _).trans_lt ((FinitePlace.norm_lt_one_iff_mem K v r).2 hr)) _ σ (hj ▸ hσ)

theorem fr_of_ae (hPt : PtAe) (hCu : InertiaActsInnerly) (hQ : Q) (hD : D) (hC : ConstExt) : ExtensionFinitelyRamified := by
  intro K F _ _ _ _ ι s hF hg hs X β hX ℓ U hℓ hU
  obtain ⟨g, -, a, b, c, hT, -⟩ := hX.type
  have hcl : IsClosed (X.pr.toMonoidHom.ker : Set X.E) := isClosed_singleton.preimage X.pr.continuous
  obtain ⟨U₀, n, hU₀, hle, hun⟩ := hQ.unram X.E _ g 1 ℓ a b c U hcl hT hℓ hU
  obtain ⟨A, hA, hcu⟩ := hCu K F hF
  have hpre : (U₀.map X.pr.toMonoidHom).comap X.pr.toMonoidHom = U₀ := Subgroup.comap_map_eq_self hle
  have ho : IsOpen (U₀.map X.pr.toMonoidHom : Set (Gal K)) := by
    rw [← (X.pr.continuous.isClosedMap.isQuotientMap X.pr.continuous X.onto).isOpen_preimage]
    rwa [← hpre] at hU₀
  have ho' : IsOpen ((U₀.map X.pr.toMonoidHom ⊓ ⨅ a ∈ A, MulAction.stabilizer (Gal K) a : Subgroup (Gal K)) : Set (Gal K)) := by
    simp only [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact ho.inter (isOpen_biInter_finset fun a _ => stabilizer_isOpen_of_isIntegral a)
  have hbad := (eventually_all_finite (eventually_cofinite.1 (hPt K F ι s hF hg hs))).2 fun v _ =>
    CompletionDecomposition.eventually_mem (v.asIdeal.absNorm : AlgebraicClosure K)⁻¹ (isAlgebraic_natCast _).inv
  filter_upwards [hD.finite K _ A ho' hA, eventually_gt_atTop n, hbad] with p hfin hn hb hp O hO γ hγ hI
  obtain ⟨hAO, hH⟩ := hfin hp O hO
  obtain ⟨h₁, h₂⟩ := Subgroup.mem_inf.1 (hH _ hI)
  simp only [Subgroup.mem_iInf, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at h₂
  refine hun p hn hp γ ⟨hγ, by rw [← hpre]; exact h₁⟩ ?_
  have hp0 : (p : AlgebraicClosure K) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hpO : (p : AlgebraicClosure K)⁻¹ ∉ O := (O.mem_nonunits_iff_or.1 hO).resolve_left hp0
  obtain ⟨v, j, O', hv, hAr, rfl, hin⟩ := AlmostAllPlaces.inertia O (by rintro rfl; exact hpO trivial)
  obtain ⟨τ, hτ, hj⟩ := hin _ hI
  obtain ⟨res, hres⟩ := hD.res K v j
  obtain ⟨F', _, _, i, hi⟩ := hC.ex K F (v.adicCompletion K) hF
  obtain ⟨⟨z, hz⟩, -⟩ := not_not.1 (fun h => ((ValuationSubring.mem_nonunits_iff_or _).1 hv).resolve_left
    (Nat.cast_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot)) (hb v h hp _ hO)) j res hres
  obtain ⟨x, hx, -, -, -, ι', α, inj, hr, hpr, -⟩ := hX.loc _ F' i j res z (hD.padic K v).1 hres hi hz
  have hτγ : X.pr γ = res τ := AlgEquiv.ext fun a => j.toRingHom.injective ((hj a).trans (hres.comm τ a).symm)
  obtain ⟨γ, rfl⟩ := (hr γ).2 ⟨τ, hτγ.symm⟩
  obtain ⟨f, hf, hf', hf''⟩ := FiniteRamification₄.geo_onto ι' hres.inj hr hpr
  refine FiniteRamification₄.innerOff α.toMonoidHom inj f hf hf' hf''
    (hcu _ F' i j O' p x ι' γ τ hi hp ?_ hAr (fun a ha => ⟨(hAO a ha).1, ?_, ?_⟩) hx hτ (FiniteRamification₄.over ι' hres.inj hpr hτγ))
  · refine O'.mem_nonunits_iff_or.2 (Or.inr fun h => hpO ?_)
    rw [ValuationSubring.mem_comap, map_inv₀, map_natCast]
    exact h
  · rw [← map_inv₀]
    exact (hAO a ha).2
  · rw [← hj, h₂ a ha]

theorem end_ae (hL : OncePuncturedCaseAlmostEverywhere) (hH : MochizukiHomTheorem) (hE : E) (hPt : PtAe) (hFR : ExtensionFinitelyRamified) (hM : M) (hQ : Q) (hD : D) (hC : ConstExt) : FieldForm := by
  intro K F _ _ _ _ hF hg ι s hs
  have hK : #K ≤ 𝔠 := by
    have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
    exact Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨X, β, hX⟩ := hE K F ι s hF hg hs
    obtain ⟨g, hg2, hT⟩ := hX.type
    obtain ⟨Y, _, _, S, hY, hS, hS', ι', α, inj, hr, hpr, hcu⟩ := hL K X g hg2 hT ((hPt K F ι s hF hg hs).mono fun v hv j res hres => by
      obtain ⟨F', _, _, i, hi⟩ := hC.ex K F (v.adicCompletion K) hF
      obtain ⟨⟨z, hz⟩, -⟩ := hv j res hres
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
    have := AlmostAllPlaces.infinite_places K
    obtain ⟨v, hv⟩ := (hPt K F ι s hF hg hs).exists
    let j : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K) := IsAlgClosed.lift
    obtain ⟨res, hres⟩ := hD.res K v j
    exact (hv j res hres).2 w w' hw hw' h h'

end SectionsAndComplements.FunctionField₂
