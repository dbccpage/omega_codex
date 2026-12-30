import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.TorsionToPlaces

noncomputable section

open Classical IntermediateField

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace TorsionToValuationRings

def TorsionToValuationSubrings : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → T.IsThetaVariety p k C.g →
  ∃ (τ : Ω) (z : T.M) (E₁ : IntermediateField k Ω), Transcendental k τ ∧ B.IsFunField k E₁ ∧
    τ ∈ E₁ ∧ (∀ a ∈ T.fl z, a ∈ E₁) ∧ ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k T τ z ∧
    ∀ j : ℕ, ¬ p ∣ j → ∀ x : T.M, j ^ 2 • x - z ∈ T.Λ →
      (∀ n : ℕ, 2 ≤ n → n + 2 ≤ j ^ 2 → ∀ A : T.M, T.IsFixedOverSubfield (k0 K k Ω) A →
        ∀ g ∈ T.Sec (k0 K k Ω) n A, g ≠ 0 → g x ≠ 0) ∧
      ∀ E : IntermediateField k Ω, B.IsFunField k E → τ ∈ E → E₁ ≤ E → (∀ a ∈ T.fl x, a ∈ E) →
      ∃ W : T.TorsionQuotient (j ^ 2) → ValuationSubring E, Function.Injective W ∧
        (∀ t (c : k), algebraMap k E c ∈ W t) ∧
        ∀ n : ℕ, 2 ≤ n → ∀ A : T.M, T.IsFixedOverSubfield (k0 K k Ω) A →
        ∀ g ∈ T.Sec (k0 K k Ω) n A, ∀ g' ∈ T.Sec (k0 K k Ω) n A, ∀ t : T.TorsionQuotient (j ^ 2),
          g ((Quotient.out t : T.TorsionPreimageSubgroup (j ^ 2)) : T.M) = 0 →
          g' ((Quotient.out t : T.TorsionPreimageSubgroup (j ^ 2)) : T.M) ≠ 0 → g' x ≠ 0 →
          ∀ r : E, (r : Ω) = g x / g' x → (W t).valuation r < 1

theorem ne_top {F : Type} [Field F] (V : ValuationSubring F) {r : F} (hr : r ≠ 0)
    (hv : V.valuation r < 1) : V ≠ ⊤ := by
  intro e
  have h1 : r⁻¹ ∈ V := by rw [e]; trivial
  have h2 := (V.valuation_le_one_iff r⁻¹).2 h1
  rw [map_inv₀] at h2
  have h3 : V.valuation r ≠ 0 := by rw [Ne, Valuation.zero_iff]; exact hr
  have := (inv_le_one₀ (zero_lt_iff.2 h3)).1 h2
  exact absurd hv (not_lt.2 this)

end TorsionToValuationRings

theorem yz_of2 (hZa : TorsionToValuationRings.TorsionToValuationSubrings) (hPj : ZarhinThetaJacobians.PolarDivisorStatement) (hS0a : S0a) (hS0d : S0d) : DivisionFieldCount.DivisionFieldZeroCount := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hJ hT
  obtain ⟨τ, z, E₁, hτ, hE₁, hτE₁, hzE₁, hOvz, hQ⟩ := hZa p K k Ω hp hU C hC T hJ hT
  refine ⟨τ, z, E₁, hτ, hE₁, hτE₁, hzE₁, hOvz, ?_⟩
  intro j hpj x hx E hE hτE hE₁E hxE n hn A f hf hA hf0 hj
  obtain ⟨hnz, hW⟩ := hQ j hpj x hx
  obtain ⟨W, hWi, hWk, hWv⟩ := hW E hE hτE hE₁E hxE
  haveI : IsAlgClosed k := hU.2.1.isAlgClosed
  obtain ⟨N, ψ, hBf, hψ0⟩ := DivisorPositivity.exists_basePointFree_family_zero_eq hS0a hS0d hp hU T hT hn hA hf
  have hfx : f x ≠ 0 := hnz n hn hj A hA f hf hf0
  have hL : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have hsupE : k0 K k Ω ⊔ T.fl x ≤ E.restrictScalars K := by
    refine sup_le ?_ (fun a ha => hxE a ha)
    rintro _ ⟨c, rfl⟩
    exact IntermediateField.algebraMap_mem E c
  have hmem : ∀ g ∈ T.Sec (k0 K k Ω) n A, g x / f x ∈ E := by
    intro g hg
    obtain ⟨-, -, -, c4⟩ := hS0a p K k Ω hp hU C.g T hT (k0 K k Ω) hL
    obtain ⟨B, hBf', hBs, hBnz⟩ := c4 n A {x} hn hA
    have hBx : T.ThetaTranslateProduct B x ≠ 0 := hBnz x (Finset.mem_singleton_self x)
    have h1 := ((hf B hBf' hBs).1 x hBx).1
    have h2 := ((hg B hBf' hBs).1 x hBx).1
    have e : g x / f x = (g x / T.ThetaTranslateProduct B x) / (f x / T.ThetaTranslateProduct B x) := by field_simp
    rw [e]
    exact (E.restrictScalars K).div_mem (hsupE h2) (hsupE h1)
  let a : Fin (N + 1) → E := fun i => ⟨ψ i x / f x, hmem (ψ i) (hBf.2.2.1 i)⟩
  have hψa : ∀ i, ψ i x = f x * (a i : Ω) := by
    intro i; show ψ i x = f x * (ψ i x / f x); field_simp
  have ha0 : a 0 = 1 := by
    apply Subtype.ext; show ψ 0 x / f x = 1; rw [hψ0]; exact div_self hfx
  have hane : a ≠ 0 := fun e => by
    have := congrFun e 0; rw [ha0] at this; exact one_ne_zero this
  obtain ⟨D, ⟨hPD, -⟩, -⟩ := hPj k Ω E E le_rfl (Fin (N + 1)) a hE hE hane
  refine ⟨N + 1, ψ, f x, a, D, hBf, hψa, hPD, ?_⟩
  have hbase := PadicSections.V.CBaseT_base k E hE
  have hD0 : ∀ V, 0 ≤ D V := by
    intro V
    obtain ⟨u, hu⟩ := hbase.2.1 V
    have h1 := (hPD V u hu).1 0
    rw [ha0, map_one] at h1
    exact DivisorPositivity.nonneg_of V.1 hu.1 (B.Voc_unif_ne_zero V hu) h1
  have hprop : ∀ t : T.TorsionQuotient (j ^ 2), f ((Quotient.out t : T.TorsionPreimageSubgroup (j ^ 2)) : T.M) = 0 →
      ∃ hW' : (∀ c : k, algebraMap k E c ∈ W t) ∧ W t ≠ ⊤, 1 ≤ D ⟨W t, hW'⟩ := by
    intro t ht
    obtain ⟨i, hi⟩ := hBf.2.2.2 ((Quotient.out t : T.TorsionPreimageSubgroup (j ^ 2)) : T.M)
    have hψi := hBf.2.2.1 i
    have hψx : ψ i x ≠ 0 := hnz n hn hj A hA (ψ i) hψi (fun e => hi (by rw [e]; rfl))
    have hai : (a i : Ω) ≠ 0 := by
      intro e; apply hψx; rw [hψa i, e, mul_zero]
    have hai' : a i ≠ 0 := fun e => hai (by rw [e]; rfl)
    have hr : (((a i)⁻¹ : E) : Ω) = f x / ψ i x := by
      rw [IntermediateField.coe_inv]
      show (ψ i x / f x)⁻¹ = _
      rw [inv_div]
    have hv := hWv n hn A hA f hf (ψ i) hψi t ht hi hψx (a i)⁻¹ hr
    have htop := TorsionToValuationRings.ne_top (W t) (inv_ne_zero hai') hv
    refine ⟨⟨hWk t, htop⟩, ?_⟩
    rw [map_inv₀] at hv
    have hne : (W t).valuation (a i) ≠ 0 := by
      rw [Ne, Valuation.zero_iff]; exact hai'
    have hgt : 1 < (W t).valuation (a i) := by
      have := (one_lt_inv₀ (zero_lt_iff.2 (inv_ne_zero hne))).2 hv
      rwa [inv_inv] at this
    obtain ⟨u, hu⟩ := hbase.2.1 ⟨W t, ⟨hWk t, htop⟩⟩
    exact DivisorPositivity.pos_of (W t) hu.1 ((hPD ⟨W t, ⟨hWk t, htop⟩⟩ u hu).1 i) hgt
  have hdeg : D.deg = ∑ V ∈ D.support, D V := by
    unfold B.HDiv.deg Finsupp.sum
    refine Finset.sum_congr rfl fun V _ => ?_
    show D V * ((V.deg : ℕ) : ℤ) = D V
    rw [hbase.2.2.2.2.2.1 V]; simp
  set Z := {t : T.TorsionQuotient (j ^ 2) | f ((Quotient.out t : T.TorsionPreimageSubgroup (j ^ 2)) : T.M) = 0} with hZ
  have hdeg0 : 0 ≤ D.deg := by rw [hdeg]; exact Finset.sum_nonneg fun V _ => hD0 V
  by_cases hfin : Z.Finite
  · rw [Set.ncard_eq_toFinset_card Z hfin]
    set Zf := hfin.toFinset
    have hmZ : ∀ t ∈ Zf, f ((Quotient.out t : T.TorsionPreimageSubgroup (j ^ 2)) : T.M) = 0 :=
      fun t ht => (Set.Finite.mem_toFinset hfin).1 ht
    let Pt : Zf → B.HPlace k E := fun t => ⟨W t.1, (hprop t.1 (hmZ t.1 t.2)).choose⟩
    have hPt : ∀ t : Zf, 1 ≤ D (Pt t) := fun t => (hprop t.1 (hmZ t.1 t.2)).choose_spec
    have hinj : Function.Injective Pt := by
      intro t t' e
      have := congrArg Subtype.val e
      exact Subtype.ext (hWi this)
    have himg : Zf.attach.image Pt ⊆ D.support := by
      intro V hV
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hV
      rw [Finsupp.mem_support_iff]
      have := hPt t
      omega
    have hc : (Zf.attach.image Pt).card = Zf.card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    calc ((Zf.card : ℕ) : ℤ) = ∑ V ∈ Zf.attach.image Pt, (1 : ℤ) := by rw [Finset.sum_const, hc]; simp
      _ ≤ ∑ V ∈ Zf.attach.image Pt, D V := Finset.sum_le_sum fun V hV => by
          obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hV
          exact hPt t
      _ ≤ ∑ V ∈ D.support, D V := Finset.sum_le_sum_of_subset_of_nonneg himg fun V _ _ => hD0 V
      _ = D.deg := hdeg.symm
  · rw [Set.Infinite.ncard hfin]; simpa using hdeg0

end PadicSections.G.Mv
