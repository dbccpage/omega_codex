import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Deformations.FrobeniusStableSpan

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Finsupp TensorProduct
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (Dv LL dm ord deg IsRiemannGenus)
open AbsoluteGrothendieck.ClassGroupPTorsion.C (RiemannRochSubmodule₅)

section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {S : Type} [CommRing S] [Algebra k S]

theorem exists_functional_factor_through_derivation (d : Derivation k F F) (U : Submodule k F) (hU : ∀ a ∈ U, d a = 0 → ∃ c : k, a = c • 1)
    (φ : F →ₗ[k] k) (hφ : φ 1 = 0) : ∃ ψ : F →ₗ[k] k, ∀ a ∈ U, φ a = ψ (d a) := by
  have hm : φ ∘ₗ U.subtype ∈ (LinearMap.ker ((d : F →ₗ[k] F) ∘ₗ U.subtype)).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro a ha
    obtain ⟨c, hc⟩ := hU a a.2 (by simpa using ha)
    simp [hc, hφ]
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hm
  obtain ⟨ψ, hψ⟩ := hm
  exact ⟨ψ, fun a ha => (LinearMap.congr_fun hψ ⟨a, ha⟩).symm⟩

theorem cf_eq_cf_lTensor_of_mem_baseChange (d : Derivation k F F) (U : Submodule k F) (φ ψ : F →ₗ[k] k) (h : ∀ a ∈ U, φ a = ψ (d a))
    (y : S ⊗[k] F) (hy : y ∈ U.baseChange S) : cf S φ y = cf S ψ ((d : F →ₗ[k] F).lTensor S y) := by
  rw [Submodule.baseChange_eq_span] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, hv, rfl⟩ := hy
    show cf S φ ((1 : S) ⊗ₜ[k] v) = cf S ψ ((d : F →ₗ[k] F).lTensor S ((1 : S) ⊗ₜ[k] v))
    rw [LinearMap.lTensor_tmul, cf_tmul_eq_smul, cf_tmul_eq_smul, h v hv]
    rfl
  | zero => simp [cf_map_zero]
  | add a b _ _ ha hb => rw [map_add, cf_map_add, cf_map_add, ha, hb]
  | smul a y _ ih =>
    have e : (d : F →ₗ[k] F).lTensor S (a • y) = a • (d : F →ₗ[k] F).lTensor S y :=
      ((d : F →ₗ[k] F).baseChange S).map_smul a y
    rw [e, cf_map_smul, cf_map_smul, ih]

theorem cf_pow_prime_pow_eq_zero [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (jc : ConnectionPthPower) (d : Derivation k F F)
    (hdp : ∀ a, d^[p] a = 0) (U W : Submodule k F) (g : ℕ) [Module.Finite k W] (hW : Module.finrank k W ≤ g)
    (hU : ∀ a ∈ U, d a = 0 → ∃ c : k, a = c • 1) [IsLocalRing S] [Module.Finite k S] (f f' : S ⊗[k] F)
    (hff : f * f' = 1) (hf' : f' ∈ U.baseChange S)
    (hh : (d : F →ₗ[k] F).lTensor S f * f' ∈ IsLocalRing.maximalIdeal S • W.baseChange S)
    (φ : F →ₗ[k] k) (hφ : φ 1 = 0) : cf S φ f' ^ p ^ g = 0 := by
  have : CharP S p := charP_of_injective_algebraMap (algebraMap k S).injective p
  obtain ⟨s, hs, e⟩ := exists_eq_sum_tmul_basis_coeff_mem_ideal W (Module.finBasis k W) _ _ hh
  have hw : LinearIndependent k (fun j => ((Module.finBasis k W j : W) : F)) :=
    (Module.finBasis k W).linearIndependent.map' W.subtype (Submodule.ker_subtype _)
  have rel := pCurvature_logDeriv_lTensor_eq_zero jc p d hdp f f' hff
  rw [e] at rel
  have hst := coeff_pow_char_mem_span_range p _ hw s _ rel
  have hVm : Submodule.span k (Set.range s) ≤ (IsLocalRing.maximalIdeal S).restrictScalars k :=
    Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hs j)
  have hstab : ∀ v ∈ Submodule.span k (Set.range s), v ^ p ∈ Submodule.span k (Set.range s) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hst j
    | zero => rw [zero_pow (Fact.out : p.Prime).ne_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [add_pow_char]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [smul_pow]; exact Submodule.smul_mem _ _ ha
  have hnil : ∃ N, ∀ v ∈ Submodule.span k (Set.range s), v ^ p ^ N = 0 := by
    have : IsArtinianRing S := IsArtinianRing.of_finite k S
    obtain ⟨N, hN⟩ : IsNilpotent (IsLocalRing.maximalIdeal S) := by
      have h0 := IsArtinianRing.isNilpotent_jacobson_bot (R := S)
      rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at h0
    refine ⟨N, fun v hv => ?_⟩
    have h1 : v ^ N ∈ IsLocalRing.maximalIdeal S ^ N := Ideal.pow_mem_pow (hVm hv) N
    rw [hN] at h1
    exact pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le (by simpa using h1)
  have hfr : Module.finrank k (Submodule.span k (Set.range s)) ≤ g :=
    (finrank_range_le_card s).trans (by simpa using hW)
  have hz : ∀ j, s j ^ p ^ g = 0 := fun j => pow_char_pow_finrank_eq_zero_of_frobenius_stable p g _ hfr hstab hnil _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨ψ, hψ⟩ := exists_functional_factor_through_derivation d U hU φ hφ
  rw [cf_eq_cf_lTensor_of_mem_baseChange d U φ ψ hψ f' hf']
  have h5 : (d : F →ₗ[k] F).lTensor S f'
      = -∑ j, s j • (((1 : S) ⊗ₜ[k] ((Module.finBasis k W j : W) : F)) * f') := by
    have h6 := tensorDerivation_of_mul_eq_one d f f' hff
    rw [tensorDerivation_apply_eq_lTensor, tensorDerivation_apply_eq_lTensor, e, Finset.sum_mul] at h6
    rw [h6]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_mul_assoc, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h5, cf_map_neg, cf_map_sum, neg_pow, sum_pow_char_pow]
  simp only [cf_map_smul, mul_pow, hz, zero_mul, Finset.sum_const_zero, mul_zero]
end

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem derivation_iterate_char_eq_zero_and_ker_eq_pow (p : ℕ) [Fact p.Prime] (d : Derivation k F F) (x : F) (hx : d x = 1) (c : F → F)
    (h1 : ∀ h, c h ^ p = -d^[p - 1] h) (h2 : ∀ h a, c (a ^ p * h) = a * c h) (h3 : ∀ f, c (d f) = 0)
    (h4 : ∀ f, c (d f / f) = d f / f) : (∀ a, d^[p] a = 0) ∧ ∀ a, d a = 0 → ∃ b, a = b ^ p := by
  have hp : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_le
  constructor
  · intro a
    have e := h1 (d a)
    rw [h3, zero_pow (Fact.out : p.Prime).ne_zero, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, hp] at e
    exact neg_eq_zero.1 e.symm
  · intro a ha
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have hc1 : c (x ^ (p - 1)) = 1 := by
      have e := h2 (d x / x) x
      rw [h4, hx] at e
      have e0 : x ^ p = x ^ (p - 1) * x := by rw [← pow_succ, hp]
      have e1 : x ^ p * (1 / x) = x ^ (p - 1) := by
        rw [e0]
        field_simp
      rw [e1] at e
      rw [e]
      field_simp
    have lin : ∀ n y, d^[n] (a * y) = a * d^[n] y := by
      intro n
      induction n with
      | zero => intro y; rfl
      | succ n ih =>
        intro y
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, d.leibniz, ha]
        simp
    refine ⟨c (a * x ^ (p - 1)), ?_⟩
    rw [h1, lin, ← mul_neg, ← h1, hc1, one_pow, mul_one]
end

section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem pow_char_eq_const_of_mem_riemannRochSpace (p : ℕ) (hp : 0 < p) (D : Dv k F) (hD : 0 ≤ D) (h1 : dm k (LL D) = 1) (b : F)
    (hb : b ^ p ∈ RiemannRochSubmodule₅ (p • D)) : ∃ c : k, b ^ p = c • 1 := by
  have hbD : b ∈ RiemannRochSubmodule₅ D := by
    rw [AbsoluteGrothendieck.ClassGroupPTorsion.C.mem_riemannRochSpace] at hb ⊢
    rcases hb with hb | hb
    · exact Or.inl ((pow_eq_zero_iff hp.ne').1 hb)
    · refine Or.inr fun V => ?_
      have h := hb V
      rw [AbsoluteGrothendieck.ClassGroupPTorsion.C.ord_pow, Finsupp.smul_apply, nsmul_eq_mul] at h
      have hp' : (0 : ℤ) < p := by exact_mod_cast hp
      by_contra hlt
      have := mul_lt_mul_of_pos_left (not_le.1 hlt) hp'
      linarith
  have h1m : (1 : F) ∈ RiemannRochSubmodule₅ D := by
    rw [AbsoluteGrothendieck.ClassGroupPTorsion.C.mem_riemannRochSpace]
    refine Or.inr fun V => ?_
    rw [AbsoluteGrothendieck.ClassGroupPTorsion.C.ord_one]
    have := hD V
    simpa using this
  rw [AbsoluteGrothendieck.ClassGroupPTorsion.C.riemannRochDim_eq_finrank] at h1
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨1, h1m⟩ : RiemannRochSubmodule₅ D) (by simp [Subtype.ext_iff])).1 h1 ⟨b, hbD⟩
  have hc' : c • (1 : F) = b := congrArg Subtype.val hc
  exact ⟨c ^ p, by rw [← hc', smul_pow, one_pow]⟩
end

theorem boundedOrderStatement_of (_hs : HS) (rk : RiemannRochWithForms) (jc : ConnectionPthPower) (ca : OperatorOnForms) : BoundedOrderStatement := by
  intro p _ k _ _ _ Y d x hx g t K hG hT hK P u θ D _hP _hL hD h1 S _ _ _ _ f f' hff hf' hh φ hφ
  obtain ⟨c, hc, -⟩ := ca p k Y d x hx g t K hG hT hK
  obtain ⟨hdp, hroot⟩ := derivation_iterate_char_eq_zero_and_ker_eq_pow p d x hx c (fun h => (hc h).1) (fun h a => (hc h).2.1 a)
    (fun f => ((hc (d f)).2.2.1).2 ⟨f, rfl⟩) (fun f => ((hc (d f / f)).2.2.2.1).2 ⟨f, rfl⟩)
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact Finset.sum_nonneg fun i _ => Finsupp.single_nonneg.2 zero_le_one
  have hW : Module.finrank k (RiemannRochSubmodule₅ K) ≤ g := by
    have h := rk p k Y d x hx g t K hG hT hK 0
    rw [AbsoluteGrothendieck.ClassGroupPTorsion.C.riemannRochDim_zero, AbsoluteGrothendieck.ClassGroupPTorsion.C.deg_zero, sub_zero, AbsoluteGrothendieck.ClassGroupPTorsion.C.riemannRochDim_eq_finrank] at h
    omega
  have := AbsoluteGrothendieck.ClassGroupPTorsion.C.finiteDimensional_riemannRochSpace₂ K
  exact cf_pow_prime_pow_eq_zero p jc d hdp (RiemannRochSubmodule₅ (p • D)) (RiemannRochSubmodule₅ K) g hW (fun a ha h0 => by
    obtain ⟨b, rfl⟩ := hroot a h0
    exact pow_char_eq_const_of_mem_riemannRochSpace p (Fact.out : p.Prime).pos D hD0 h1 b ha) f f' hff hf' hh φ hφ
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
