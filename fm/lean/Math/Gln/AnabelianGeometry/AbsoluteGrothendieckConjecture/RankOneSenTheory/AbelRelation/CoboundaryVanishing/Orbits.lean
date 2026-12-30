import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.CoboundaryVanishing.LevelSubgroups

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def isIntegralOverBase (x : ℂ_[p]) : Prop := IsIntegral (completedMaxUnramified p) x

theorem inertia_inv_smul_smul_padicComplex (ρ : padicInertiaSubgroup p) (x : ℂ_[p]) : ρ⁻¹ • ρ • x = x := inv_smul_smul _ _

theorem inertia_smul_injective_padicComplex (ρ : padicInertiaSubgroup p) : Function.Injective (fun x : ℂ_[p] => ρ • x) := by
  intro a b h
  have := congrArg (fun y => ρ⁻¹ • y) h
  simpa only [inertia_inv_smul_smul_padicComplex] using this

theorem isIntegralOverBase_smul (σ : padicInertiaSubgroup p) {x : ℂ_[p]} (hx : isIntegralOverBase x) :
    isIntegralOverBase (σ • x) := by
  rw [inertia_smul_eq_inertiaAlgHom]; exact hx.map (AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup.inertiaAlgHom σ)

def galoisSubgroupOrbit (K : Subgroup (padicInertiaSubgroup p)) (x : ℂ_[p]) : Set ℂ_[p] := {z | ∃ τ ∈ K, τ • x = z}

theorem galoisSubgroupOrbit_finite (K : Subgroup (padicInertiaSubgroup p)) {x : ℂ_[p]} (hx : isIntegralOverBase x) :
    (galoisSubgroupOrbit K x).Finite := by
  refine ((minpoly (completedMaxUnramified p) x).rootSet_finite ℂ_[p]).subset ?_
  rintro _ ⟨τ, -, rfl⟩
  rw [mem_rootSet]
  refine ⟨minpoly.ne_zero hx, ?_⟩
  rw [inertia_smul_eq_inertiaAlgHom, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]

section Poly

variable {K : Subgroup (padicInertiaSubgroup p)} {x : ℂ_[p]} {S : Finset ℂ_[p]}
  (hS : ∀ z, z ∈ S ↔ ∃ τ ∈ K, τ • x = z)
include hS

theorem eval_orbit_polynomial_eq_zero : (∏ z ∈ S, (X - C z)).eval x = 0 := by
  rw [eval_prod]
  refine Finset.prod_eq_zero ((hS x).2 ⟨1, K.one_mem, inertia_one_smul_padicComplex x⟩) ?_
  simp

theorem mem_of_eval_orbit_polynomial_eq_zero {z : ℂ_[p]} (hz : (∏ z ∈ S, (X - C z)).eval z = 0) : z ∈ S := by
  rw [eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨w, hw, h0⟩ := hz
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at h0
  rwa [h0]

theorem smul_coeff_orbit_polynomial {τ : padicInertiaSubgroup p} (hτ : τ ∈ K) (n : ℕ) :
    τ • (∏ z ∈ S, (X - C z)).coeff n = (∏ z ∈ S, (X - C z)).coeff n := by
  classical
  have himg : S.image (fun z => τ • z) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      obtain ⟨ρ, hρ, rfl⟩ := (hS w).1 hw
      exact (hS _).2 ⟨τ * ρ, K.mul_mem hτ hρ, inertia_mul_smul_padicComplex _ _ _⟩
    · rw [Finset.card_image_of_injective _ (inertia_smul_injective_padicComplex τ)]
  have hmap : (∏ z ∈ S, (X - C z)).map (AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup.inertiaAlgHom τ : ℂ_[p] →+* ℂ_[p]) =
      ∏ z ∈ S, (X - C z) := by
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    conv_rhs => rw [← himg]
    rw [Finset.prod_image (fun a _ b _ h => inertia_smul_injective_padicComplex τ h)]
    rfl
  have := congrArg (fun P => P.coeff n) hmap
  simp only [Polynomial.coeff_map] at this
  exact this

theorem isIntegralOverBase_coeff_orbit_polynomial (hx : isIntegralOverBase x) (n : ℕ) :
    isIntegralOverBase ((∏ z ∈ S, (X - C z)).coeff n) := by
  set R := integralClosure (completedMaxUnramified p) ℂ_[p]
  have hmem : (∏ z ∈ S, (X - C z)) ∈ lifts (algebraMap R ℂ_[p]) := by
    refine prod_mem fun z hz => ?_
    obtain ⟨τ, -, rfl⟩ := (hS z).1 hz
    have hneg : -(τ • x) ∈ R := (isIntegralOverBase_smul τ hx).neg
    have : X - C (τ • x) = X + C ((algebraMap R ℂ_[p]) ⟨-(τ • x), hneg⟩) := by
      rw [sub_eq_add_neg, ← C_neg]; rfl
    rw [this]
    exact add_mem (X_mem_lifts _) (C_mem_lifts _ _)
  obtain ⟨r, hr⟩ := (lifts_iff_coeff_lifts _).1 hmem n
  rw [← hr]
  exact r.2

end Poly

theorem norm_coeff_prod_X_sub_C_mul_pow_le (S : Finset ℂ_[p]) (R : ℝ) (hR : 0 ≤ R) (hS : ∀ z ∈ S, ‖z‖ ≤ R) :
    ∀ j, ‖(∏ z ∈ S, (X - C z)).coeff j‖ * R ^ j ≤ R ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro j
    rcases j with _ | j
    · simp
    · simp [coeff_one]
  | insert a s ha ih =>
    have ih' := ih fun z hz => hS z (Finset.mem_insert_of_mem hz)
    have haR : ‖a‖ ≤ R := hS a (Finset.mem_insert_self a s)
    intro j
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, mul_comm (X - C a)]
    rcases j with _ | j
    · rw [mul_coeff_zero]
      have hc : (X - C a).coeff 0 = -a := by simp
      rw [hc, norm_mul, norm_neg, pow_zero, mul_one, pow_succ]
      have := ih' 0
      rw [pow_zero, mul_one] at this
      exact mul_le_mul this haR (norm_nonneg _) (pow_nonneg hR _)
    · rw [coeff_mul_X_sub_C]
      have h1 : ‖(∏ z ∈ s, (X - C z)).coeff j‖ * R ^ (j + 1) ≤ R ^ (s.card + 1) := by
        rw [pow_succ, pow_succ, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ih' j) hR
      have h2 : ‖(∏ z ∈ s, (X - C z)).coeff (j + 1) * a‖ * R ^ (j + 1) ≤ R ^ (s.card + 1) := by
        rw [norm_mul, mul_right_comm, pow_succ R s.card]
        exact mul_le_mul (ih' (j + 1)) haR (norm_nonneg _) (pow_nonneg hR _)
      have h3 : ‖(∏ z ∈ s, (X - C z)).coeff j - (∏ z ∈ s, (X - C z)).coeff (j + 1) * a‖ ≤
          max ‖(∏ z ∈ s, (X - C z)).coeff j‖ ‖(∏ z ∈ s, (X - C z)).coeff (j + 1) * a‖ := by
        have h4 := IsUltrametricDist.norm_add_le_max
          ((∏ z ∈ s, (X - C z)).coeff j) (-((∏ z ∈ s, (X - C z)).coeff (j + 1) * a))
        rwa [norm_neg, ← sub_eq_add_neg] at h4
      calc _ ≤ max ‖(∏ z ∈ s, (X - C z)).coeff j‖ ‖(∏ z ∈ s, (X - C z)).coeff (j + 1) * a‖ *
            R ^ (j + 1) := mul_le_mul_of_nonneg_right h3 (pow_nonneg hR _)
        _ ≤ _ := by rw [max_mul_of_nonneg _ _ (pow_nonneg hR _)]; exact max_le h1 h2

theorem exists_fixed_integral_norm_sub_le (K : Subgroup (padicInertiaSubgroup p)) {x : ℂ_[p]} (ε : ℝ) (hx : isIntegralOverBase x)
    (hK : ∀ τ ∈ K, ‖τ • x - x‖ ≤ ε) :
    ∃ y, isIntegralOverBase y ∧ (∀ τ ∈ K, τ • y = y) ∧ ‖x - y‖ ≤ (p : ℝ) ^ 2 * ε := by
  classical
  set S := (galoisSubgroupOrbit_finite K hx).toFinset with hSdef
  have hS : ∀ z, z ∈ S ↔ ∃ τ ∈ K, τ • x = z := fun z => by
    rw [hSdef, Set.Finite.mem_toFinset]; rfl
  set P := ∏ z ∈ S, (X - C z) with hP
  set F : IntermediateField (completedMaxUnramified p) ℂ_[p] :=
    IntermediateField.adjoin (completedMaxUnramified p) (P.coeffs : Set ℂ_[p]) with hF
  have hcoef : ∀ n, P.coeff n ∈ F := fun n => by
    by_cases h : P.coeff n = 0
    · rw [h]; exact F.zero_mem
    · exact IntermediateField.subset_adjoin _ _ (coeff_mem_coeffs h)
  have : FiniteDimensional (completedMaxUnramified p) F := by
    refine IntermediateField.finiteDimensional_adjoin fun z hz => ?_
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hz
    exact isIntegralOverBase_coeff_orbit_polynomial hS hx n
  have hfixF : ∀ τ ∈ K, F ≤ AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup.inertiaEqualizerField τ 1 := by
    intro τ hτ
    rw [hF, IntermediateField.adjoin_le_iff]
    intro z hz
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hz
    rw [SetLike.mem_coe, AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup.mem_inertiaEqualizerField_iff, inertia_one_smul_padicComplex]
    exact smul_coeff_orbit_polynomial hS hτ n
  have hlift : P ∈ lifts (algebraMap F ℂ_[p]) :=
    (lifts_iff_coeff_lifts _).2 fun n => ⟨⟨P.coeff n, hcoef n⟩, rfl⟩
  obtain ⟨Q, hQ⟩ := (mem_lifts _).1 hlift
  have hxF : IsIntegral F x := hx.tower_top
  have hQx : aeval x Q = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hQ]; exact eval_orbit_polynomial_eq_zero hS
  obtain ⟨y, hyF, hy⟩ := AbsoluteGrothendieck.PadicGaloisTowers.SpectralNorms.axLemmaMinpolyRoots_holds p (completedMaxUnramified p) (completedMaxUnramified_closed p) F
    inferInstance x ε hxF (fun z hz => by
      obtain ⟨c, hc⟩ := minpoly.dvd F x hQx
      have hzQ : aeval z Q = 0 := by rw [hc, map_mul, hz, zero_mul]
      rw [aeval_def, eval₂_eq_eval_map, hQ] at hzQ
      obtain ⟨τ, hτ, rfl⟩ := (hS z).1 (mem_of_eval_orbit_polynomial_eq_zero hS hzQ)
      exact hK τ hτ)
  refine ⟨y, ?_, fun τ hτ => ?_, hy⟩
  · have : IsIntegral (completedMaxUnramified p) (⟨y, hyF⟩ : F) := IsIntegral.of_finite _ _
    exact (IntermediateField.isIntegral_iff).1 this
  · have := hfixF τ hτ hyF
    rw [AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup.mem_inertiaEqualizerField_iff, inertia_one_smul_padicComplex] at this
    exact this

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
