import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Ultraproducts.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
theorem ultrafilter_eventually_const_of_mem_finite {I A : Type} (𝒰 : Ultrafilter I) (φ : I → A) {S : Set A} (hS : S.Finite) (h : ∀ᶠ i in 𝒰, φ i ∈ S) : ∃ a ∈ S, ∀ᶠ i in 𝒰, φ i = a := by
  have h1 : S ∈ 𝒰.map φ := h
  obtain ⟨a, ha, h2⟩ := Ultrafilter.eq_pure_of_finite_mem hS h1
  refine ⟨a, ha, ?_⟩
  have : ({a} : Set A) ∈ 𝒰.map φ := by rw [h2]; exact Set.mem_singleton a
  exact this
theorem ultrafilter_eventually_const_of_finite {I A : Type} [Finite A] (𝒰 : Ultrafilter I) (φ : I → A) : ∃ a, ∀ᶠ i in 𝒰, φ i = a :=
  (ultrafilter_eventually_const_of_mem_finite 𝒰 φ Set.finite_univ (.of_forall fun _ => trivial)).imp fun _ h => h.2
theorem ultrafilter_eventually_const_int_of_bounded {I : Type} (𝒰 : Ultrafilter I) (φ : I → ℤ) {a b : ℤ} (h : ∀ᶠ i in 𝒰, a ≤ φ i ∧ φ i ≤ b) : ∃ n, ∀ᶠ i in 𝒰, φ i = n :=
  (ultrafilter_eventually_const_of_mem_finite 𝒰 φ (Set.finite_Icc a b) h).imp fun _ h => h.2
theorem ultrafilter_eventually_const_nat_of_le {I : Type} (𝒰 : Ultrafilter I) (φ : I → ℕ) {b : ℕ} (h : ∀ᶠ i in 𝒰, φ i ≤ b) : ∃ n, ∀ᶠ i in 𝒰, φ i = n :=
  (ultrafilter_eventually_const_of_mem_finite 𝒰 φ (Set.finite_Iic b) h).imp fun _ h => h.2
theorem ultrafilter_eventually_forall_of_forall_section₂ {I : Type} {A : I → Type} [∀ i, Nonempty (A i)] (𝒰 : Ultrafilter I) (T : ∀ i, A i → Prop) (h : ∀ P : ∀ i, A i, ∀ᶠ i in 𝒰, T i (P i)) : ∀ᶠ i in 𝒰, ∀ z, T i z := by
  filter_upwards [h fun i => Classical.epsilon fun z => ¬ T i z] with i hi z
  by_contra hz
  exact Classical.epsilon_spec (p := fun z => ¬ T i z) ⟨z, hz⟩ hi
namespace CoordinatisedFunctionField
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (M : CoordinatisedFunctionField k)
def pv (a : M.F) : Dv k M.F := 0 ⊔ (-dv k a)
theorem pv_apply_eq_max_neg_ord (a : M.F) (P : M.FunctionFieldPlace) : M.pv a P = max 0 (-ord P a) := by
  simp [pv, Finsupp.sup_apply, principal_divisor_apply_eq_ord]
theorem poleDegree_eq_deg_poleDivisor (a : M.F) : M.pd a = AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg (M.pv a) := by
  rw [deg_eq_finsum]; simp only [pv_apply_eq_max_neg_ord, pd]
theorem poleDivisor_pv_nonneg (a : M.F) : 0 ≤ M.pv a := le_sup_left
theorem poleDegree_pd_nonneg (a : M.F) : 0 ≤ M.pd a := by
  rw [poleDegree_eq_deg_poleDivisor, ← deg_zero (k := k) (F := M.F)]; exact deg_mono (M.poleDivisor_pv_nonneg a)
theorem pd_le_deg_of_mem_ll {a : M.F} {D : Dv k M.F} (hD : 0 ≤ D) (h : a ∈ LL D) : M.pd a ≤ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg D := by
  rw [poleDegree_eq_deg_poleDivisor]
  refine deg_mono fun P => ?_
  have := hD P
  rw [pv_apply_eq_max_neg_ord]
  rcases h with rfl | h
  · simpa [ord_zero] using this
  · have := h P
    simp only [Finsupp.coe_zero, Pi.zero_apply] at *
    omega
theorem mem_riemannRoch_poleDivisor (a : M.F) : a ∈ LL (M.pv a) := Or.inr fun P => by rw [pv_apply_eq_max_neg_ord]; omega
theorem pd_mul_le_add (a b : M.F) : M.pd (a * b) ≤ M.pd a + M.pd b := by
  rw [M.poleDegree_eq_deg_poleDivisor a, M.poleDegree_eq_deg_poleDivisor b, ← deg_add]
  refine M.pd_le_deg_of_mem_ll (add_nonneg (M.poleDivisor_pv_nonneg a) (M.poleDivisor_pv_nonneg b)) ?_
  by_cases h : a * b = 0
  · exact Or.inl h
  refine Or.inr fun P => ?_
  rw [ord_mul P (left_ne_zero_of_mul h) (right_ne_zero_of_mul h), Finsupp.add_apply, pv_apply_eq_max_neg_ord, pv_apply_eq_max_neg_ord]; omega
theorem pd_add_le_add (a b : M.F) : M.pd (a + b) ≤ M.pd a + M.pd b := by
  rw [M.poleDegree_eq_deg_poleDivisor a, M.poleDegree_eq_deg_poleDivisor b, ← deg_add]
  refine M.pd_le_deg_of_mem_ll (add_nonneg (M.poleDivisor_pv_nonneg a) (M.poleDivisor_pv_nonneg b)) ?_
  by_cases h : a + b = 0
  · exact Or.inl h
  refine Or.inr fun P => (ord_add_ge P (Or.inr ?_) (Or.inr ?_)).resolve_left h <;>
    rw [Finsupp.add_apply, pv_apply_eq_max_neg_ord, pv_apply_eq_max_neg_ord] <;> omega
theorem poleDegree_neg (a : M.F) : M.pd (-a) = M.pd a := by simp only [pd, ord_neg]
theorem pd_const_eq_zero (c : k) : M.pd (M.κ c) = 0 := by simp [pd, ord_const]
theorem poleDegree_zero : M.pd 0 = 0 := by simp [pd, ord_zero]
theorem poleDegree_one : M.pd 1 = 0 := by simp [pd, ord_one]
theorem pd_inv (a : M.F) : M.pd a⁻¹ = M.pd a := by
  have h : M.pv a⁻¹ = M.pv a + dv k a := Finsupp.ext fun P => by
    rw [Finsupp.add_apply, pv_apply_eq_max_neg_ord, pv_apply_eq_max_neg_ord, principal_divisor_apply_eq_ord, ord_inv]; omega
  rw [poleDegree_eq_deg_poleDivisor, poleDegree_eq_deg_poleDivisor, h, deg_add, deg_principal_divisor_eq_zero₂, add_zero]
theorem pd_add_const_eq (a : M.F) (c : k) : M.pd (a + M.κ c) = M.pd a := by
  have h1 := M.pd_add_le_add a (M.κ c)
  have h2 := M.pd_add_le_add (a + M.κ c) (M.κ (-c))
  rw [map_neg, add_neg_cancel_right, ← map_neg] at h2
  rw [pd_const_eq_zero] at h1 h2; omega
theorem neg_ord_le_poleDegree (a : M.F) (P : M.FunctionFieldPlace) : -ord P a ≤ M.pd a := by
  have h : Finsupp.single P (M.pv a P) ≤ M.pv a := fun Q => by
    rw [Finsupp.single_apply]; split_ifs with e
    · rw [e]
    · exact M.poleDivisor_pv_nonneg a Q
  have := deg_mono h
  rw [deg_single, pv_apply_eq_max_neg_ord, ← poleDegree_eq_deg_poleDivisor] at this; omega
theorem ord_le_poleDegree (a : M.F) (P : M.FunctionFieldPlace) : ord P a ≤ M.pd a := by
  have := M.neg_ord_le_poleDegree a⁻¹ P
  rwa [ord_inv, neg_neg, pd_inv] at this
theorem sum_poleOrder_le_poleDegree (a : M.F) (S : Finset M.FunctionFieldPlace) : ∑ P ∈ S, max 0 (-ord P a) ≤ M.pd a := by
  rw [poleDegree_eq_deg_poleDivisor, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg, Finsupp.sum_of_support_subset (M.pv a) (s := (M.pv a).support ∪ S) Finset.subset_union_left _ fun _ _ => rfl]
  simp only [← pv_apply_eq_max_neg_ord]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun P _ _ => M.poleDivisor_pv_nonneg a P
theorem poleDegree_x (h : FunctionAndNormValues₂) : M.pd M.x = M.deg := by
  rw [← ((h k M).2 none).2.1, pd]
  refine finsum_congr fun P => ?_
  by_cases hx : M.x ∈ P.1
  · have := (mem_iff_ord P _).1 hx
    rw [max_eq_left (by omega)]; simp [xp, hx]
  · have := (mem_iff_ord P _).not.1 hx
    rw [max_eq_right (by omega)]; simp [xp, e, hx]
end CoordinatisedFunctionField
end ProPGrothendieck.NodalCurveReduction
