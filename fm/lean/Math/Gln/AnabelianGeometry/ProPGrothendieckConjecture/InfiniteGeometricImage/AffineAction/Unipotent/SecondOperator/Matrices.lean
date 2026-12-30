import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.SecondOperator.VanishingMinors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Planes.GenericPointData

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries Matrix ProPGrothendieck.SO.P ProPGrothendieck.SO.F ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
attribute [local instance 2000] tR
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {G : Subgroup (MulAut Q)} {U : Subgroup Q} {θ d : MulAut Q →₀ ℂ_[p]} {x : Q → ℂ_[p]} {a : Q → Polynomial ℂ_[p]} {t : U →* ℂ_[p]}
  {h : ℕ} {z : Fin h ⊕ Fin h → U} {α β : ℂ_[p]} {E : U → PolynomialPowerSeries ℂ_[p]⟦X⟧}
theorem operators_and_brackets_on_graded_span (H : AdK p G) (o : IsOpen (U : Set Q)) (m : ∀ k ∈ θ.support ∪ d.support, k ∈ G) {r} {b : Fin r → U → PolynomialPowerSeries ℂ_[p]⟦X⟧} {μ : Fin r → ℂ_[p]} {B : Matrix (Fin r) (Fin r) (PolynomialPowerSeries ℂ_[p]⟦X⟧)} (q : ∀ c ∈ PlaneCocycles E, ∀ i n j, IsPolynomialAlongLayer (xt i n j c)) (hb : ∀ i, b i ∈ PlaneCocycles E)
    (s : ∀ i, ActsOnCoefficients (lw θ) (b i) (D0 α β ∘ b i - μ i • b i) ∧ ActsOnCoefficients (lw d) (b i) ((fun y => X * dw (b i y)) - ∑ j, B j i • b j)) (l : _) (el : l = Fintype.linearCombination (PolynomialPowerSeries ℂ_[p]⟦X⟧) b) :
    (∀ x, IsCoefficientwiseImage (lw θ) (l x) (a0 α β ∘ l x - l fun a => D0 α β (x a) + μ a • x a)) ∧ ∀ j x, IsCoefficientwiseImage (ad θ d α β j) (l x) ((if j = 0 then aw ∘ l x else 0) - (-1 : PolynomialPowerSeries ℂ_[p]⟦X⟧) ^ j • l (de α β μ B j x)) := by
  have t := (lo_lw_and_lo_ad (α := α) (β := β) H o m 0).1
  have z {L : (Q → ℂ_[p]) → _} (h : Lo U L) : IsCoefficientwiseImage (U := U) L 0 0 := fun i n j => by rw [map_zero]; exact (h.g (adP H).zero_mem).zero_mem
  have S {L : (Q → ℂ_[p]) → _} (h : Lo U L) {b' : Fin r → U → _} (a : ∀ i, ActsOnCoefficients L (b i) (b' i)) (x : Fin r → _) : IsCoefficientwiseImage L (l x) (∑ i, x i • b' i) := by
    rw [el, Fintype.linearCombination_apply]
    induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
    | empty => exact z h
    | insert i u w I => rw [Finset.sum_insert w, Finset.sum_insert w]; exact ((h.ax (q _ (hb i)) (a i)).mul h _).add h I
  have T (x) : IsCoefficientwiseImage (lw θ) (l x) (a0 α β ∘ l x - l fun a => D0 α β (x a) + μ a • x a) := by
    convert S t (fun i => (s i).1) x using 1
    ext1 y
    simp only [el, Fintype.linearCombination_apply, Pi.sub_apply, Function.comp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, a0_mul₂, ← a0_eq_D0, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp only [Algebra.smul_def]; ring
  refine ⟨T, fun j => ?_⟩
  induction j with
  | zero =>
    intro x
    convert S (lo_lw_and_lo_ad (α := α) (β := β) H o m 0).2 (fun i => (s i).2) x using 1
    ext1 y
    simp only [el, de, Fintype.linearCombination_apply, Pi.sub_apply, Pi.add_apply, Function.comp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, aw_mul, ← aw_eq_X_mul_dw, if_true, pow_zero, one_mul, Function.iterate_zero, id,
      mulVec, dotProduct, add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_left_comm (x _), mul_assoc]; ring
  | succ j I =>
    intro x i n e
    have A := (lo_lw_and_lo_ad (α := α) (β := β) H o m j).2
    have h1 := ((show IsCoefficientwiseImage (lw θ) (if j = 0 then aw ∘ l x else 0) (if j = 0 then aw ∘ _ else 0) by split_ifs; exacts [(T x).w t, z t]).sub t ((T (de α β μ B j x)).mul t ((-1) ^ j)) i n e).2
    have h2 := (((I x).d0 (α := α) (β := β) A).sub A (I fun a => D0 α β (x a) + μ a • x a) i n e).2
    refine ⟨(T x i n e).1, ?_⟩
    rw [ad, Function.iterate_succ_apply', ← ad]
    simp only [br, Pi.add_apply, Pi.smul_apply]
    rw [← (I x i n e).2, ← (T x i n e).2, ← h1, ← h2, ← map_smul (xt i n e), ← map_sub, ← map_add, de_succ_eq_bracket, map_sub l, map_sub l, LinearMap.map_smul_of_tower]
    congr 1
    ext1 y
    have (f : PolynomialPowerSeries ℂ_[p]⟦X⟧) : a0 α β ((-1) ^ j * f) = (-1) ^ j * a0 α β f := by rcases neg_one_pow_eq_or (PolynomialPowerSeries ℂ_[p]⟦X⟧) j with u | u <;> simp [u]
    by_cases u : j = 0 <;> simp only [u, j.succ_ne_zero, if_true, if_false, zero_add, one_ne_zero, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Function.comp, smul_eq_mul, map_sub, map_zero, this, a0_aw_comm, pow_zero, one_mul] <;> simp only [Algebra.smul_def] <;> ring
variable (K : cocyclePointHypotheses p G z) (n : t4P U x a) (ht : t ∈ FiniteOrderCharacters₂ p U)
include K n ht
theorem exists_operator_matrices_preserving_cocycles (m : ∀ k ∈ θ.support ∪ d.support, k ∈ G) (x1 : lw θ x = α • x) (x2 : lw d x = 0) (a1 : ∀ n, lw θ (fun y => (a y).coeff n) = fun y => (β • a y + (a y).derivative).coeff n)
    (a2 : ∀ n, lw d (fun y => (a y).coeff n) = fun y => (Polynomial.C (x y)).coeff n) :
    ∃ A B, t4R x a t z (lw θ) A ∧ t4R x a t z (lw d) B ∧ (a0 α β ∘ (PlaneCharacter x a t - 1) - fun y => ∑ e, A y e * (PlaneCharacter x a t - 1) (z e)) = 0 ∧ (∀ c ∈ PlaneCocycles (PlaneCharacter x a t), (a0 α β ∘ c - fun y => ∑ e, A y e * c (z e)) ∈ PlaneCocycles (PlaneCharacter x a t)) ∧
      (aw ∘ (PlaneCharacter x a t - 1) - fun y => ∑ e, B y e * (PlaneCharacter x a t - 1) (z e)) = 0 ∧ ∀ c ∈ PlaneCocycles (PlaneCharacter x a t), (aw ∘ c - fun y => ∑ e, B y e * c (z e)) ∈ PlaneCocycles (PlaneCharacter x a t) := by
  have m1 := fun k o => m k (Finset.mem_union_left _ o)
  have m2 := fun k o => m k (Finset.mem_union_right _ o)
  have l1 := lo_lw_of_support_subset K.1 K.2.1 m1
  have l2 := lo_lw_of_support_subset K.1 K.2.1 m2
  obtain ⟨A, hA⟩ := t4_hat K n ht m1
  obtain ⟨B, hB⟩ := t4_hat K n ht m2
  obtain ⟨s1, s2⟩ := t4_st K n ht m1 hA (a0 α β) a0_mul₂ (fun i k j y => by
    have (j : ℕ) : j * a y ^ (j - 1) * (β • a y + (a y).derivative) = (j * β) • a y ^ j + (a y ^ j).derivative := by
      rw [Polynomial.derivative_pow]; cases j <;> simp [Polynomial.smul_eq_C_mul]; ring
    rw [t4_ex K.1 m1 K.2.1 ht n.1 n.2.2 a1, a0_eq_D0, cf_D0_eq_weight_mul_add, cf_Ex_eq, cf_Ex_eq, this, x1, Polynomial.coeff_add, Polynomial.coeff_smul, Polynomial.coeff_derivative]
    cases i <;> simp <;> ring) fun _ _ q i n j => (q.d0 l1 i n j).1
  obtain ⟨s3, s4⟩ := t4_st K n ht m2 hB aw aw_mul (fun i k j y => by
    rw [t4_ex K.1 m2 K.2.1 ht n.1 n.2.2 a2, aw_eq_X_mul_dw, x2]
    cases j with
    | zero => simp
    | succ j =>
      have := (Nat.cast_ne_zero (R := ℂ_[p])).2 j.factorial_ne_zero
      have := (Nat.cast_ne_zero (R := ℂ_[p])).2 i.factorial_ne_zero
      have := Nat.cast_add_one_ne_zero (R := ℂ_[p]) j
      have := Nat.cast_add_one_ne_zero (R := ℂ_[p]) i
      rw [cf_succ_X_mul, cf_dw_eq_succ_mul, cf_Ex_eq, Polynomial.coeff_mul_C, Nat.add_sub_cancel, ← nsmul_eq_mul (j + 1), Polynomial.coeff_smul, nsmul_eq_mul, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; simp only [Pi.zero_apply]; field_simp; ring) fun c _ q i n j => (q.w l2 i n j).1
  exact ⟨A, B, hA, hB, s1, s2, s3, s4⟩
end ProPGrothendieck.SO.A.U
