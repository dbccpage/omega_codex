import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.GradedSenMatrix
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.AbelRelation₃
open Matrix
noncomputable section

theorem trace_eq_sub_card_weight_zero {K : Type} [Field K] {R n : ℕ} (T : Matrix (Fin R) (Fin R) K) (π : (Fin R → K) →ₗ[K] (Fin n → K))
    (hπ : Function.Surjective π) (w : Fin n → ℕ) (hw : ∀ l, w l ≤ 1) (dl y : Fin n → K) (hy : y ⬝ᵥ dl = 0)
    (h1 : ∀ x, π x = 0 → T *ᵥ x = x) (h2 : ∀ x, π (T *ᵥ x) = (fun l => (w l : K) * π x l) + (π x ⬝ᵥ dl) • y) :
    T.trace = (R : K) - (Fintype.card {l // w l = 0} : ℕ) := by
  classical
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hπ)
  have hs' : ∀ x, π (s x) = x := fun x => LinearMap.congr_fun hs x
  let Q : (Fin R → K) →ₗ[K] (Fin R → K) := LinearMap.id - Matrix.toLin' T
  have hQ : Q = (Q ∘ₗ s) ∘ₗ π := LinearMap.ext fun x => by
    have h3 := h1 (x - s (π x)) (by rw [map_sub, hs', sub_self])
    simp only [Q, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, Matrix.toLin'_apply]
    rw [Matrix.mulVec_sub] at h3
    linear_combination -h3
  have t1 : LinearMap.trace K _ Q = (R : K) - T.trace := by
    simp only [Q, map_sub, LinearMap.trace_id, Matrix.trace_toLin'_eq]
    simp
  have t2 : LinearMap.trace K _ (π ∘ₗ (Q ∘ₗ s)) = ∑ l, (1 - (w l : K) - y l * dl l) := by
    rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n)), Matrix.trace]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Q, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, Matrix.toLin'_apply, map_sub, h2, hs', Pi.basisFun_apply, Pi.basisFun_repr,
      Finsupp.coe_sub, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, single_dotProduct, smul_eq_mul]
    ring
  have t3 : ∑ l, (1 - (w l : K)) = (Fintype.card {l // w l = 0} : ℕ) := by
    rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hw l) with h | h <;> simp [h]
  rw [← LinearMap.trace_comp_comm', ← hQ, t1, Finset.sum_sub_distrib, t3, show ∑ l, y l * dl l = 0 from hy] at t2
  linear_combination -t2

theorem trace_graded_eq_trace {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ}
    {F : Subfield CC} {β : (Fin h → ℤ_[p]) → CC} {T T' : Matrix (Fin R) (Fin R) (PowerSeries CC)}
    {d : Fin R → PowerSeries CC} {C : Submodule (PowerSeries CC) (Fin R → PowerSeries CC)}
    (hG : ClosedSurfaceClasses.Grd F β T d C T') : T'.trace = T.trace := by
  classical
  obtain ⟨-, h1, h2, h3, -⟩ := hG
  have h4 : (T' - T) ^ 3 = 0 := Matrix.ext_iff_mulVec.2 fun v => by
    have a : d ⬝ᵥ ((T' - T) *ᵥ v) = 0 := by rw [Matrix.sub_mulVec, dotProduct_sub, h3, sub_self]
    have b := h1 _ ⟨1, one_ne_zero, by rw [one_smul]; exact h2 _ a⟩
    rw [← Matrix.sub_mulVec, ← sub_eq_zero, ← Matrix.sub_mulVec] at b
    rw [pow_three, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, b, Matrix.zero_mulVec]
  rw [← sub_eq_zero, ← Matrix.trace_sub]
  exact (Matrix.isNilpotent_trace_of_isNilpotent ⟨3, h4⟩).eq_zero

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.AbelRelation₃
