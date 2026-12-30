import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootMultiplicityStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.TowerModule.UnipotentRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.TowerModule.Normaliser
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Frame.Matrix

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SO.C (IsOpenInvariant IsFrattiniTrivial IsDualBasisOfForms)
open MulAut (conj)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
section
variable {U : Subgroup Y.Q} {I : Type} [Fintype I] [DecidableEq I] {l : I → Y.Q → ℤ_[p]} {x : I → Y.Q} (b : IsDualBasisOfForms U l x)
include b
theorem matrix_eq_zero_of_frA_eq_zero {D : SenTheoryCharts.Mx I ℚ_[p]} (h : ∀ m, IsZeroExtendedHom U m → frA l x D m = 0) : D = 0 := Matrix.ext fun i j => by
  have := congrFun (h _ (C.isForm_padicComplex_comp (b.1 i).1)) (x j)
  rw [frame_action_apply_basis b] at this
  simp only [Function.comp_apply, (b.1 i).2.2, apply_ite, map_one, map_zero, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.zero_apply] at this
  exact (map_eq_zero _).1 this
theorem isNilpotent_frP_sub_one {k : MulAut Y.Q} (c : Continuous k) (e : IsOpenInvariant k U) (u : SO.U.isUnipotentOnForms U k) : IsNilpotent (frP l x k - 1) :=
  u.imp fun n h => matrix_eq_zero_of_frA_eq_zero b fun m hm => (pb_sub_one_pow_eq_frA b c e n hm).symm.trans (h m hm)
end
theorem mem_of_unipotent_eq_conj_mul {U : Subgroup Y.Q} {A B : MulAut Y.Q} {η : Y.Q} (pB : C.IsFrattiniTrivial p B) (cA : Continuous A) (eA : C.IsOpenInvariant A U) (eB : C.IsOpenInvariant B U) (uA : SO.U.isUnipotentOnForms U A) (uB : SO.U.isUnipotentOnForms U B) (h : A = MulAut.conj η * B) : η ∈ U := by
  obtain ⟨g, x, l, -, b⟩ := C.exists_surface_generators_dual_basis Y eA.1
  have cB := pB.1
  have cj : ∀ v : Y.Q, Continuous (conj v) := fun v => (C.hasMultiplier_conj_one v).1
  have eη : IsOpenInvariant (conj η) U := by
    have := eA.mul eB.inv
    rwa [h, mul_inv_cancel_right] at this
  obtain ⟨j, H⟩ := twisted_pow_eq_conj_mul_pow pB η eA.1
  obtain ⟨v, hv, e⟩ := H j le_rfl
  have ev : IsOpenInvariant (conj v) U := ⟨eA.1, fun y => ⟨fun m => by simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hv) m) hv, fun m => mul_mem (mul_mem hv m) (inv_mem hv)⟩⟩
  have E := congrArg (frP l (Subtype.val ∘ x)) e
  rw [← h, fr_pow b cA eA, fr_mul b (cj v) ev, fr_in b hv, one_mul, fr_pow b cB eB] at E
  have i1 : frP l (Subtype.val ∘ x) B * frP l (Subtype.val ∘ x) B⁻¹ = 1 := by rw [← fr_mul b cB eB, mul_inv_cancel, fr_one b]
  have i2 : frP l (Subtype.val ∘ x) B⁻¹ * frP l (Subtype.val ∘ x) B = 1 := by rw [← fr_mul b (C.continuous_inv_mulAut_of_t2 cB) eB.inv, inv_mul_cancel, fr_one b]
  have ab := eq_of_pow_eq_of_unipotent (F := ℚ_[p]) i1 i2 (isNilpotent_frP_sub_one b cA eA uA) (isNilpotent_frP_sub_one b cB eB uB) (pow_ne_zero j (Fact.out : p.Prime).ne_zero) E
  have e1 : frP l (Subtype.val ∘ x) (conj η) = 1 := by
    have := congrArg (frP l (Subtype.val ∘ x)) h
    rw [fr_mul b (cj η) eη, ab] at this
    calc frP l (Subtype.val ∘ x) (conj η) = frP l (Subtype.val ∘ x) (conj η) * (frP l (Subtype.val ∘ x) B * frP l (Subtype.val ∘ x) B⁻¹) := by rw [i1, mul_one]
      _ = 1 := by rw [← mul_assoc, ← this, i1]
  exact mem_of_normaliser_fixes_forms eA.1 eη.2 fun m hm y _ => by
    have := congrFun (comp_eq_frame_action_frame_matrix b hm (cj η) eη) y
    rw [e1, frame_action_one₂ b hm] at this
    exact this
end ProPGrothendieck.SO.A.B
