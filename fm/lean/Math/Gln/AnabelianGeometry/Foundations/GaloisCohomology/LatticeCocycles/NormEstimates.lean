import Gln.AnabelianGeometry.Foundations.GaloisCohomology.LatticeCocycles.TowerElement

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

namespace LatticeFormBounds

open GeometricLiftSelection

theorem latticeFormVector_add {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] (j : O →+* EllAdicAlgClosure l) {m : Type} [Fintype m]
    [DecidableEq m] (P : Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (f f' : Module.Dual O (m → O)) :
    LatticeFormVector j P (f + f') = LatticeFormVector j P f + LatticeFormVector j P f' := by
  unfold LatticeFormVector; rw [← Matrix.mulVec_add]; congr 1; funext i; simp

theorem latticeFormVector_zero {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] (j : O →+* EllAdicAlgClosure l) {m : Type} [Fintype m]
    [DecidableEq m] (P : Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) : LatticeFormVector j P (0 : Module.Dual O (m → O)) = 0 := by
  unfold LatticeFormVector; simp only [LinearMap.zero_apply, map_zero]; exact Matrix.mulVec_zero _

theorem latticeFormVector_smul {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] (j : O →+* EllAdicAlgClosure l) {m : Type} [Fintype m]
    [DecidableEq m] (P : Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (o : O) (f : Module.Dual O (m → O)) :
    LatticeFormVector j P (o • f) = j o • LatticeFormVector j P f := by
  unfold LatticeFormVector; rw [← Matrix.mulVec_smul]; congr 1; funext i; simp [smul_eq_mul]

theorem mem_smul_top {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M] (I : Ideal O)
    {f : Module.Dual O M} (hf : f ∈ I • (⊤ : Submodule O (Module.Dual O M))) (x : M) : f x ∈ I := by
  refine Submodule.smul_induction_on (p := fun f : Module.Dual O M => f x ∈ I) hf ?_ ?_
  · intro r hr n _; simpa using I.mul_mem_right (n x) hr
  · intro a b ha hb; simpa using I.add_mem ha hb

theorem mulVec_bound {l : ℕ} [Fact l.Prime] {m : Type} [Fintype m] (A : Matrix m m (EllAdicAlgClosure l)) (u : m → EllAdicAlgClosure l)
    (r : ℝ) (hr : 0 ≤ r) (hu : ∀ i, ‖u i‖ ≤ r) : ‖A.mulVec u‖ ≤ (∑ k, ∑ i, ‖A k i‖) * r := by
  have h0 : 0 ≤ (∑ k, ∑ i, ‖A k i‖) * r :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hr
  refine (pi_norm_le_iff_of_nonneg h0).mpr fun k => ?_
  change ‖∑ i, A k i * u i‖ ≤ _
  calc ‖∑ i, A k i * u i‖ ≤ ∑ i, ‖A k i * u i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖A k i‖ * r := Finset.sum_le_sum fun i _ =>
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hu i) (norm_nonneg _))
    _ = (∑ i, ‖A k i‖) * r := by rw [Finset.sum_mul]
    _ ≤ (∑ k, ∑ i, ‖A k i‖) * r := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun k => ∑ i, ‖A k i‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ k)) hr

theorem norm_l_lt_one (l : ℕ) [Fact l.Prime] : ‖(l : EllAdicAlgClosure l)‖ < 1 := by
  have : ((l : ℚ_[l]) : PadicAlgCl l) = (l : PadicAlgCl l) := map_natCast _ l
  change ‖(l : PadicAlgCl l)‖ < 1
  rw [← this, PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one

end LatticeFormBounds

end AffineCurveCorrespondences
end G
end PadicSections
