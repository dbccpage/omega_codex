import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part08

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open scoped commutatorElement
variable {G : Type} [Group G]
theorem q1_l (x : G) {y z : G} (h : ⁅y, z⁆ ∈ Subgroup.center G) : ⁅x * y, z⁆ = ⁅x, z⁆ * ⁅y, z⁆ := by
  rw [Subgroup.mem_center_iff.1 h, show ⁅x * y, z⁆ = x * ⁅y, z⁆ * x⁻¹ * ⁅x, z⁆ by simp only [commutatorElement_def]; group, Subgroup.mem_center_iff.1 h, mul_inv_cancel_right]
theorem q1_r {x z : G} (y : G) (h : ⁅x, z⁆ ∈ Subgroup.center G) : ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆ := by
  rw [show ⁅x, y * z⁆ = ⁅x, y⁆ * (y * ⁅x, z⁆ * y⁻¹) by simp only [commutatorElement_def]; group, Subgroup.mem_center_iff.1 h y, mul_inv_cancel_right]
theorem prod_ofFn_mul_of_mem_center {g : ℕ} (f c : Fin g → G) (h : ∀ i, c i ∈ Subgroup.center G) : (List.ofFn fun i => f i * c i).prod = (List.ofFn f).prod * (List.ofFn c).prod := by
  induction g with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    rw [ih _ _ fun i => h _, mul_assoc, mul_assoc, ← mul_assoc (c 0), ← Subgroup.mem_center_iff.1 (h 0), mul_assoc]
theorem q1_holds : Q1 := by
  intro G _ K g α β k k' h m
  have r : ∀ x, ∀ y ∈ K, ⁅x, y⁆ ∈ Subgroup.center G := fun x y o => h (Subgroup.commutator_mem_commutator trivial o)
  have l : ∀ x, ∀ y ∈ K, ⁅y, x⁆ ∈ Subgroup.center G := fun x y o => commutatorElement_inv x y ▸ inv_mem (r x y o)
  rw [rel, rel, ← prod_ofFn_mul_of_mem_center _ _ fun i => mul_mem (mul_mem (r _ _ (m i).2) (l _ _ (m i).1)) (r _ _ (m i).2)]
  congr 2
  funext i
  show ⁅α i * k i, β i * k' i⁆ = ⁅α i, β i⁆ * _
  rw [q1_l _ (l _ _ (m i).1), q1_r _ (r _ _ (m i).2), q1_r _ (r _ _ (m i).2)]
  simp only [mul_assoc]
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
