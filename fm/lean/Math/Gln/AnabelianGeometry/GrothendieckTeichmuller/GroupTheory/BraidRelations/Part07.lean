import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part04

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K

theorem D3Of_holds : BraidActionImplication2 := by
  intro hW hDY hD2 G _ φ μ o hP n σ hB
  obtain ⟨w1, w2, w3, _, _⟩ := hW G n σ hB
  have kt : ∀ g v s : G, Commute g v → Commute g s → Commute g (tA φ μ v s) := by
    intro g v s hv hs
    have hf := o.kf hv (hs.pow_right 2)
    show Commute g ((φ v (s ^ 2))⁻¹ * (μ s * μ s * s) * φ v (s ^ 2))
    exact (hf.inv_right.mul_right (((o.km hs).mul_right (o.km hs)).mul_right hs)).mul_right hf
  have vs : ∀ i, i + 1 ≤ n → yy σ i * σ i * yy σ i * σ i = σ i * yy σ i * σ i * yy σ i := by
    intro i hi
    have := (w3 i (i + 1) (by omega) hi).eq
    simp only [yy] at this
    simpa only [mul_assoc] using this
  have lmm : ∀ a b : G, Commute a b → lm μ (a * b) = lm μ a * lm μ b := by
    intro a b h
    have h1 : Commute a (μ b) := o.km h
    have h2 : Commute b (μ a) := o.km h.symm
    have h3 : Commute (μ a) (μ b) := o.km h2.symm
    unfold lm
    rw [o.mul a b h]
    calc μ a * μ b * (μ a * μ b) * (a * b) = μ a * (μ b * μ a) * (μ b * a) * b := by
          simp only [mul_assoc]
      _ = μ a * (μ a * μ b) * (a * μ b) * b := by rw [← h3.eq, ← h1.eq]
      _ = μ a * μ a * (μ b * a) * μ b * b := by simp only [mul_assoc]
      _ = μ a * μ a * (a * μ b) * μ b * b := by rw [← h1.eq]
      _ = μ a * μ a * a * (μ b * μ b * b) := by simp only [mul_assoc]
  have hyy : ∀ i ≤ n, yy (sa φ μ σ) i = lm μ (yy σ i) := by
    intro i
    induction i with
    | zero => intro _; simp only [yy, lm, o.m1, mul_one]
    | succ i ih =>
      intro hi
      simp only [yy]
      rw [ih (by omega)]
      exact hDY G φ μ o (yy σ i) (σ i) (vs i hi)
  have omy : ∀ k j, j ≤ k → k ≤ n → Commute (om σ j) (yy σ k) := by
    intro k j
    induction j with
    | zero => intro _ _; exact Commute.one_left _
    | succ j ih =>
      intro hj hk
      simp only [om]
      exact (ih (by omega) hk).mul_left (w3 j k (by omega) hk)
  have hom : ∀ k ≤ n + 1, om (sa φ μ σ) k = lm μ (om σ k) := by
    intro k
    induction k with
    | zero => intro _; simp only [om, lm, o.m1, mul_one]
    | succ k ih =>
      intro hk
      simp only [om]
      rw [ih (by omega), hyy k (by omega), lmm _ _ (omy k k le_rfl (by omega))]
  refine ⟨⟨?_, ?_⟩, hyy, hom⟩
  · intro i hi
    have hB3 : B3 (yy σ i) (σ i) (σ (i + 1)) :=
      ⟨vs i (by omega), (w2 (i + 1) i (by omega) hi).symm, hB.1 i hi⟩
    exact hD2 G φ μ o _ _ _ hB3 (hP _ _ _ hB3)
  · intro i j hij hj
    have c1 : Commute (σ j) (sa φ μ σ i) :=
      kt _ _ _ (w2 j i (by omega) hj) (hB.2 i j hij hj).symm
    have c2 : Commute (yy σ j) (sa φ μ σ i) :=
      kt _ _ _ (w3 j i (by omega) (by omega)) (w1 i j hij (by omega)).symm
    exact kt _ _ _ c2.symm c1.symm

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
