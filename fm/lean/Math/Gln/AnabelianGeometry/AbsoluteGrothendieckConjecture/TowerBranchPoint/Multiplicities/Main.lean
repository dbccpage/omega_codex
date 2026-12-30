import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Multiplicities.ChainStep
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Multiplicities.Composition

namespace AbsoluteGrothendieck.W82.Mu
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72
noncomputable section

theorem mu_main (p : ℕ) [Fact p.Prime] (h : In p) : TotalMultiplicityOverClass p := by
  classical
  intro X A M z W hz hW
  induction hW with
  | refl =>
    refine ⟨M, z, LinearMap.id, Equiv.refl _, RingEquiv.refl _, rfl, hz,
      ⟨le_rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, fun κ XX hX => ?_⟩
    have hc := mu_cnt h.h.cl z 0 1 one_pos z.m (fun x => (one_mul _).symm) XX
      (fun x hx x' hx' ⟨a, ha⟩ => hX.2.1 x hx x' hx' ⟨a, by rw [ha]; simp⟩)
      (fun x hx => by
        obtain ⟨x0, hx0, a, ha⟩ := hX.2.2 x hx
        exact ⟨x0, hx0, a, by rw [ha]; simp⟩) κ
    rw [Subgroup.relIndex_self, one_mul]
    exact hc.trans (by simp)
  | step M' k W hc hF hk ih =>
    obtain ⟨M1, z1, j1, ι1, φ1, e1, hz1, hs1, F1⟩ := ih
    obtain ⟨M2, z2, j2, ι2, φ2, e2, hz2, hs2, F2⟩ := mu_one h z1 hz1 hF e1.symm hk
    refine ⟨M2, z2, j1 ∘ₗ j2, ι1.trans ι2, φ1.trans φ2, e2, hz2, mu_sub_trans hs1 hs2, fun κ XX hX => ?_⟩
    have hWle : W ≤ M'.V := fun v hv => ((hk v).mp hv).1
    have hle : M'.V ≤ M.V := (AbsoluteGrothendieck.W82.Md.isOpen_le_normal_of_kernelChain M.ex.1 hc).2.1
    rw [mu_comp h.h.cl hs1 _ _ F1 F2 κ XX hX, e1, Subgroup.relIndex_mul_relIndex W M'.V M.V hWle hle]

end
end AbsoluteGrothendieck.W82.Mu
