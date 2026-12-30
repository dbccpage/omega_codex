import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FreeQuotientStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Main

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.OrthogonalCycles
open AbsoluteGrothendieck.ProPSurfaceGroupDuality Matrix
noncomputable section

theorem orthogonal_annihilator_cycles : AbsoluteGrothendieck.UnramifiedTowerOpen.Alg_Cut := by
  intro R _ _ g n m u a b h hr hu h0 hz hh j
  obtain ⟨hG, -, -, -, hB, -⟩ := compactSupportCohomologyCone_holds R g n u hr
  have cupProductCompat := (openSubgroupFormulation_holds₃ R g n u hr).2.2.2.1
  have hJ : ∀ w : Gen g n → R, (∀ c, w (gx c) = 0) → UnderlyingCochain u w = w := fun w hw => by
    funext s
    rcases s with i | i | c
    · simp [UnderlyingCochain, jd]
    · simp [UnderlyingCochain, jd]
    · exact (congrArg (jd u (gx c) * ·) (hw c)).trans (by rw [mul_zero, hw c])
  have hJ0 : ∀ (w : Gen g n → R) (c : Fin n), UnderlyingCochain u w (gx c) = 0 := fun w c => by
    simp [UnderlyingCochain, jd, hu c]
  have hc : ∀ w : Gen g n → R, a j ⬝ᵥ (CupProductMatrix u *ᵥ w) = -(ev u (a j) (UnderlyingCochain u w)).z := fun w => by
    rw [← cupProductCompat, cup]
    simp [fun c => (h0 j c).1]
  obtain ⟨w, rfl⟩ := hG.2 h
  have h1 := hh (a j ᵥ* CupProductMatrix u) fun k => by
    rw [dotProduct_comm, ← dotProduct_mulVec, hc, hJ _ fun c => (h0 k c).2, hz, neg_zero]
  rw [bf, hB, ← dotProduct_mulVec, hc, hJ _ (hJ0 w)] at h1
  rw [hc, h1]

end
end AbsoluteGrothendieck.UnramifiedTowerOpen.OrthogonalCycles
