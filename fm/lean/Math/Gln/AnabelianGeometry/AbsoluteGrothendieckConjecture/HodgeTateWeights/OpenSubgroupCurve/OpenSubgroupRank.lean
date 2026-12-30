import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.RankFormulas.SchreierFormula
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspGroups.Rank

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.Lc
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights
variable (p : ℕ) [Fact p.Prime]

theorem exists_isFreeProPBasis_rank_eq_one_add_index_mul (X : R.Ctx p) {n : ℕ} {α β : Fin 0 → X.F} {x : Fin n → X.F} (hn : 3 ≤ n)
    (hM : MarkSys p α β x) (hFr : IsFreeProP p (⊤ : Subgroup X.F)) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) :
    ∃ (R : ℕ) (b : Fin R → V), IsFreeProPBasis p V R b ∧ R = 1 + V.index * (n - 2) := by
  obtain ⟨h, a, ha⟩ := hFr
  obtain ⟨h', a', ha', he⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.RankFormulas.schreier_exists_freeSys_rank p X.proP a ha V hV
  have h1 := AbsoluteGrothendieck.TowerFormsPoints.CU.finrank_continuousHom_top_add_one p hM
  rw [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.RankFormulas.finrank_hc_eq_of_freeSys p ⊤ isOpen_univ a ha] at h1
  refine ⟨h', a', fun P _ _ hP α => ha' P hP α, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hh : h = m + 2 := by omega
  subst hh
  have e2 : m + 3 - 2 = m + 1 := by omega
  rw [e2]
  have e3 : 1 + V.index * (m + 2) = (1 + V.index * (m + 1)) + V.index := by ring
  omega

end AbsoluteGrothendieck.CurveHodgeTateWeights.Lc
