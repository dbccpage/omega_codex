import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.MaximalProcyclic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ MulAction

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]

theorem markSys_noncommutative_atEveryPrime [TotallyDisconnectedSpace F] (hp : 2 ≤ p) (hP : ProP p F) {g n : ℕ} {α β : Fin g → F}
    {x : Fin n → F} (hM : MarkSys p α β x) (hc : ∀ u v : F, u * v = v * u) : False := by
  obtain ⟨hmax, -, hmal⟩ := cuspDifferenceLowersWeight_holds₂_atEveryPrime p hp F g n α β x hP hM
  have hall : ∀ (j : Fin n) (s : F), s ∈ Cyc (x j) := fun j s =>
    (hmal j j s (x j) (hmax j).1 (grp_self _) (by rw [hc s, mul_inv_cancel_right]; exact grp_self _)).2
  obtain _ | _ | n := n
  · exact absurd hM.1 (by norm_num)
  · have e : (fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹) = fun _ => (1 : F) :=
      funext fun i => by rw [hc (α i) (β i)]; group
    have h := hM.2.2.1
    simp only [rel] at h
    rw [e, List.ofFn_const, List.prod_replicate, one_pow, one_mul] at h
    apply (hmax 0).1
    simpa using h
  · have h := (hmal 0 1 1 (x 0) (hmax 0).1 (grp_self _) (hall 1 _)).1
    exact absurd (congrArg Fin.val h) (by simp)

end

end AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
