import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.DoubleGraphOfGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.DoubleGenerators

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section

section
variable {p : ℕ} [Fact p.Prime]
  {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D] [TotallyDisconnectedSpace D]
  {k n G0 : ℕ} {G : CuspidalGraphOfGroups F k n} {x : Fin n → F} {A B : Fin G0 → (⊤ : Subgroup D)} {i i' : F →* D}
  {r : D →* F} {t : Fin n → D} {c0 : Fin n}

theorem doubleGraph_half_connected (j : F →* D) (hj : Continuous j) (hC : G.Conn p) (w : Fin (G.r + 1) → Fin (G.r + 1 + (G.r + 1)))
    (b : Fin (G.r + 1 + (G.r + 1)) → D → ZMod p) (hb : ∀ v, IsLocallyConstant (b v))
    (hinv : ∀ a (f : D), ∀ d ∈ G.D a, b (w a) (f * j d) = b (w a) f)
    (hedge : ∀ e (f : D), b (w (G.vo e)) (f * j (G.t e)) = b (w (G.vt e)) f)
    (g : D) (a a' : Fin (G.r + 1)) (z z' : F) : b (w a) (g * j z) = b (w a') (g * j z') := by
  refine hC (fun a z => b (w a) (g * j z)) (fun a => (hb _).comp_continuous (continuous_const.mul hj))
    (fun a f d hd => ?_) (fun e f => ?_) a a' z z'
  · show b _ (g * j (f * d)) = b _ (g * j f)
    rw [map_mul, ← mul_assoc]
    exact hinv a _ d hd
  · show b _ (g * j (f * G.t e)) = b _ (g * j f)
    rw [map_mul, ← mul_assoc]
    exact hedge e _

theorem doubleGraph_connected (hD : Dbl p x A B i i' r t c0) (hC : G.Conn p) (dj : Fin n → F)
    (b : Fin (G.r + 1 + (G.r + 1)) → D → ZMod p) (hb : ∀ v, IsLocallyConstant (b v))
    (hinv : ∀ v (f : D), ∀ d ∈ doubleVertexGroup G i i' v, b v (f * d) = b v f)
    (hedge : ∀ E (f : D), b (doubleGraphEdgeOrigin G E) (f * doubleGraphEdgeElement G i i' t dj E) = b (doubleGraphEdgeTarget G E) f) :
    ∀ v v' (f f' : D), b v f = b v' f' := by
  have sL := doubleGraph_half_connected i hD.2.2.1 hC (Fin.castAdd (G.r + 1)) b hb
    (fun a f d hd => hinv _ f _ (by rw [doubleVertexGroup_castAdd]; exact ⟨d, hd, rfl⟩))
    (fun e f => by simpa only [doubleGraphEdgeOrigin, doubleGraphEdgeTarget, doubleGraphEdgeElement, Fin.append_left] using hedge (Fin.castAdd n (Fin.castAdd k e)) f)
  have sR := doubleGraph_half_connected i' hD.2.2.2.1 hC (Fin.natAdd (G.r + 1)) b hb
    (fun a f d hd => hinv _ f _ (by rw [doubleVertexGroup_natAdd]; exact ⟨d, hd, rfl⟩))
    (fun e f => by
      simpa only [doubleGraphEdgeOrigin, doubleGraphEdgeTarget, doubleGraphEdgeElement, Fin.append_left, Fin.append_right] using
        hedge (Fin.castAdd n (Fin.natAdd k e)) f)
  have hL : ∀ a g, b (Fin.castAdd (G.r + 1) a) g = b (Fin.castAdd (G.r + 1) 0) g := fun a g => by
    simpa using sL g a 0 1 1
  have hR : ∀ a g, b (Fin.natAdd (G.r + 1) a) g = b (Fin.natAdd (G.r + 1) 0) g := fun a g => by
    simpa using sR g a 0 1 1
  have hLi : ∀ g z, b (Fin.castAdd (G.r + 1) 0) (g * i z) = b (Fin.castAdd (G.r + 1) 0) g := fun g z => by
    simpa using sL g 0 0 z 1
  have hRi : ∀ g z, b (Fin.natAdd (G.r + 1) 0) (g * i' z) = b (Fin.natAdd (G.r + 1) 0) g := fun g z => by
    simpa using sR g 0 0 z 1
  have hleg : ∀ j g, b (Fin.natAdd (G.r + 1) 0) (g * t j) = b (Fin.castAdd (G.r + 1) 0) g := by
    intro j g
    have h1 := hedge (Fin.natAdd (k + k) j) (g * t j * i' (dj j))
    simp only [doubleGraphEdgeOrigin, doubleGraphEdgeTarget, doubleGraphEdgeElement, Fin.append_right] at h1
    rw [hL, hR, hRi] at h1
    rw [← h1, show g * t j * i' (dj j) * (doubleLegJoiningElement i i' t dj j)⁻¹ = g * i (dj j) by simp only [doubleLegJoiningElement, map_inv]; group, hLi]
  have heq : ∀ g, b (Fin.natAdd (G.r + 1) 0) g = b (Fin.castAdd (G.r + 1) 0) g := fun g => by
    simpa [hD.2.2.2.2.2.2.2.1] using hleg c0 g
  let H : Subgroup D :=
    { carrier := {y | ∀ g, b (Fin.castAdd (G.r + 1) 0) (g * y) = b (Fin.castAdd (G.r + 1) 0) g}
      one_mem' := fun g => by rw [mul_one]
      mul_mem' := fun {a c} ha hc g => by rw [← mul_assoc, hc, ha]
      inv_mem' := fun {a} ha g => by
        show b _ (g * a⁻¹) = b _ g
        rw [← ha (g * a⁻¹), inv_mul_cancel_right] }
  have hH : IsClosed (H : Set D) := by
    show IsClosed {y | ∀ g, b (Fin.castAdd (G.r + 1) 0) (g * y) = b (Fin.castAdd (G.r + 1) 0) g}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun g => ((hb _).comp_continuous (continuous_const.mul continuous_id)).isClosed_fiber _
  have hall := fn_gen hD H hH (fun z g => hLi g z) (fun z g => by rw [← heq, ← heq, hRi])
    (fun j g => by rw [← hleg j g, heq])
  have hc : ∀ v f, b v f = b (Fin.castAdd (G.r + 1) 0) 1 := by
    intro v f
    induction v using Fin.addCases with
    | left a => rw [hL, ← hall f 1, one_mul]
    | right a => rw [hR, heq, ← hall f 1, one_mul]
  intro v v' f f'
  exact (hc v f).trans (hc v' f').symm
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
