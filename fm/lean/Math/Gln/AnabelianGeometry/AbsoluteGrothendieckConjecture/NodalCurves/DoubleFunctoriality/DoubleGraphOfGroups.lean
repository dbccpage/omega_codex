import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Defs

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section

section
variable {F D : Type} [Group F] [Group D] {k n : ℕ} (G : CuspidalGraphOfGroups F k n) (i i' : F →* D)

def doubleLegJoiningElement (t : Fin n → D) (dj : Fin n → F) (j : Fin n) : D := i (dj j)⁻¹ * t j * i' (dj j)

def doubleVertexGroup : Fin (G.r + 1 + (G.r + 1)) → Subgroup D :=
  Fin.append (fun a => (G.D a).map i) (fun a => (G.D a).map i')

def doubleGraphEdgeOrigin : Fin (k + k + n) → Fin (G.r + 1 + (G.r + 1)) :=
  Fin.append (Fin.append (fun e => Fin.castAdd (G.r + 1) (G.vo e)) (fun e => Fin.natAdd (G.r + 1) (G.vo e)))
    (fun j => Fin.castAdd (G.r + 1) (G.vx (Sum.inr j)))

def doubleGraphEdgeTarget : Fin (k + k + n) → Fin (G.r + 1 + (G.r + 1)) :=
  Fin.append (Fin.append (fun e => Fin.castAdd (G.r + 1) (G.vt e)) (fun e => Fin.natAdd (G.r + 1) (G.vt e)))
    (fun j => Fin.natAdd (G.r + 1) (G.vx (Sum.inr j)))

def doubleGraphOriginGenerator : Fin (k + k + n) → D :=
  Fin.append (Fin.append (fun e => i (G.y (Sum.inl (e, false)))) (fun e => i' (G.y (Sum.inl (e, false)))))
    (fun j => (i (G.y (Sum.inr j)))⁻¹)

def doubleGraphTargetGenerator : Fin (k + k + n) → D :=
  Fin.append (Fin.append (fun e => i (G.c e)) (fun e => i' (G.c e))) (fun j => i' (G.y (Sum.inr j)))

def doubleGraphEdgeElement (t : Fin n → D) (dj : Fin n → F) : Fin (k + k + n) → D :=
  Fin.append (Fin.append (fun e => i (G.t e)) (fun e => i' (G.t e))) (fun j => (doubleLegJoiningElement i i' t dj j)⁻¹)

theorem doubleGraphOriginGenerator_mem (E : Fin (k + k + n)) : doubleGraphOriginGenerator G i i' E ∈ doubleVertexGroup G i i' (doubleGraphEdgeOrigin G E) := by
  induction E using Fin.addCases with
  | left E1 =>
    induction E1 using Fin.addCases with
    | left e => simp only [doubleGraphOriginGenerator, doubleVertexGroup, doubleGraphEdgeOrigin, Fin.append_left]; exact ⟨_, G.hy _, rfl⟩
    | right e => simp only [doubleGraphOriginGenerator, doubleVertexGroup, doubleGraphEdgeOrigin, Fin.append_left, Fin.append_right]; exact ⟨_, G.hy _, rfl⟩
  | right j => simp only [doubleGraphOriginGenerator, doubleVertexGroup, doubleGraphEdgeOrigin, Fin.append_left, Fin.append_right]; exact inv_mem ⟨_, G.hy _, rfl⟩

theorem doubleGraphTargetGenerator_mem (E : Fin (k + k + n)) : doubleGraphTargetGenerator G i i' E ∈ doubleVertexGroup G i i' (doubleGraphEdgeTarget G E) := by
  induction E using Fin.addCases with
  | left E1 =>
    induction E1 using Fin.addCases with
    | left e => simp only [doubleGraphTargetGenerator, doubleVertexGroup, doubleGraphEdgeTarget, Fin.append_left]; exact ⟨_, G.hy _, rfl⟩
    | right e => simp only [doubleGraphTargetGenerator, doubleVertexGroup, doubleGraphEdgeTarget, Fin.append_left, Fin.append_right]; exact ⟨_, G.hy _, rfl⟩
  | right j => simp only [doubleGraphTargetGenerator, doubleVertexGroup, doubleGraphEdgeTarget, Fin.append_right]; exact ⟨_, G.hy _, rfl⟩

theorem doubleVertexGroup_castAdd (a : Fin (G.r + 1)) : doubleVertexGroup G i i' (Fin.castAdd (G.r + 1) a) = (G.D a).map i := by
  simp only [doubleVertexGroup, Fin.append_left]

theorem doubleVertexGroup_natAdd (a : Fin (G.r + 1)) : doubleVertexGroup G i i' (Fin.natAdd (G.r + 1) a) = (G.D a).map i' := by
  simp only [doubleVertexGroup, Fin.append_right]

theorem doubleGraph_edge_relation {x : Fin n → F} (hS : ∀ e : Fin k, G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹ * G.c e = 1)
    (t : Fin n → D) (dj : Fin n → F) (hdj : ∀ j, dj j * G.y (Sum.inr j) * (dj j)⁻¹ = x j)
    (hx : ∀ j, i (x j) = t j * i' (x j) * (t j)⁻¹) (E : Fin (k + k + n)) :
    doubleGraphEdgeElement G i i' t dj E * doubleGraphOriginGenerator G i i' E * (doubleGraphEdgeElement G i i' t dj E)⁻¹ * doubleGraphTargetGenerator G i i' E = 1 := by
  induction E using Fin.addCases with
  | left E1 =>
    induction E1 using Fin.addCases with
    | left e =>
      simp only [doubleGraphEdgeElement, doubleGraphOriginGenerator, doubleGraphTargetGenerator, Fin.append_left]
      rw [← map_inv, ← map_mul, ← map_mul, ← map_mul, hS e, map_one]
    | right e =>
      simp only [doubleGraphEdgeElement, doubleGraphOriginGenerator, doubleGraphTargetGenerator, Fin.append_left, Fin.append_right]
      rw [← map_inv, ← map_mul, ← map_mul, ← map_mul, hS e, map_one]
  | right j =>
    simp only [doubleGraphEdgeElement, doubleGraphOriginGenerator, doubleGraphTargetGenerator, Fin.append_right, doubleLegJoiningElement]
    have h := hx j
    rw [← hdj j] at h
    simp only [map_mul, map_inv] at h
    have hy : i (G.y (Sum.inr j)) = (i (dj j))⁻¹ * t j * i' (dj j) * i' (G.y (Sum.inr j)) *
        (i' (dj j))⁻¹ * (t j)⁻¹ * i (dj j) := by
      calc i (G.y (Sum.inr j)) = (i (dj j))⁻¹ * (i (dj j) * i (G.y (Sum.inr j)) * (i (dj j))⁻¹) *
            i (dj j) := by group
        _ = _ := by rw [h]; group
    rw [hy, map_inv]
    group
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
