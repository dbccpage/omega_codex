import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.DoubleGraphOfGroups

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section

section
variable {F D P : Type} [Group F] [TopologicalSpace F] [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  [Group P] {k n : ℕ} (G : CuspidalGraphOfGroups F k n) (i : F →* D) (w : Fin (G.r + 1) → Fin (G.r + 1 + (G.r + 1)))
  {H : Fin (G.r + 1 + (G.r + 1)) → Subgroup D}

theorem fn_tr (φ : ∀ v, H v →* P) {v v' : Fin (G.r + 1 + (G.r + 1))} (h : v = v') {a a' : D} (ha : a ∈ H v)
    (ha' : a' ∈ H v') (e : a = a') : φ v ⟨a, ha⟩ = φ v' ⟨a', ha'⟩ := by
  subst h
  subst e
  rfl

def fn_res (hw : ∀ a, ∀ d ∈ G.D a, i d ∈ H (w a)) (φ : ∀ v, H v →* P) (a : Fin (G.r + 1)) : G.D a →* P :=
  (φ (w a)).comp ((i.comp (G.D a).subtype).codRestrict (H (w a)) fun d => hw a d d.2)

theorem fn_res_apply (hw : ∀ a, ∀ d ∈ G.D a, i d ∈ H (w a)) (φ : ∀ v, H v →* P) (a : Fin (G.r + 1))
    (d : G.D a) : fn_res G i w hw φ a d = φ (w a) ⟨i d, hw a d d.2⟩ := rfl

theorem fn_res_lc [TopologicalSpace P] (hi : Continuous i) (hw : ∀ a, ∀ d ∈ G.D a, i d ∈ H (w a))
    (φ : ∀ v, H v →* P) (hφ : ∀ v, IsLocallyConstant (φ v)) (a : Fin (G.r + 1)) :
    IsLocallyConstant (fn_res G i w hw φ a) := by
  refine (hφ (w a)).comp_continuous ?_
  show Continuous fun d : G.D a => (⟨i d, hw a d d.2⟩ : H (w a))
  exact (hi.comp continuous_subtype_val).subtype_mk _
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
