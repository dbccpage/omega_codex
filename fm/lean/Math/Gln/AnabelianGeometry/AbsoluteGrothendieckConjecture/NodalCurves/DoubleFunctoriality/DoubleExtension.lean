import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.PadicPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section

section
variable {p : ℕ} [Fact p.Prime]
  {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
  {n G : ℕ} {x : Fin n → F} {A B : Fin G → (⊤ : Subgroup D)} {i i' : F →* D} {r : D →* F}
  {t : Fin n → D} {c0 : Fin n}

theorem fn_dpow (hD : Dbl p x A B i i' r t c0) (c : Fin n) {v : ℤ_[p]} {w : F} (h : IsPadicPower₄ p (x c) v w) :
    i w = t c * i' w * (t c)⁻¹ := by
  have h1 := padicPower_map i hD.2.2.1 h
  have h2 := padicPower_conj (t c) (padicPower_map i' hD.2.2.2.1 h)
  rw [← hD.2.2.2.2.2.2.2.2.1 c] at h2
  exact padicPower_unique h1 h2
end

def fn_tau {F' D' : Type} [Group F'] [Group D'] {n : ℕ} (j j' : F' →* D') (t' : Fin n → D')
    (f : Fin n → F') (c : Fin n) : D' := j (f c) * t' c * (j' (f c))⁻¹

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
