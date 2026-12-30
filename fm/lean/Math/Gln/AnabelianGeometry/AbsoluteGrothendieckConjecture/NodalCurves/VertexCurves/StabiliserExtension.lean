import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.VertexCurve
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.CuspsAndCapping

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* Γ} {k n : ℕ} (G : CuspidalGraphOfGroups π.ker k n) (v : Fin (G.r + 1))

def vertexStabilizerImage : Subgroup (padicAbsGaloisGroup p) := (prj π (VertexStabiliser₂ G v)).range
def vertexStabilizerProj : VertexStabiliser₂ G v →* vertexStabilizerImage G v := (prj π (VertexStabiliser₂ G v)).rangeRestrict

theorem vertexStabilizerProj_val (a : VertexStabiliser₂ G v) : ((vertexStabilizerProj G v a : vertexStabilizerImage G v) : padicAbsGaloisGroup p) = ((π a : Γ) : padicAbsGaloisGroup p) := rfl

theorem vertexStabilizerProj_ker (a : VertexStabiliser₂ G v) : a ∈ (vertexStabilizerProj G v).ker ↔ π a = 1 := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    apply Subtype.ext
    have := congrArg Subtype.val h
    exact this
  · intro h
    apply Subtype.ext
    show ((π a : Γ) : padicAbsGaloisGroup p) = 1
    rw [h]
    rfl

theorem vertexStabilizerProj_surj : Function.Surjective (vertexStabilizerProj G v) := MonoidHom.rangeRestrict_surjective _

theorem vertexStabilizerProj_cont (h : Continuous π) : Continuous (vertexStabilizerProj G v) :=
  continuous_induced_rng.2 (show Continuous fun a : VertexStabiliser₂ G v => ((π a : Γ) : padicAbsGaloisGroup p) from
    continuous_subtype_val.comp (h.comp continuous_subtype_val))

variable {G v}

def vertexGroupEquivKer (hv : VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) : G.D v ≃* (vertexStabilizerProj G v).ker where
  toFun d := ⟨inc G v d, (vertexStabilizerProj_ker G v _).2 d.1.2⟩
  invFun a := ⟨⟨(a : E), (vertexStabilizerProj_ker G v a).1 a.2⟩, by
    have h3 : ((a : VertexStabiliser₂ G v) : E) ∈ VertexStabiliser₂ G v ⊓ π.ker := ⟨a.1.2, (vertexStabilizerProj_ker G v a).1 a.2⟩
    rw [hv] at h3
    obtain ⟨d, hd, e1⟩ := h3
    have : d = ⟨(a : E), (vertexStabilizerProj_ker G v a).1 a.2⟩ := Subtype.ext e1
    exact this ▸ hd⟩
  left_inv d := rfl
  right_inv a := rfl
  map_mul' a b := rfl

theorem vertexGroupEquivKer_val (hv : VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) (d : G.D v) :
    (((vertexGroupEquivKer hv d : (vertexStabilizerProj G v).ker) : VertexStabiliser₂ G v) : E) = ((d : π.ker) : E) := rfl

theorem vertexGroupEquivKer_symm_val (hv : VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) (a : (vertexStabilizerProj G v).ker) :
    (((vertexGroupEquivKer hv).symm a : π.ker) : E) = ((a : VertexStabiliser₂ G v) : E) := rfl

theorem vertexGroupEquivKer_cont (hv : VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) : Continuous (vertexGroupEquivKer hv) :=
  ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ :
    Continuous fun d : G.D v => inc G v d).subtype_mk _

theorem vertexGroupEquivKer_symm_cont (hv : VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) :
    Continuous (vertexGroupEquivKer hv).symm :=
  ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
