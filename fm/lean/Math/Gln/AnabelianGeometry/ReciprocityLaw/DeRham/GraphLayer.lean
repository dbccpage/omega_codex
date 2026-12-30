import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.GraphFiltration
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Restriction
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.LocalBasic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Graph
open Matrix Weights
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)

variable {K : Type} [Field K] [NumberField K] {X : Extension K} {p : ℕ} [Fact p.Prime]

theorem exists_local_basis (hX : X.cuspGroups = ∅) (V : X.topLevel.Layer p)
    (ι : AlgebraicClosure K →+* PadicAlgCl p) :
    ∃ b : Module.Basis (Fin V.N) ℚ_[p] (filledH1 p (nl (localProj X ι).ker)), ∀ e u,
      localRep (L := K) V.ρ ι (localProj X ι e).1 *ᵥ cls b u = cls b (MulAut.conjNormal e u) := by
  let j : (localProj X ι).ker ≃ₜ* X.topLevel.proj.ker := (localKerEquiv X ι).trans
    { toFun x := ⟨⟨x.1, trivial⟩, x.2⟩
      invFun x := ⟨x.1.1, x.2⟩
      map_mul' _ _ := rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_val.subtype_mk _ }
  let r : X.topLevel.H1 p ≃ₗ[ℚ_[p]] filledH1 p (nl (localProj X ι).ker) :=
    { toFun f := ⟨f.1 ∘ j, f.2.1.comp j.continuous, by simp [f.2.2.1], (·.elim0)⟩
      invFun f := ⟨f.1 ∘ j.symm, f.2.1.comp j.symm.continuous, by simp [f.2.2.1],
        by simp [Extension.cuspidal, hX]⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv f := Subtype.ext (funext fun u => congrArg f.1 (j.apply_symm_apply u))
      right_inv f := Subtype.ext (funext fun u => congrArg f.1 (j.symm_apply_apply u)) }
  refine ⟨V.basis.map r, fun e u => ?_⟩
  rw [localRep_eq (L := K) V.ρ (g := (localProj X ι e).1) (σ := X.proj e.1.1) e.2]
  exact (V.conj ⟨e.1.1, trivial⟩ (j u)).symm

theorem filtration_of_filled (hC : FilledIsCurveRep) (hW : LocalOfWeights) :
    FiltrationOfWeights := by
  intro K _ _ X p _ V ι v hp hX hv hw
  obtain ⟨b, hb⟩ := exists_local_basis hX.cuspGroups V ι
  obtain ⟨hweights, hone⟩ := hW K X p ι v hX hv hw
  obtain ⟨g, hg, htype⟩ := hX
  obtain ⟨α, β, hπ⟩ := localBasics.surface K X p ι g hg htype
  obtain ⟨h, -⟩ | ⟨⟨k, G, h⟩, -⟩ := AbsoluteGrothendieck.WeakMarkings.smoothXorGraphFromWeights_holds p hp _ _ _ g α β hπ hweights hone
  · exact hasFiltration_of_smooth hC b hb hπ h
  · exact (isGraphOfCurves hp hπ h).hasFiltration hC b hb

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Graph
