import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Constants
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Covers

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open NumberField IsDedekindDomain.HeightOneSpectrum

theorem Layers.Completions.exists_algebra {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (v : Place K) (w : Place L) [w.asIdeal.LiesOver v.asIdeal] :
    ∃ _ : Algebra (v.adicCompletion K) (w.adicCompletion L),
      IsScalarTower K (v.adicCompletion K) (w.adicCompletion L) ∧
      ContinuousSMul (v.adicCompletion K) (w.adicCompletion L) ∧
      Module.Finite (v.adicCompletion K) (w.adicCompletion L) := by
  have h := (uniformContinuous_algebraMap_liesOver K L v w).continuous
  let f : v.adicCompletion K →+* w.adicCompletion L :=
    ((adicCompletion.equiv L w).symm.toRingHom.comp (UniformSpace.Completion.mapRingHom _ h)).comp
      (adicCompletion.equiv K v).toRingHom
  have hf : Continuous f := (adicCompletion.continuous_ofCompletion L w).comp <|
    UniformSpace.Completion.continuous_map.comp (adicCompletion.continuous_toCompletion K v)
  let _ := f.toAlgebra
  have ht : IsScalarTower K (v.adicCompletion K) (w.adicCompletion L) := .of_algebraMap_eq fun x =>
    adicCompletion.ext L w (UniformSpace.Completion.mapRingHom_coe h (algebraMap K _ x)).symm
  have hc := continuousSMul_of_algebraMap (v.adicCompletion K) (w.adicCompletion L) hf
  exact ⟨_, ht, hc, inferInstance⟩

namespace Extension
variable {K : Type} [Field K] [NumberField K] {X : Extension K}

theorem Level.mem_curvePlaces (Y : X.Level) (hX : X.IsHyperbolic) {v : Place K} {w : Place Y.L}
    (hv : v ∈ X.curvePlaces) (h : w.asIdeal.LiesOver v.asIdeal) :
    w ∈ Y.toExtension.curvePlaces := by
  obtain ⟨M⟩ := hv
  obtain ⟨_, _, _, _⟩ := Layers.Completions.exists_algebra v w
  obtain ⟨M'⟩ := M.nonempty_of_isAlgebraic (w.adicCompletion Y.L)
  exact Y.nonempty_model hX M'

end Extension
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
