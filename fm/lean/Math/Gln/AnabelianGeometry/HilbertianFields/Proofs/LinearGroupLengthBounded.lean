import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
set_option autoImplicit false

theorem HilbertianFields.HilbertianProofs.linearGroupLengthBounded_of_algClosed (linearGroupLengthAlgClosed_of_frattiniArgument : HilbertianFields.LinearGroupLengthAlgClosed) : HilbertianFields.LinearGroupLengthBounded := by
  classical
  intro n
  obtain ⟨c, hc⟩ := linearGroupLengthAlgClosed_of_frattiniArgument n
  refine ⟨c, fun k _ G V _ _ _ _ _ ρ inj hn => ?_⟩
  let K := AlgebraicClosure k
  let b := Module.finBasis k V
  let f : Module.End k V →+* Module.End K (Fin (Module.finrank k V) → K) :=
    ((Matrix.toLinAlgEquiv' (R := K) (n := Fin (Module.finrank k V))).toRingEquiv.toRingHom.comp
      (algebraMap k K).mapMatrix).comp (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toRingHom
  have hf : Function.Injective f :=
    ((Matrix.toLinAlgEquiv' (R := K) (n := Fin (Module.finrank k V))).injective.comp
      (Matrix.map_injective (algebraMap k K).injective)).comp (LinearMap.toMatrixAlgEquiv b).injective
  exact hc K G (Fin (Module.finrank k V) → K) (f.toMonoidHom.comp ρ) (hf.comp inj) (by rwa [Module.finrank_fin_fun])
