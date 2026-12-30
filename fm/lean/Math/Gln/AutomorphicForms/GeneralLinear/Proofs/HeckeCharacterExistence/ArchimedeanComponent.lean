import Gln.AutomorphicForms.GeneralLinear.Proofs.IsobaricUniqueness.ArchimedeanComponent
import Gln.AutomorphicForms.GeneralLinear.SeparatingHeckeCharacters.ConjugatePlaces

open NumberField IsDedekindDomain RamanujanSelberg Complex
open NumberField.InfinitePlace.Completion
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeArchimedeanComponent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Proofs₂.IsobaricArchimedeanComponent

theorem main : GeneralLinearForms.TwistsAndConjugates.UniformiserAndDetCompatibility → GeneralLinearForms.Hk.St_cmp := by
  intro _ k _ _ ι
  rcases InfinitePlace.embedding_mk_eq ι with he | he
  · exact ⟨cw (InfinitePlace.mk ι), continuous_archimedeanComponent _, archimedeanComponent_mul₂ _, archimedeanComponent_ne_zero _,
      fun γ x hx => by rw [cw_principal_eq_embedding _ γ x hx, he], archimedeanComponent_det_finiteEmbedding _⟩
  · refine ⟨fun x => conj (cw (InfinitePlace.mk ι) x), Complex.continuous_conj.comp (continuous_archimedeanComponent _),
      fun x y => by simp only [archimedeanComponent_mul₂, map_mul], fun x => by simpa using archimedeanComponent_ne_zero _ x, fun γ x hx => ?_,
      fun v h => by simp only [archimedeanComponent_det_finiteEmbedding, map_one]⟩
    show conj (cw _ x) = _
    rw [cw_principal_eq_embedding _ γ x hx, he, ComplexEmbedding.conjugate_coe_eq]
    simp

end GeneralLinearForms.Proofs₂.HeckeArchimedeanComponent
