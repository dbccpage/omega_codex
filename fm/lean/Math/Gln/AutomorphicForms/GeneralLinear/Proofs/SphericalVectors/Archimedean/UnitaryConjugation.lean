import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.ComplexPlaces
import Gln.AutomorphicForms.GeneralLinear.Proofs.ComplexPlaces.Conjugation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory InfinitePlace
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanUnitaryConjugation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ComplexPlaces GeneralLinearForms.SphericalVectors GeneralLinearForms.Proofs₂.ComplexPlaceConjugation

lemma conj_mul_conjTranspose_eq_one {n : ℕ} (o : GL (Fin n) ℂ) (ho : o.val * o.val.conjTranspose = 1) :
    (cjG n o).val * (cjG n o).val.conjTranspose = 1 := by
  have h1 : (cjG n o).val = o.val.map (starRingEnd ℂ) := rfl
  rw [h1, ← Matrix.conjTranspose_map (starRingEnd ℂ) (fun x => rfl), ← Matrix.map_mul, ho]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem main : St_unC := by
  intro K _ _ _ A' hU τ f hf o ho _ g
  have hw : (InfinitePlace.mk τ).IsComplex := IsTotallyComplex.isComplex _
  have c₀ : Continuous (Completion.ringEquivComplexOfIsComplex hw) := (Completion.isometry_extensionEmbedding _).continuous
  have x₀ : ∀ x : K, Completion.ringEquivComplexOfIsComplex hw (algebraMap K _ x) = (InfinitePlace.mk τ).embedding x :=
    fun x => Completion.extensionEmbedding_coe _ _
  have cc : Continuous (starRingAut : ℂ ≃+* ℂ) := continuous_star
  rw [hU f.n _ _ c₀ x₀]
  rcases mk_eq_iff.1 (mk_embedding (InfinitePlace.mk τ)).symm with h | h
  · exact hf _ c₀ (fun x => by rw [x₀, ← h]) o ho g
  · have := hf ((Completion.ringEquivComplexOfIsComplex hw).trans starRingAut) (cc.comp c₀) (fun x => by
      show star (Completion.ringEquivComplexOfIsComplex hw (algebraMap K _ x)) = _
      rw [x₀, ← h]; exact star_star _) (cjG _ o) (conj_mul_conjTranspose_eq_one o ho) g
    rwa [jc, MonoidHom.comp_apply, conjGL_involutive] at this

end GeneralLinearForms.Proofs₂.ArchimedeanUnitaryConjugation
