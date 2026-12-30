import Gln.AutomorphicForms.GeneralLinear.PlacesAndEmbeddings.Statement

open NumberField IsDedekindDomain RamanujanSelberg
open scoped Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.PlacesSurjectivity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.PlacesAndEmbeddings

theorem mv (k E L : Type) [Field k] [NumberField k] [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra k E] [Algebra k L] [IsGalois k L] (P : Pl L) (g : E →ₐ[k] L) (τ : Gal(L/k)) :
    gU ((τ : L →ₐ[k] L).comp g) (Hk.gal τ P) = gU g P := by
  apply HeightOneSpectrum.ext
  ext x
  let a : 𝓞 L := (letI := ((τ : L →ₐ[k] L).comp g).toRingHom.toAlgebra; algebraMap (𝓞 E) (𝓞 L) x)
  let b : 𝓞 L := (letI := g.toRingHom.toAlgebra; algebraMap (𝓞 E) (𝓞 L) x)
  change a ∈ τ • P.asIdeal ↔ b ∈ P.asIdeal
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : τ⁻¹ • a = b := by
    apply RingOfIntegers.ext
    change τ⁻¹ (τ (g x)) = g x
    exact τ.symm_apply_apply _
  rw [this]

theorem main : Hk.St_gal → PlacesAlongEmbeddingTower → PlacesFromEmbeddingsSurjective := by
  intro hg ht k E L _ _ _ _ _ _ _ _ _ P
  refine ⟨mv k E L P, fun o w hw => ?_⟩
  obtain ⟨h1, h2, -⟩ := ht k E L o
  obtain ⟨P', hP'⟩ := h2 w
  obtain ⟨τ, hτ⟩ := (hg k L).trans P' P (by rw [← (h1 P').1, hP', hw])
  exact ⟨(τ : L →ₐ[k] L).comp o, by rw [← hτ, mv, hP']⟩

end GeneralLinearForms.Proofs₂.PlacesSurjectivity
