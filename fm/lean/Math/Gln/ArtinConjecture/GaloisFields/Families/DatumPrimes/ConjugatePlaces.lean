import Gln.ArtinConjecture.GaloisFields.Families.DatumPrimes.FieldInclusions
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob cyc qN)
open ArtinGalois.Data (LieOverSamePlace)
noncomputable section
namespace ArtinGaloisProofs.F0K_dat

lemma smul_max (P : Ideal Zb) [P.IsMaximal] (g : AbsGaloisRat) : (g • P).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]; exact Ideal.comap_isMaximal_of_equiv _

lemma under_eq_of_res {F' : Fld} {σ τ : AbsGaloisRat} (P : Ideal Zb) (h : ∀ x ∈ F', σ⁻¹ x = τ⁻¹ x) :
    (σ • P).under (𝓞 F') = (τ • P).under (𝓞 F') := by
  ext x
  simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : σ⁻¹ • algebraMap (𝓞 F') Zb x = τ⁻¹ • algebraMap (𝓞 F') Zb x := by
    apply NumberField.RingOfIntegers.ext
    rw [CharactersWithLocalConditions.coe_smul, CharactersWithLocalConditions.coe_smul, CharactersWithLocalConditions.coe_alg]; exact h _ (x : F').2
  rw [this]

def PlacesAboveConjugates (k F' : Fld) (P : Ideal Zb) : Set (RamanujanSelberg.Pl F') := {v | ∃ σ ∈ Gal k, v.asIdeal = (σ • P).under (𝓞 F')}

lemma finite_Pl_and_card_le_card_algHom (k F' : Fld) [FiniteDimensional ℚ F'] (P : Ideal Zb) :
    Finite (PlacesAboveConjugates k F' P) ∧ Nat.card (PlacesAboveConjugates k F' P) ≤ Nat.card (F' →ₐ[ℚ] Qb) := by
  classical
  let f : PlacesAboveConjugates k F' P → (F' →ₐ[ℚ] Qb) := fun v => ((Classical.choose v.2 : AbsGaloisRat)⁻¹).toAlgHom.comp F'.val
  have hf : Function.Injective f := by
    intro v w hvw
    have hv := (Classical.choose_spec v.2).2
    have hw := (Classical.choose_spec w.2).2
    apply Subtype.ext
    apply place_ext
    rw [hv, hw]
    apply under_eq_of_res
    intro x hx
    exact congrArg (fun φ : F' →ₐ[ℚ] Qb => φ ⟨x, hx⟩) hvw
  exact ⟨Finite.of_injective f hf, Nat.card_le_card_of_injective f hf⟩

end ArtinGaloisProofs.F0K_dat
