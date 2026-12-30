import Gln.ArtinConjecture.GaloisFields.Families.ShapiroLemma.CoinducedRestriction
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ShapiroCochainLevel
open ArtinGalois.Fam CategoryTheory

section
variable {B : Base} {D : Datum B} {U : Subgroup (FiniteAdelicGL₁₁ D)}
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R U M)
variable {r : ℕ} (g : Fin r → FiniteAdelicGL₁₁ D) (hcov : ∀ x : FiniteAdelicGL₁₁ D, ∃ i γ, ∃ u ∈ U, x = iK D γ * g i * u)
  (hdis : ∀ i j γ, ∀ u ∈ U, g j = iK D γ * g i * u → i = j)

lemma iota_pi_self (i : Fin r) : iotaMap ρ g hcov hdis i ≫ piMap ρ g i = 𝟙 _ :=
  Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun ψ => Subtype.ext <| funext fun h => by
    show iotaFun ρ g hcov i ψ ((iK D h)⁻¹ * g i) = ψ.1 h
    rw [show (iK D h)⁻¹ * g i = iK D h⁻¹ * g i * ((1 : U) : FiniteAdelicGL₁₁ D) by simp, iota_eval ρ g hcov hdis,
      if_pos rfl, inv_one, map_one, inv_inv]
    rfl

lemma iota_pi_ne {i j : Fin r} (hij : i ≠ j) : iotaMap ρ g hcov hdis i ≫ piMap ρ g j = 0 :=
  Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun ψ => Subtype.ext <| funext fun h => by
    show iotaFun ρ g hcov i ψ ((iK D h)⁻¹ * g j) = 0
    rw [show (iK D h)⁻¹ * g j = iK D h⁻¹ * g j * ((1 : U) : FiniteAdelicGL₁₁ D) by simp, iota_eval ρ g hcov hdis,
      if_neg (Ne.symm hij)]

lemma total_pi_iota : ∑ i, piMap ρ g i ≫ iotaMap ρ g hcov hdis i = 𝟙 _ :=
  Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun f => Subtype.ext <| funext fun x => by
    have e1 : (((∑ i, piMap ρ g i ≫ iotaMap ρ g hcov hdis i).hom f : Fu D U ρ) : FiniteAdelicGL₁₁ D → M) x =
        ∑ i, iotaFun ρ g hcov i ((piMap ρ g i).hom f) x := by
      rw [Rep.sum_hom, Representation.IntertwiningMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]; rfl
    refine e1.trans ?_
    show _ = f.1 x
    obtain ⟨a, γ, u, hu, rfl⟩ := hcov x
    rw [show iK D γ * g a * u = iK D γ * g a * ((⟨u, hu⟩ : U) : FiniteAdelicGL₁₁ D) from rfl,
      Finset.sum_congr rfl (fun i _ => iota_eval ρ g hcov hdis i ((piMap ρ g i).hom f) a γ ⟨u, hu⟩),
      Finset.sum_ite_eq, if_pos (Finset.mem_univ _), piMap_apply, map_inv (iK D) γ, inv_inv, f.2]

end
end ArtinGaloisProofs.ShapiroCochainLevel
