import Gln.ArtinConjecture.GaloisFields.Families.ShapiroLemma.CoinducedRestriction
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.TruncatedResolution.TrivialModule
import Gln.ArtinConjecture.GaloisFields.Families.CochainModel.ProductComplex
set_option autoImplicit false
noncomputable section
open CategoryTheory
open scoped Classical
namespace ArtinGaloisProofs.CochainModelStabilisers
open ArtinGalois.Fam IntegralDuality IntegralDuality.IntegralCochainIdentification ArtinGaloisProofs.HomComplexBarResolution ArtinGaloisProofs.ShapiroCochainLevel

section frob
variable {B : Base} {D : Datum B} {U : Subgroup (FiniteAdelicGL₁₁ D)}
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R U M)
variable {r : ℕ} (g : Fin r → FiniteAdelicGL₁₁ D)

def intLinearMapOfAddHom {A C : Type} [AddCommGroup A] [AddCommGroup C] {_ : Module ℤ A} {_ : Module ℤ C} (f : A →+ C) : A →ₗ[ℤ] C :=
  { f with map_smul' := fun n x => by simpa using map_intCast_smul f ℤ ℤ n x }


def evI (i : Fin r) :
    Rep.res (arithmeticStabiliser D U (g i)).subtype (intRep₂ (EquivariantFunctionsRep D U ρ)) ⟶ intRep₂ (stabRep D U ρ (g i)) :=
  Rep.ofHom ⟨intLinearMapOfAddHom ⟨⟨fun f => (f : Fu D U ρ).1 (g i), rfl⟩, fun _ _ => rfl⟩, fun γ => LinearMap.ext fun f => by
    show f.1 ((iK D γ)⁻¹ * g i) = ρ (stabMap D U (g i) γ) (f.1 (g i))
    have e : (iK D γ)⁻¹ * g i = g i * (((stabMap D U (g i) γ)⁻¹ : U) : FiniteAdelicGL₁₁ D) := by
      rw [Subgroup.coe_inv, stabMap_val]; group
    rw [e, f.2, inv_inv]⟩

theorem evalAtRep_apply (i : Fin r) (f : Fu D U ρ) : (evI ρ g i).hom f = f.1 (g i) := rfl

def coinducedFunction (i : Fin r) {P : Rep ℤ (GL (Fin D.N) D.K)}
    (ψ : Rep.res (arithmeticStabiliser D U (g i)).subtype P ⟶ intRep₂ (stabRep D U ρ (g i))) (x : P) :
    Representation.coindV (arithmeticStabiliser D U (g i)).subtype (stabRep D U ρ (g i)) :=
  ⟨fun h => ψ.hom (P.ρ h x), fun s h => by
    show ψ.hom (P.ρ ((s : GL (Fin D.N) D.K) * h) x) = stabRep D U ρ (g i) s (ψ.hom (P.ρ h x))
    have e : P.ρ ((s : GL (Fin D.N) D.K) * h) x = P.ρ s (P.ρ h x) := by rw [map_mul]; rfl
    rw [e]
    exact Rep.hom_comm_apply ψ s (P.ρ h x)⟩

section
variable (i : Fin r) {P : Rep ℤ (GL (Fin D.N) D.K)}
    (ψ : Rep.res (arithmeticStabiliser D U (g i)).subtype P ⟶ intRep₂ (stabRep D U ρ (g i)))

theorem coinducedFunction_zero : coinducedFunction ρ g i ψ 0 = 0 := Subtype.ext (funext fun h => by
  show ψ.hom (P.ρ h 0) = 0
  rw [map_zero (P.ρ h), map_zero ψ.hom])

theorem coinducedFunction_add (x y : P) : coinducedFunction ρ g i ψ (x + y) = coinducedFunction ρ g i ψ x + coinducedFunction ρ g i ψ y := Subtype.ext (funext fun h => by
  show ψ.hom (P.ρ h (x + y)) = ψ.hom (P.ρ h x) + ψ.hom (P.ρ h y)
  rw [map_add (P.ρ h), map_add ψ.hom])

theorem coinducedFunction_rho (γ : GL (Fin D.N) D.K) (x : P) :
    coinducedFunction ρ g i ψ (P.ρ γ x) = Representation.coind (arithmeticStabiliser D U (g i)).subtype (stabRep D U ρ (g i)) γ (coinducedFunction ρ g i ψ x) :=
  Subtype.ext (funext fun h => by
    show ψ.hom (P.ρ h (P.ρ γ x)) = ψ.hom (P.ρ (h * γ) x)
    rw [map_mul]; rfl)
end

variable (hcov : ∀ x : FiniteAdelicGL₁₁ D, ∃ i γ, ∃ u ∈ U, x = iK D γ * g i * u)
  (hdis : ∀ i j γ, ∀ u ∈ U, g j = iK D γ * g i * u → i = j)

def frobInv {P : Rep ℤ (GL (Fin D.N) D.K)}
    (ψ : ∀ i, Rep.res (arithmeticStabiliser D U (g i)).subtype P ⟶ intRep₂ (stabRep D U ρ (g i))) : P ⟶ intRep₂ (EquivariantFunctionsRep D U ρ) :=
  letI : Module ℤ P := P.hV2
  ConcreteCategory.ofHom (C := Rep ℤ (GL (Fin D.N) D.K)) (X := P) (Y := intRep₂ (EquivariantFunctionsRep D U ρ)) ⟨intLinearMapOfAddHom ⟨⟨fun x => ∑ i, iotaLin ρ g hcov hdis i (coinducedFunction ρ g i (ψ i) x), by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [coinducedFunction_zero, map_zero]⟩, fun x y => by
      simp only
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coinducedFunction_add, map_add]⟩, fun γ => DFunLike.ext _ _ fun x => by
    show ∑ i, iotaLin ρ g hcov hdis i (coinducedFunction ρ g i (ψ i) (P.ρ γ x)) =
      EquivariantFunctionsRep D U ρ γ (∑ i, iotaLin ρ g hcov hdis i (coinducedFunction ρ g i (ψ i) x))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e := LinearMap.congr_fun ((iotaMap ρ g hcov hdis i).hom.isIntertwining' γ) (coinducedFunction ρ g i (ψ i) x)
    rw [coinducedFunction_rho]
    exact e⟩

theorem frobInv_apply {P : Rep ℤ (GL (Fin D.N) D.K)}
    (ψ : ∀ i, Rep.res (arithmeticStabiliser D U (g i)).subtype P ⟶ intRep₂ (stabRep D U ρ (g i))) (x : P) :
    ((frobInv ρ g hcov hdis ψ).hom x : Fu D U ρ) = ∑ i, iotaLin ρ g hcov hdis i (coinducedFunction ρ g i (ψ i) x) := rfl

end frob

section frob2
variable {B : Base} {D : Datum B} {U : Subgroup (FiniteAdelicGL₁₁ D)}
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R U M)
variable {r : ℕ} (g : Fin r → FiniteAdelicGL₁₁ D)

def frobeniusReciprocityMap {P : Rep ℤ (GL (Fin D.N) D.K)} (f : P ⟶ intRep₂ (EquivariantFunctionsRep D U ρ)) (i : Fin r) :
    Rep.res (arithmeticStabiliser D U (g i)).subtype P ⟶ intRep₂ (stabRep D U ρ (g i)) :=
  (Rep.resFunctor (arithmeticStabiliser D U (g i)).subtype).map f ≫ evI ρ g i

theorem frobeniusReciprocityMap_apply {P : Rep ℤ (GL (Fin D.N) D.K)} (f : P ⟶ intRep₂ (EquivariantFunctionsRep D U ρ)) (i : Fin r) (x : P) :
    (frobeniusReciprocityMap ρ g f i).hom x = (f.hom x : Fu D U ρ).1 (g i) := rfl

variable (hcov : ∀ x : FiniteAdelicGL₁₁ D, ∃ i γ, ∃ u ∈ U, x = iK D γ * g i * u)
  (hdis : ∀ i j γ, ∀ u ∈ U, g j = iK D γ * g i * u → i = j)

theorem frobeniusReciprocityMap_rightInverse {P : Rep ℤ (GL (Fin D.N) D.K)}
    (ψ : ∀ i, Rep.res (arithmeticStabiliser D U (g i)).subtype P ⟶ intRep₂ (stabRep D U ρ (g i))) :
    frobeniusReciprocityMap ρ g (frobInv ρ g hcov hdis ψ) = ψ := by
  funext i
  refine Rep.hom_ext (DFunLike.ext _ _ fun x => ?_)
  show ((frobInv ρ g hcov hdis ψ).hom x : Fu D U ρ).1 (g i) = (ψ i).hom x
  rw [frobInv_apply, Submodule.coe_sum, Finset.sum_apply]
  have e : iK D 1 * g i * ((1 : U) : FiniteAdelicGL₁₁ D) = g i := by simp
  simp only [iotaLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single i (fun c _ hc => ?_) (fun h => absurd (Finset.mem_univ i) h)]
  · have h1 := iota_eval ρ g hcov hdis i (coinducedFunction ρ g i (ψ i) x) i 1 1
    rw [e, if_pos rfl] at h1
    rw [h1]
    show ρ 1⁻¹ ((ψ i).hom (P.ρ 1⁻¹ x)) = _
    rw [inv_one, map_one, inv_one, map_one]; rfl
  · have h1 := iota_eval ρ g hcov hdis c (coinducedFunction ρ g c (ψ c) x) i 1 1
    rw [e, if_neg (Ne.symm hc)] at h1
    exact h1

theorem frobeniusReciprocityMap_leftInverse {P : Rep ℤ (GL (Fin D.N) D.K)} (f : P ⟶ intRep₂ (EquivariantFunctionsRep D U ρ)) :
    frobInv ρ g hcov hdis (frobeniusReciprocityMap ρ g f) = f := by
  refine Rep.hom_ext (DFunLike.ext _ _ fun x => Subtype.ext (funext fun y => ?_))
  obtain ⟨a, γ, u, hu, rfl⟩ := hcov y
  show ((frobInv ρ g hcov hdis (frobeniusReciprocityMap ρ g f)).hom x : Fu D U ρ).1 _ = (f.hom x : Fu D U ρ).1 _
  rw [frobInv_apply, Submodule.coe_sum, Finset.sum_apply]
  simp only [iotaLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [show iK D γ * g a * u = iK D γ * g a * ((⟨u, hu⟩ : U) : FiniteAdelicGL₁₁ D) from rfl]
  rw [Finset.sum_eq_single a (fun c _ hc => ?_) (fun h => absurd (Finset.mem_univ a) h)]
  swap
  · rw [iota_eval ρ g hcov hdis, if_neg hc.symm]
  rw [iota_eval ρ g hcov hdis, if_pos rfl]
  show ρ ((⟨u, hu⟩ : U)⁻¹) ((f.hom (P.ρ γ⁻¹ x) : Fu D U ρ).1 (g a)) = _
  rw [Rep.hom_comm_apply f γ⁻¹ x]
  show ρ ((⟨u, hu⟩ : U)⁻¹) ((f.hom x : Fu D U ρ).1 ((iK D γ⁻¹)⁻¹ * g a)) = _
  rw [MonoidHom.map_inv, inv_inv, (f.hom x).2 ⟨u, hu⟩ (iK D γ * g a)]

end frob2

end ArtinGaloisProofs.CochainModelStabilisers
