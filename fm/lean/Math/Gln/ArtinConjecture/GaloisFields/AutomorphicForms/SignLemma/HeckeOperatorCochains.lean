import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.GaloisHeckeAction
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.HeckeOperatorsOnCochains
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison

variable {B : Base} (D : Datum B)

def heckeOperatorCochains {V : Type} [AddCommGroup V] [Module ℂ V] (U : Subgroup (FiniteAdelicGL₁₁ D)) (t : FiniteAdelicGL₁₁ D)
    (hfin : (MulAction.orbit U (t : FiniteAdelicGL₁₁ D ⧸ U)).Finite) (i : ℕ) : Alt D V i →ₗ[ℂ] Alt D V i where
  toFun ω := (∑ h ∈ hfin.toFinset,
    LinearMap.funLeft ℂ V (fun x : RamanujanSelberg.G D.K D.N => x * adelicOfFinitePart D (Quotient.out h))).compAlternatingMap ω
  map_add' a b := by ext; simp
  map_smul' c a := by ext; simp

theorem hkRel_hkOp {V : Type} [AddCommGroup V] [Module ℂ V] (U : Subgroup (FiniteAdelicGL₁₁ D)) (t : FiniteAdelicGL₁₁ D)
    (hfin : (MulAction.orbit U (t : FiniteAdelicGL₁₁ D ⧸ U)).Finite) (i : ℕ) (ω : Alt D V i) :
    IsHeckeImageCochain D U t ω (heckeOperatorCochains (V := V) D U t hfin i ω) := by
  intro X x
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  simp only [heckeOperatorCochains, LinearMap.coe_mk, AddHom.coe_mk]
  rw [LinearMap.compAlternatingMap_apply, LinearMap.sum_apply, Finset.sum_apply]
  rfl

theorem hkRel_unique {V : Type} [AddCommGroup V] [Module ℂ V] (U : Subgroup (FiniteAdelicGL₁₁ D)) (t : FiniteAdelicGL₁₁ D) {i : ℕ}
    {ω a b : Alt D V i} (ha : IsHeckeImageCochain D U t ω a) (hb : IsHeckeImageCochain D U t ω b) : a = b := by
  ext X x
  rw [ha X x, hb X x]

end ArtinGaloisProofs.HeckeOperatorsOnCochains
