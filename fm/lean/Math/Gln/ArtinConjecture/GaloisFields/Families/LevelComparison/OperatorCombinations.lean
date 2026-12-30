import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.ProjectorOnCohomology
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.MatrixRetraction
import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.FiniteLevel
import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.Hypotheses
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FinitelyGenerated
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory ArtinGalois.Fam NumberField IsDedekindDomain
open HomologicalComplex (homologyMap)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResCorHomologicalComparison
open ArtinGaloisProofs.CochainHomotopyLifting

section comb
variable {R : Type} [CommRing R] {X : CochainComplex (ModuleCat.{0} R) ℕ}
def Comb (Bs : (X ⟶ X) → Prop) (a : X ⟶ X) : Prop :=
  ∃ (r s : R) (x y : X ⟶ X), (Bs x ∨ x = 𝟙 X) ∧ (Bs y ∨ y = 𝟙 X) ∧ a = r • x - s • y

theorem Comb.comm_of {Bs : (X ⟶ X) → Prop} {a o : X ⟶ X} (ha : Comb Bs a) (h : ∀ x, Bs x → x ≫ o = o ≫ x) :
    a ≫ o = o ≫ a := by
  obtain ⟨r, s, x, y, hx, hy, rfl⟩ := ha
  have hx' : x ≫ o = o ≫ x := hx.elim (h x) (fun e => by subst e; simp)
  have hy' : y ≫ o = o ≫ y := hy.elim (h y) (fun e => by subst e; simp)
  rw [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.smul_comp, Linear.comp_smul,
    Linear.comp_smul, hx', hy']

theorem Comb.comm {Bs : (X ⟶ X) → Prop} (hB : ∀ x y, Bs x → Bs y → x ≫ y = y ≫ x) {a b : X ⟶ X}
    (ha : Comb Bs a) (hb : Comb Bs b) : a ≫ b = b ≫ a :=
  ha.comm_of fun x hx => (hb.comm_of fun y hy => hB y x hy hx).symm

theorem Comb.single {Bs : (X ⟶ X) → Prop} {x : X ⟶ X} (hx : Bs x) : Comb Bs x :=
  ⟨1, 0, x, 𝟙 X, Or.inl hx, Or.inr rfl, by simp⟩
end comb

theorem cochainsMap_comp₂ {B : Base} {D : Datum B} {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} (a b : Rep.of (EquivariantFunctionsRep D U ρ) ⟶ Rep.of (EquivariantFunctionsRep D U ρ)) :
    cochainMapOfHom D (a ≫ b) = cochainMapOfHom D a ≫ cochainMapOfHom D b := CategoryTheory.Functor.map_comp _ a b

theorem cochainsMap_comm_of_comm {B : Base} {D : Datum B} {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} {a b : Rep.of (EquivariantFunctionsRep D U ρ) ⟶ Rep.of (EquivariantFunctionsRep D U ρ)}
    (h : a ≫ b = b ≫ a) : cochainMapOfHom D a ≫ cochainMapOfHom D b = cochainMapOfHom D b ≫ cochainMapOfHom D a := by
  rw [← cochainsMap_comp₂, ← cochainsMap_comp₂, h]

theorem in_S0 {B : Base} {D : Datum B} (n : ℕ) {w : RamanujanSelberg.Pl D.K} (hP : D.LiesAbovePlaceSet₂ D.P w) : D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w := by
  obtain ⟨v, hv, hw⟩ := hP
  exact ⟨v, Or.inl (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hv), hw⟩

theorem in_R {B : Base} {D : Datum B} (n : ℕ) {w : RamanujanSelberg.Pl D.K} (hR : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) : D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w := by
  obtain ⟨v, hv, hw⟩ := hR
  exact ⟨v, Or.inr hv, hw⟩

end ArtinGaloisProofs.ResCorHomologicalComparison
