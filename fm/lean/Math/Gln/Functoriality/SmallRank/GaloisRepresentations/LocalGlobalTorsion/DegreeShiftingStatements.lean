import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.Defs

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} [NumberField F] [IsCMField F]
def heckeDataOfPGL2System (S : Type) [CommRing S] [Algebra (OE E) S] (e : S →ₐ[OE E] OE E) (Y Yu B : Finset (Pl F))
    (c : ∀ w : Pl F, Fv w → S) (ϖ : ∀ w : Pl F, (Fv w)ˣ) (u : Pl F → OE E) : PGL2HeckeData F E where
  S := S
  T₀ := MvPolynomial {w : Pl F | w ∉ B ∧ cP (E := F) w ≠ w} S
  s := IsScalarTower.toAlgHom (OE E) S _
  e := e
  Y := Y
  Yu := Yu
  B := B
  ϖ := ϖ
  t w := if h : w ∉ B ∧ cP (E := F) w ≠ w then X ⟨w, h⟩ else 0
  d w := if w ∈ Y then ![c w, fun y => c w y⁻¹] else 1
  u := u
def opI (Yu B : Finset (Pl F)) : Set (Pl F) := {w : Pl F | w ∉ B ∧ cP (E := F) w ≠ w} ∪ Yu
def primaryCohomologyAnnihilator {S : Type} [CommRing S] {Y Yu B : Finset (Pl F)} {c : ∀ w : Pl F, Fv w → S} {ϖ : ∀ w : Pl F, (Fv w)ˣ}
    (Z : DerivedPatching.PGL2IwahoriSystem S Y c (opI Yu B) ϖ) (𝔪 : Ideal (MvPolynomial (opI Yu B) S)) (N : Type) [AddCommGroup N] [Module S N] :
    Ideal (MvPolynomial {w : Pl F | w ∉ B ∧ cP (E := F) w ≠ w} S) :=
  ⨅ j, (Module.annihilator (MvPolynomial (opI Yu B) S) (DerivedPatching.PrimaryPart 𝔪 (Z.H N j))).comap (rename (Set.inclusion Set.subset_union_left)).toRingHom
def DegreeShiftingUniform : Prop := ∃ C₀ : ℕ, ∀ (F : Fld) [NumberField F] [IsCMField F], ∃ δ : ℕ, ∀ (l : ℕ) [Fact l.Prime]
  (ι : Ql l ≃+* ℂ) (E : Cf l) (q N m : ℕ) (Y Yu B : Finset (Pl F)) (c : ∀ w : Pl F, Fv w → PolarisedDeformation.DiamondGroupRing E q N) ϖ
  (a : opI Yu B → OE E) (u : Pl F → OE E) (Z : DerivedPatching.PGL2IwahoriSystem (PolarisedDeformation.DiamondGroupRing E q N) Y c (opI Yu B) ϖ) (ρb : Rep 2 (kl l)),
  ModularityOverCMFields.IsAdmissibleCMField F → UnitaryTraceFormula.IsLargeCMField F 5 → PolarisedDeformation.Lrg C₀ l F → (heckeDataOfPGL2System _ (PolarisedDeformation.aug E q N) Y Yu B c ϖ u).Ok →
  (∀ w : opI Yu B, if w.1 ∈ Yu then a w = u w else DerivedPatching.Trc ρb w.1 (a w)) →
  DegreeShiftingStatement ι (heckeDataOfPGL2System _ (PolarisedDeformation.aug E q N) Y Yu B c ϖ u) ρb
    (primaryCohomologyAnnihilator Z (DerivedPatching.residualSystemMaximalIdeal (PolarisedDeformation.aug E q N : _ →+* OE E) a) (PolarisedDeformation.DiamondGroupRing E q N ⧸ DerivedPatching.maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E q N) ^ m)) δ
end LocalGlobalTorsion
