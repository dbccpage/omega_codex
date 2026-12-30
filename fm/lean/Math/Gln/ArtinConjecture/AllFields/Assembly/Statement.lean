import Gln.ArtinConjecture.AllFields.Assembly.Induction.FlagsLatticesDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra
import Gln.ArtinConjecture.AllFields.GaloisPoints.LocalGenerators
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.LocalGlobalCompatibility
noncomputable section
open NumberField
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
namespace ArtinAllFields.Top
open ArtinSoluble Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {O : Type} [CommRing O]

structure Ready (r : MatRep F.G (Fin (n + 1)) O) (u : Place p → (Mat n O)ˣ) (c : ℕ) : Prop where
  isRep : r.IsRep O (pPlaces p)
  triv : ∀ g i l, (p : O) ^ (n + 1) ∣ (r g - 1) i l
  spans : ∀ y : Mat n O, (p : O) ^ c • y ∈ Submodule.span O (r '' {g | F.ε g = 1})
  wild : ∀ v, Wild v → ∀ g ∈ Dec v, ∀ i l, (p : O) ^ (2 * (F.q + 3 * c) + n + 1) ∣ (r g - 1) i l
  flag : ∀ w ∈ pPlaces p, ∀ g : F.G, (u ((g : 𝔾 p) • w))⁻¹.1 * r g * (u w).1 ∈ tri n O (up (F.prime w))

def idx (E : ImagQuad p) (w : Place p) (i : Fin (n + 1)) : Fin (n + 1) := if w ∈ E.P then i.rev else i

def IsArtin (art : LocalCorrespondence.ArtinMapFamily) {K : IntermediateField ℚ Qb} [NumberField K] (v : Pl K) (P : QPlace) (g : GQ) (a : (Fv K v)ˣ) : Prop :=
  ∃ (i : Qb →+* (LocalCorrespondence.lf v).Kb) (w : (LocalCorrespondence.lf v).W), RegularReciprocity.St.Over v i ∧
    (∀ z : AlgebraicIntegers₃, z ∈ P.ideal ↔ spectralNorm (LocalCorrespondence.lf v).K (LocalCorrespondence.lf v).Kb (i z) < 1) ∧ LocalCorrespondence.LF.deg w = 0 ∧ RegularReciprocity.St.IsWeilGroupImage i w g ∧ art (LocalCorrespondence.lf v) w = a

structure Belongs [Algebra ℤ_[p] O] (r : MatRep F.G (Fin (n + 1)) O) (u : Place p → (Mat n O)ˣ) {K : IntermediateField ℚ Qb}
    [NumberField K] (c : Chr K (n + 1) O) (θ : Pl K × Fin (n + 1) → O) : Prop where
  mem : ∀ v, v ∈ c.S ↔ (p : 𝓞 K) ∈ v.asIdeal
  small : CompactOpen c.S c.A
  chr : ∀ art, LocalCorrespondence.IsArt art → ∀ v ∈ c.S, ∀ a ∈ c.A v, ∀ P g (h : ofAbsGaloisRat p g ∈ F.G), IsArtin art v P g a → ∀ i,
    c.χ v i a = ((u (.ofQ p P))⁻¹.1 * r ⟨_, h⟩ * (u (.ofQ p P)).1).diag (idx E (.ofQ p P) i) *
      algebraMap ℤ_[p] O (F.ε ⟨_, h⟩) ^ (i.rev : ℕ)
  hecke : ∀ v ∉ c.S, ∀ (P : QPlace) (g : GQ) (h : ofAbsGaloisRat p g ∈ F.G), v.asIdeal = P.ideal.under (𝓞 K) → DworkFamily.St.IsFrob K P.ideal g⁻¹ →
    ∀ i : Fin (n + 1), (r ⟨_, h⟩).charpoly.coeff (n - i) =
      (-1) ^ (i.1 + 1) * (Ideal.absNorm v.asIdeal : O) ^ (i.1 + 1).choose 2 * θ (v, i)

def Supported : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : ImagQuad p) (F : Fld E) (n : ℕ) (O : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] (r : MatRep F.G (Fin (n + 1)) O) u c,
  0 < n → Ready r u c → ∀ (K : IntermediateField ℚ Qb) [NumberField K] (F' : Fld E) (A : Set (Place p)),
  F'.K = LimitField.ofField p K → F' ≤ F → F.G ⊓ epsKer p ≤ F'.G → IsStable F.G A → F'.IsBase (n + 1) A →
  ∀ (χ : Chr K (n + 1) O) θ, Belongs r u χ θ → ∃ k, F'.d * (n + 2).choose 2 ≤ k + 1 ∧ ¬ χ.Absent θ k
end ArtinAllFields.Top
