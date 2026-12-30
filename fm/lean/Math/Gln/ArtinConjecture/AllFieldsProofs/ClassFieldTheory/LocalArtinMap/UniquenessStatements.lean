import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.LocalArtinMap.CyclotomicStatements

set_option autoImplicit false

noncomputable section

open scoped NumberField
open IsDedekindDomain NumberField DworkFamily.St AutomorphyLiftingStatement WeilDeligneTheory

namespace ArtinAllFieldsProofs.SatoTateObjects

def IsArtinMapAt (x : LocalCorrespondence.LF) (a : x.W →* x.Kˣ) : Prop :=
  Function.Surjective a ∧ (∀ w, ‖(a w : x.K)‖ = (x.q : ℝ) ^ LocalCorrespondence.LF.deg w) ∧
  ∀ (L : IntermediateField x.K x.Kb) [FiniteDimensional x.K L] [IsAbelianGalois x.K L] (w : x.W),
    (∀ z ∈ L, w.1.1 z = z) ↔ ∃ b : L, (a w : x.K) = Algebra.norm x.K b

def LocExAt (x : LocalCorrespondence.LF) : Prop :=
  ∀ U : Subgroup x.Kˣ, IsOpen (U : Set x.Kˣ) → U.FiniteIndex →
    ∃ (L : IntermediateField x.K x.Kb) (_ : FiniteDimensional x.K L) (_ : IsAbelianGalois x.K L),
      ∀ a : x.Kˣ, a ∈ U ↔ ∃ b : L, (a : x.K) = Algebra.norm x.K b

def ArtinMapUnique : Prop :=
  ∀ (x : LocalCorrespondence.LF) (a a' : x.W →* x.Kˣ), LocExAt x → IsArtinMapAt x a → IsArtinMapAt x a' → a = a'

def LocalExistenceTheorem : Prop :=
  ∀ (K : DworkFamily.St.Fld) [NumberField K] (v : RamanujanSelberg.Pl K), LocExAt (LocalCorrespondence.lf v)

def ReciprocityIsArtinMap : Prop :=
  ∀ (K : DworkFamily.St.Fld) [NumberField K] (P : Ideal Zb) (hP : P.IsMaximal) (v : RamanujanSelberg.Pl K)
    (i : Qb →+* (LocalCorrespondence.lf v).Kb) (hov : P.under (𝓞 K) = v.asIdeal), RegularReciprocity.St.Over v i → ArtinAllFieldsProofs.Top.Induces i P →
    ∃ b : (LocalCorrespondence.lf v).W →* (LocalCorrespondence.lf v).Kˣ, IsArtinMapAt (LocalCorrespondence.lf v) b ∧
      ∀ (w : (LocalCorrespondence.lf v).W) (g : AbsGaloisRat), g ∈ Gal K → RegularReciprocity.St.IsWeilGroupImage i w g →
        ∃ hg : g ∈ WeilDeligneTheory.Pt.W ⟨K, inferInstance, v, P, hP, hov⟩,
          b w = WeilDeligneTheory.weilReciprocityMap ⟨K, inferInstance, v, P, hP, hov⟩ ⟨g, hg⟩

def ArtinReciprocityReduction : Prop := ArtinMapUnique → LocalExistenceTheorem → ReciprocityIsArtinMap → ArtinMapEqReciprocity

def LubinTateCyclotomicInertia : Prop :=
  ∀ (x : WeilDeligneTheory.Pt) (p : ℕ) [Fact p.Prime], x.k = ⊥ → (p : Zb) ∈ x.P → ∀ (g : AbsGaloisRat) (hg : g ∈ x.W),
    g ∈ LocalInertiaGroup x.k x.P → DworkFamily.St.eps p g = ArtinAllFieldsProofs.Top.wtChar (p := p) x.v (fun _ => 1) (WeilDeligneTheory.weilReciprocityMap x ⟨g, hg⟩)

def LocalReciprocityCompatibility : Prop :=
  ∀ (y x : WeilDeligneTheory.Pt), y.IsLocalExtension x → ∀ (g : AbsGaloisRat) (hx : g ∈ x.W) (hy : g ∈ y.W),
    ((WeilDeligneTheory.weilReciprocityMap y ⟨g, hy⟩ : y.Kˣ) : y.K) = WeilDeligneTheory.Pt.nm y x (WeilDeligneTheory.weilReciprocityMap x ⟨g, hx⟩ : x.Kˣ)

def EmbeddingProductEqNorm : Prop :=
  ∀ (y x : WeilDeligneTheory.Pt) (p : ℕ) [Fact p.Prime], y.IsLocalExtension x → y.k = ⊥ → (p : Zb) ∈ x.P → ∀ (u : x.Kˣ) (u' : y.Kˣ),
    (u' : y.K) = WeilDeligneTheory.Pt.nm y x (u : x.K) →
      ArtinAllFieldsProofs.Top.wtChar (p := p) y.v (fun _ => 1) u' = ArtinAllFieldsProofs.Top.wtChar (p := p) x.v (fun _ => 1) u

def RecCycCut : Prop := LubinTateCyclotomicInertia → LocalReciprocityCompatibility → EmbeddingProductEqNorm → RecCyc

end ArtinAllFieldsProofs.SatoTateObjects
