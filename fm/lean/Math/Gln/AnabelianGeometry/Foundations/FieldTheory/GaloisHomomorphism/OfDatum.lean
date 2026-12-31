import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisHomomorphism.Statement
import Gln.AnabelianGeometry.Foundations.Assembly.WeakChebotarevDischarged.Main
import Gln.AnabelianGeometry.Foundations.Curves.Chebotarev.Main
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.AllPrimes
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Main

noncomputable section

namespace PadicSections
namespace G
namespace HomH

open HE

variable {K L : Type} [Field K] [Field L]

def PlH (si : GK K →* GK L) : Prop :=
  ∃ RR : ValuationSubring (Cl L), (∀ g x, si g x ∈ RR ↔ x ∈ RR) ∧
    ∃ pi : RR →+* Cl K, IsLocalHom pi ∧
      ∀ g (x : RR) (h : si g (x : Cl L) ∈ RR), pi ⟨_, h⟩ = g (pi x)

def DegH (p l : ℕ) (si : GK K →* GK L) : Prop :=
  ∃ (L' : IntermediateField L (Cl L)) (xs : Finset (Cl L)), FiniteDimensional L L' ∧
    (∀ x ∈ xs, x ∈ L' ∧ x ≠ 0) ∧
    ∀ g : GK K, IsProLElement l g → (∀ y ∈ L', si g y = y) → (∀ y ∈ kSet (K := L) p, si g y = y) →
      (∀ x ∈ xs, ∀ (a : ℕ) (y : Cl L), y ^ (l ^ a) = x → si g y = y) → si g = 1

def GaloisHomDatumExists : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K →
  ∀ (L : Type) [Field L] [CharP L p], (∃ s : Finset L, Subfield.closure (s : Set L) = ⊤) →
  ∀ si : GK K →* GK L, Continuous si →
  ∀ j : Cl L → Cl K, ConstIso p j → (∀ g, ∀ c ∈ kSet (K := L) p, j (si g c) = g (j c)) →
    ∃ D : Datum K, DensityEvaluationRootConditions p l D ∧ (HasStableValuationRing D → PlH si) ∧ (DegreeCondition p l D → DegH p l si)

theorem galoisHomDichotomy_of_datum (hD : GaloisHomDatumExists) (hN : LocalFieldExtensionStatement) : GaloisHomDichotomy := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK L _ _ hL si hsi j hj hjs
  obtain ⟨D, hR, hPl, hDeg⟩ := hD p l hp hl hpl ka K hK L hL si hsi j hj hjs
  rcases PadicSections.e0 FunctionFieldChebotarev.weak_chebotarev_holds hN PadicSections.unramifiedRankTwoRepExists_holds PadicSections.h0_holds p l hp hl hpl ka K hK D hR with h | h
  · exact Or.inl (hPl h)
  · exact Or.inr (hDeg h)


def FgFun : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], B.IsFunField k F →
    (∃ s : Finset k, Subfield.closure (s : Set k) = ⊤) → ∃ s : Finset F, Subfield.closure (s : Set F) = ⊤

def HomSet (p : ℕ) (si : GK K →* GK L) : Prop :=
  Continuous si ∧ IsOpen (Set.range si) ∧
    ∃ j : Cl L → Cl K, ConstIso p j ∧ ∀ g, ∀ c ∈ kSet (K := L) p, j (si g c) = g (j c)

def GaloisHomPlaceCase : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (kb L : Type) [Field kb] [Finite kb] [CharP kb p] [Field L] [Algebra kb L], B.IsFunField kb L →
  ∀ si : GK K →* GK L, HomSet p si → PlH si → ∃ pi : Cl L →+* Cl K, ∀ g x, pi (si g x) = g (pi x)

def HomNoDeg : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (kb L : Type) [Field kb] [Finite kb] [CharP kb p] [Field L] [Algebra kb L], B.IsFunField kb L →
  ∀ si : GK K →* GK L, HomSet p si → ∀ l, l.Prime → l ≠ p → ¬ DegH p l si

def IsBirationalSectionSetting {K L : Type} [Field K] [Field L] [Algebra K L] (ι : Cl K →+* Cl L) (si : GK K →* GK L) :
    Prop :=
  B.IsFunField K L ∧ (∃ x : L, Transcendental K x ∧ Algebra.IsSeparable (IntermediateField.adjoin K {x}) L) ∧
    (∀ a : K, ι (algebraMap K (Cl K) a) = algebraMap L (Cl L) (algebraMap K L a)) ∧
    Continuous si ∧ ∀ g x, si g (ι x) = ι (g x)

def SectionFixesValuationRing (p : ℕ) {K L : Type} [Field K] [Field L] [Algebra K L] (ι : Cl K →+* Cl L)
    (si : GK K →* GK L) : Prop :=
  ∃ RR : ValuationSubring (Cl L), RR ≠ ⊤ ∧ (∀ x, ι x ∈ RR) ∧ (∀ g x, si g x ∈ RR ↔ x ∈ RR) ∧
    ∀ y : L, algebraMap L (Cl L) y ∈ RR → ∃ (n : ℕ) (c : K),
      RR.valuation (algebraMap L (Cl L) y ^ (p ^ n) - algebraMap L (Cl L) (algebraMap K L c)) < 1

def BirationalSectionConstantsMatch : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L : Type) [Field L] [Algebra K L] (ι : Cl K →+* Cl L) (si : GK K →* GK L), IsBirationalSectionSetting ι si →
    ∃ j : Cl L → Cl K, ConstIso p j ∧ ∀ g, ∀ c ∈ kSet (K := L) p, j (si g c) = g (j c)

def BirationalSectionNotDeg : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L : Type) [Field L] [Algebra K L] (ι : Cl K →+* Cl L) (si : GK K →* GK L), IsBirationalSectionSetting ι si →
    ∀ l, l.Prime → l ≠ p → ¬ DegH p l si

def BirationalSectionPlaceCase : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L : Type) [Field L] [Algebra K L] (ι : Cl K →+* Cl L) (si : GK K →* GK L), IsBirationalSectionSetting ι si →
    PlH si → SectionFixesValuationRing p ι si

theorem fg_of_finite (k : Type) [Field k] [Finite k] :
    ∃ s : Finset k, Subfield.closure (s : Set k) = ⊤ :=
  ⟨(Set.finite_univ (α := k)).toFinset, by simp⟩

theorem hom_of (hD : GaloisHomDichotomy) (hF : FgFun) (hP : GaloisHomPlaceCase) (hG : HomNoDeg) : OpenGaloisHomFromFieldHom := by
  intro p hp ka K _ _ _ _ _ hK kb L _ _ _ _ _ hL si hsi hop j hj hjs
  have : CharP L p := charP_of_injective_algebraMap (algebraMap kb L).injective p
  have hS : HomSet p si := ⟨hsi, hop, j, hj, hjs⟩
  obtain ⟨l, hle, hl⟩ := Nat.exists_infinite_primes (p + 1)
  have hlp : l ≠ p := by omega
  have hfg : ∃ s : Finset L, Subfield.closure (s : Set L) = ⊤ := hF kb L hL (fg_of_finite kb)
  rcases hD p l hp hl hlp.symm ka K hK L hfg si hsi j hj hjs with h | h
  · exact hP p hp ka K hK kb L hL si hS h
  · exact absurd h (hG p hp ka K hK kb L hL si hS l hl hlp)

theorem birationalSection_of_dichotomy (hD : GaloisHomDichotomy) (hF : FgFun) (hJ : BirationalSectionConstantsMatch) (hP : BirationalSectionPlaceCase) (hG : BirationalSectionNotDeg) : BirationalSectionConjectureFunctionField := by
  intro p hp ka K _ _ _ _ _ hK L _ _ hL hsep ι hι si hsi hsec
  have hS : IsBirationalSectionSetting ι si := ⟨hL, hsep, hι, hsi, hsec⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  obtain ⟨j, hj, hjs⟩ := hJ p hp ka K hK L ι si hS
  obtain ⟨l, hle, hl⟩ := Nat.exists_infinite_primes (p + 1)
  have hlp : l ≠ p := by omega
  have hfg : ∃ s : Finset L, Subfield.closure (s : Set L) = ⊤ := hF K L hL (hF ka K hK (fg_of_finite ka))
  rcases hD p l hp hl hlp.symm ka K hK L hfg si hsi j hj hjs with h | h
  · exact hP p hp ka K hK L ι si hS h
  · exact absurd h (hG p hp ka K hK L ι si hS l hl hlp)

structure Leaves : Prop where
  dat : GaloisHomDatumExists
  fg : FgFun
  galoisHomPlaceCase₂ : GaloisHomPlaceCase
  homNoDeg : HomNoDeg
  sectionConstantsMatch : BirationalSectionConstantsMatch
  sectionPlaceCase : BirationalSectionPlaceCase
  sectionNotDeg : BirationalSectionNotDeg

theorem cut_of (h : Leaves) (hN : LocalFieldExtensionStatement) : GaloisHomDichotomy ∧ OpenGaloisHomFromFieldHom ∧ BirationalSectionConjectureFunctionField :=
  ⟨galoisHomDichotomy_of_datum h.dat hN, hom_of (galoisHomDichotomy_of_datum h.dat hN) h.fg h.galoisHomPlaceCase₂ h.homNoDeg,
    birationalSection_of_dichotomy (galoisHomDichotomy_of_datum h.dat hN) h.fg h.sectionConstantsMatch h.sectionPlaceCase h.sectionNotDeg⟩

end HomH
end G
end PadicSections
