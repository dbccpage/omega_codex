import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConverseFromCharacters.Defs
import Gln.AnabelianGeometry.Foundations.Adeles.FunctionFieldIdeles.HeckeCharacters

noncomputable section

namespace PadicSections
namespace G
namespace CapG

open GenusZeroPrimeToP ConverseFromCharacters

variable {K : Type} [Field K]

def IsConstantExtensionOfDegree₂ (p n : ℕ) (ka' K' : Type) [Field ka'] [Field K'] [Algebra ka' K'] [Algebra K K']
    (j : K' →ₐ[K] HE.Cl K) : Prop :=
  Nat.card ka' = p ^ n ∧ B.IsFunField ka' K' ∧
    (Set.range j : Set (HE.Cl K)) = (IntermediateField.adjoin K {z : HE.Cl K | z ^ (p ^ n) = z} : Set (HE.Cl K))

def HeckeCharacterExists (p n0 : ℕ) (S : Set (ValuationSubring K)) (y : ValuationSubring (HE.Cl K) → HR.kF (K := K) p) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n0 ∣ n → ∀ (ka' K' : Type) [Field ka'] [Finite ka'] [Field K'] [Algebra ka' K']
    [Algebra K K'] (j : K' →ₐ[K] HE.Cl K), IsConstantExtensionOfDegree₂ p n ka' K' j →
  ∀ pi : B.HPlace ka' K' → K'ˣ, (∀ v, B.IsUnif v (pi v : K')) →
  ∃ M : Finset (B.HPlace ka' K'), (∀ v ∈ M, v.1.comap (algebraMap K K') ∈ S) ∧
    ∃ ch : FunctionFieldLFunctionRoots.Ide ka' K' →* (HR.kF (K := K) p)ˣ, FunctionFieldLFunctionRoots.IsHecke M ch ∧
      ∀ u ∈ closurePlacesOffSet S, ∀ v : B.HPlace ka' K', v.1 = u.comap (j : K' →+* HE.Cl K) →
        ((ch (FunctionFieldLFunctionRoots.piE pi (Finsupp.single v 1)) : (HR.kF (K := K) p)ˣ) : HR.kF (K := K) p) =
          y u ^ ((p ^ (n * v.deg) - 1) / (p ^ n - 1))

end CapG

open CapG GenusZeroPrimeToP ConverseFromCharacters

def GL1ConverseHeckeCharacters : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], p.Prime →
    B.IsFunField ka K → ∀ S : Set (ValuationSubring K), S.Finite →
  ∀ n0 : ℕ, 1 ≤ n0 → ∀ x : ValuationSubring (HE.Cl K) → HR.kF (K := K) p,
    (∀ u ∈ closurePlacesOffSet S, x u ≠ 0 ∧ x u ≠ 1) → EqY p S x → HeckeCharacterExists p n0 S x → HeckeCharacterExists p n0 S (fun u => 1 - x u) →
    ∃ (si : HR.kF (K := K) p ≃+* HR.kF (K := K) p) (h : HE.Cl K), (∀ g : HE.GK K, g h = h) ∧
      ∀ u ∈ closurePlacesOffSet S, HasValueAtPlace₆ u h (si (x u))

def HeckeCharOfGaloisChar₂ : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], p.Prime →
    B.IsFunField ka K → ∀ S : Set (ValuationSubring K), S.Finite →
  ∀ y : ValuationSubring (HE.Cl K) → HR.kF (K := K) p, (∀ u ∈ closurePlacesOffSet S, y u ≠ 0) → EqY p S y → CharacterConditionOnWholeGroup p S y →
    HeckeCharacterExists p 1 S y

def GaloisCharOfHeckeChar : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], p.Prime →
    B.IsFunField ka K → ∀ S : Set (ValuationSubring K), S.Finite →
  ∀ n0 : ℕ, 1 ≤ n0 → ∃ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) ∧ H.Normal ∧
    ∀ y : ValuationSubring (HE.Cl K) → HR.kF (K := K) p, (∀ u ∈ closurePlacesOffSet S, y u ≠ 0) → EqY p S y →
      HeckeCharacterExists p n0 S y → ChH p H S y

def GL1ConverseOnOpenSubgroup : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], p.Prime →
    B.IsFunField ka K → ∀ S : Set (ValuationSubring K), S.Finite →
  ∀ x : ValuationSubring (HE.Cl K) → HR.kF (K := K) p, (∀ u ∈ closurePlacesOffSet S, x u ≠ 0 ∧ x u ≠ 1) → EqY p S x →
  ∀ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) → H.Normal → ChH p H S x →
    ChH p H S (fun u => 1 - x u) →
    ∃ (si : HR.kF (K := K) p ≃+* HR.kF (K := K) p) (h : HE.Cl K), (∀ g : HE.GK K, g h = h) ∧
      ∀ u ∈ closurePlacesOffSet S, HasValueAtPlace₆ u h (si (x u))

theorem capGL1A_of (hC : GaloisCharOfHeckeChar) (hH : GL1ConverseOnOpenSubgroup) : GL1ConverseHeckeCharacters := by
  intro p ka K _ _ _ _ _ hp hK S hS n0 hn0 x hx hE h1 h2
  obtain ⟨H, hHo, hHn, hCh⟩ := hC p ka K hp hK S hS n0 hn0
  refine hH p ka K hp hK S hS x hx hE H hHo hHn (hCh x (fun u hu => (hx u hu).1) hE h1) (hCh _ ?_ ?_ h2)
  · intro u hu
    exact sub_ne_zero.2 (Ne.symm (hx u hu).2)
  · intro u hu g
    show ((1 - x (HE.act g u) : HR.kF (K := K) p) : HE.Cl K) = g ((1 - x u : HR.kF (K := K) p) : HE.Cl K)
    push_cast
    rw [map_sub, map_one, hE u hu g]

end G
end PadicSections
