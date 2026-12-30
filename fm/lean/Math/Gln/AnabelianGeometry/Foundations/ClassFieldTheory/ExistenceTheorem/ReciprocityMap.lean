import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ExistenceTheorem.ReciprocityLemmas
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.PrincipalDivisorDegree

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def FrobeniusValueUnique : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (G : Type) [CommGroup G] (et : HE.GK K →* G) (x : B.HPlace ka K),
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → HE.below w = x.1 → ∀ i, HE.InertAt i w → et i = 1) →
    ∀ g g', IsFrobeniusOverPlace x g → IsFrobeniusOverPlace x g' → et g = et g'

def frobeniusDivisorProd {G : Type} [CommGroup G] (M : Finset (B.HPlace ka K)) (et : HE.GK K →* G)
    (D : B.HDiv ka K) : G :=
  D.prod fun x k => if x ∈ M then 1 else et (frX x) ^ k

theorem frobeniusDivisorProd_add {G : Type} [CommGroup G] (M : Finset (B.HPlace ka K))
    (et : HE.GK K →* G) (D D' : B.HDiv ka K) :
    frobeniusDivisorProd M et (D + D') = frobeniusDivisorProd M et D * frobeniusDivisorProd M et D' := by
  unfold frobeniusDivisorProd
  refine Finsupp.prod_add_index' (fun x => by split_ifs <;> simp) (fun x a b => ?_)
  split_ifs <;> simp [zpow_add]

theorem frobeniusDivisorProd_pow {G : Type} [CommGroup G] (M : Finset (B.HPlace ka K))
    (et : HE.GK K →* G) (n : ℕ) (hn : ∀ g, et g ^ n = 1) (D : B.HDiv ka K) :
    frobeniusDivisorProd M et D ^ n = 1 := by
  unfold frobeniusDivisorProd Finsupp.prod
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun x _ => ?_
  dsimp only
  split_ifs
  · simp
  · rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hn, one_zpow]

theorem frobeniusDivisorProd_single {G : Type} [CommGroup G] (M : Finset (B.HPlace ka K))
    (et : HE.GK K →* G) (x : B.HPlace ka K) (hx : x ∉ M) :
    frobeniusDivisorProd M et (Finsupp.single x 1) = et (frX x) := by
  unfold frobeniusDivisorProd
  rw [Finsupp.prod_single_index (by split_ifs; all_goals simp)]
  simp [hx]

end FunctionFieldLFunctionRoots
end G
end PadicSections
