import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace CapD

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def IsPlaceOverConstants (V : ValuationSubring K) : Prop := V ≠ ⊤ ∧ ∀ c : ka, algebraMap ka K c ∈ V

def SUnit (S : Set (ValuationSubring K)) (f : K) : Prop :=
  f ≠ 0 ∧ ∀ V : ValuationSubring K, IsPlaceOverConstants (ka := ka) V → V ∉ S → f ∈ V ∧ f⁻¹ ∈ V

def RingRegularOff (S : Set (ValuationSubring K)) : Subring K where
  carrier := {f | ∀ V : ValuationSubring K, IsPlaceOverConstants (ka := ka) V → V ∉ S → f ∈ V}
  mul_mem' := fun ha hb V hV hS => V.mul_mem _ _ (ha V hV hS) (hb V hV hS)
  one_mem' := fun V _ _ => V.one_mem
  add_mem' := fun ha hb V hV hS => V.add_mem _ _ (ha V hV hS) (hb V hV hS)
  zero_mem' := fun V _ _ => V.zero_mem
  neg_mem' := fun ha V hV hS => V.neg_mem _ (ha V hV hS)

end CapD

open CapD

def SUnitsFinitelyGenerated : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], p.Prime →
    B.IsFunField ka K → ∀ S : Set (ValuationSubring K), S.Finite →
    ∃ gen : Finset Kˣ, (∀ z ∈ gen, SUnit (ka := ka) S (z : K)) ∧
      ∀ z : Kˣ, SUnit (ka := ka) S (z : K) → z ∈ Subgroup.closure (gen : Set Kˣ)

def SUnitEquationFiniteOffPthPowers : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], p.Prime →
    B.IsFunField ka K → ∀ S : Set (ValuationSubring K), S.Finite →
    {h : K | (∀ y : K, y ^ p ≠ h) ∧ SUnit (ka := ka) S h ∧ SUnit (ka := ka) S (1 - h)}.Finite

def SClassGroupFiniteExponent : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], p.Prime →
    B.IsFunField ka K → ∀ S : Set (ValuationSubring K), S.Finite →
    (∃ V ∈ S, IsPlaceOverConstants (ka := ka) V) →
    ∃ h0 : ℕ, 1 ≤ h0 ∧ ∀ I : Ideal (RingRegularOff (ka := ka) S), I ≠ ⊥ → ∃ z : RingRegularOff (ka := ka) S, I ^ h0 = Ideal.span {z}

def DvdOrderOfInertiaFixesRoot : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], p.Prime →
    B.IsFunField ka K → ∀ (m : ℕ), 1 ≤ m → ¬ p ∣ m → ∀ (a : K), a ≠ 0 → ∀ ro : HE.Cl K,
    ro ^ m = algebraMap K (HE.Cl K) a → ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ →
    (∀ c : ka, algebraMap K (HE.Cl K) (algebraMap ka K c) ∈ u) →
    (∀ g : HE.GK K, HE.InertAt g u → g ro = ro) →
    ∃ z w : K, w ∈ HE.below u ∧ w⁻¹ ∈ HE.below u ∧ a = z ^ m * w

def SmallDegreePolyVanishing : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], p.Prime →
    B.IsFunField ka K → ∀ (r : ℕ) (w : Fin r → HE.Cl K) (S : Set (ValuationSubring K)), S.Finite →
    ∃ E0 n0 : ℕ, 1 ≤ E0 ∧ 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n → n0.factorial ∣ n →
    ∀ P : MvPolynomial (Fin r) ℤ, P.totalDegree * E0 ≤ p ^ n →
    (∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S →
      (∀ c : ka, algebraMap K (HE.Cl K) (algebraMap ka K c) ∈ u) →
      (∃ g : HE.GK K, HE.Fr p g u n ∧ ∀ i, g (w i) = w i) → (∀ i, w i ∈ u) →
      u.valuation (MvPolynomial.eval₂ (Int.castRingHom (HE.Cl K)) w P) < 1) →
    MvPolynomial.eval₂ (Int.castRingHom (HE.Cl K)) w P = 0

end G
end PadicSections
