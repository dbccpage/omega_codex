import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.DefinableFunctions.ValuesAtPlaces
import Gln.AnabelianGeometry.Foundations.Families.DefinableFunctions.ClosureProperties

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B FrattiniFrame

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}
  (C : CurveFamilyAnyGenus p l n K π) (PL : Set (ValuationSubring (HE.Cl K)))
  (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) (m b : ℕ)

open Classical in
def normalizedFunctionOfDivisor {N : ℕ} (μ : Fin N → ℤ) (a : Fin N) (s : {s // s ∈ PL})
    (x : Fin N → HPlace (kF (K := K) p) (C.L s.1)) : C.L s.1 :=
  if h : ∃ f : C.L s.1, f ≠ 0 ∧ IsDivOf (kF (K := K) p) (C.L s.1) f (∑ j, Finsupp.single (x j) (μ j)) ∧
      ValAt (x a) f 1 then h.choose else 0

open Classical in
def X5 : Prop :=
  (∀ (N N' : ℕ) (σ : Fin N → Fin N'), ∀ ta ∈ DXf C PL ze m b N,
    (fun (s : {s // s ∈ PL}) (x : Fin N' → HPlace (kF (K := K) p) (C.L s.1)) => ta s (x ∘ σ)) ∈ DXf C PL ze m b N') ∧
  (∀ (N N' : ℕ) (σ : Fin N → Fin N'), ∀ f ∈ LXf C PL ze m b N,
    (fun (s : {s // s ∈ PL}) (x : Fin N' → HPlace (kF (K := K) p) (C.L s.1)) => f s (x ∘ σ)) ∈ LXf C PL ze m b N') ∧
  (∀ N, ∀ f ∈ LXf C PL ze m b N, ∀ g ∈ LXf C PL ze m b N,
    (fun (s : {s // s ∈ PL}) (x : Fin N → HPlace (kF (K := K) p) (C.L s.1)) => f s x + g s x) ∈ LXf C PL ze m b N ∧ (fun (s : {s // s ∈ PL}) (x : Fin N → HPlace (kF (K := K) p) (C.L s.1)) => f s x * g s x) ∈ LXf C PL ze m b N ∧
    (fun (s : {s // s ∈ PL}) (x : Fin N → HPlace (kF (K := K) p) (C.L s.1)) => (f s x)⁻¹) ∈ LXf C PL ze m b N) ∧
  (∀ N, ∀ ta ∈ DXf C PL ze m b N, (fun (s : {s // s ∈ PL}) (x : Fin N → HPlace (kF (K := K) p) (C.L s.1)) => algebraMap (kF (K := K) p) (C.L s.1) (ta s x)) ∈ LXf C PL ze m b N) ∧
  (∀ N, ∀ f ∈ LXf C PL ze m b N, ∀ (j : Fin N) (ta : (s : {s // s ∈ PL}) → (Fin N → HPlace (kF (K := K) p) (C.L s.1)) →
      kF (K := K) p), (∀ s x, ValAt (x j) (f s x) (ta s x)) → ta ∈ DXf C PL ze m b N) ∧
  (∀ N, ∀ f ∈ LXf C PL ze m b N, ∀ (c : Fin n) (ta : (s : {s // s ∈ PL}) → (Fin N → HPlace (kF (K := K) p) (C.L s.1)) →
      kF (K := K) p), (∀ s x, ValAt (C.S s.1 c) (f s x) (ta s x)) → ta ∈ DXf C PL ze m b N) ∧
  (∀ N, ∀ f ∈ LXf C PL ze m b N, (fun (s : {s // s ∈ PL}) (x : Fin N → HPlace (kF (K := K) p) (C.L s.1)) => if f s x = 0 then (1 : kF (K := K) p) else 0) ∈ DXf C PL ze m b N) ∧
  (∀ N (μ : Fin N → ℤ) (a : Fin N), normalizedFunctionOfDivisor C PL μ a ∈ LXf C PL ze m b N) ∧
  (∀ N, ∀ ta ∈ DXf C PL ze m b N, ∀ tb ∈ DXf C PL ze m b N,
    (fun (s : {s // s ∈ PL}) (x : Fin N → HPlace (kF (K := K) p) (C.L s.1)) => ta s x + tb s x) ∈ DXf C PL ze m b N ∧ (fun (s : {s // s ∈ PL}) (x : Fin N → HPlace (kF (K := K) p) (C.L s.1)) => ta s x * tb s x) ∈ DXf C PL ze m b N ∧
    (fun (s : {s // s ∈ PL}) (x : Fin N → HPlace (kF (K := K) p) (C.L s.1)) => -ta s x) ∈ DXf C PL ze m b N ∧ (fun (s : {s // s ∈ PL}) (x : Fin N → HPlace (kF (K := K) p) (C.L s.1)) => (ta s x)⁻¹) ∈ DXf C PL ze m b N) ∧
  (∀ N, (fun (s : {s // s ∈ PL}) (_ : Fin N → HPlace (kF (K := K) p) (C.L s.1)) => (1 : kF (K := K) p)) ∈ DXf C PL ze m b N) ∧
  (∀ N, ∀ ta ∈ DXf C PL ze m b N, ∀ ta' : (s : {s // s ∈ PL}) → (Fin N → HPlace (kF (K := K) p) (C.L s.1)) → kF (K := K) p,
    (∀ s x, ta' s x ^ p = ta s x) → ta' ∈ DXf C PL ze m b N) ∧
  (∀ N, ∀ f ∈ LXf C PL ze m b N, (fun (s : {s // s ∈ PL}) (x : Fin N → HPlace (kF (K := K) p) (C.L s.1)) => -f s x) ∈ LXf C PL ze m b N) ∧
  (∀ N, ∀ f ∈ LXf C PL ze m b N, ∀ (j : Fin N) (e : ℤ),
    (fun (s : {s // s ∈ PL}) (x : Fin N → HPlace (kF (K := K) p) (C.L s.1)) => if OrdIs (x j) (f s x) e then (1 : kF (K := K) p) else 0) ∈ DXf C PL ze m b N) ∧
  (∀ N, ∀ f ∈ LXf C PL ze m b N, ∀ (c : Fin n) (e : ℤ),
    (fun (s : {s // s ∈ PL}) (x : Fin N → HPlace (kF (K := K) p) (C.L s.1)) => if OrdIs (C.S s.1 c) (f s x) e then (1 : kF (K := K) p) else 0) ∈ DXf C PL ze m b N) ∧
  (∀ N (i j : Fin N), (fun (s : {s // s ∈ PL}) (x : Fin N → HPlace (kF (K := K) p) (C.L s.1)) => if x i = x j then (1 : kF (K := K) p) else 0) ∈ DXf C PL ze m b N) ∧
  (∀ N (j : Fin N) (c : Fin n), (fun (s : {s // s ∈ PL}) (x : Fin N → HPlace (kF (K := K) p) (C.L s.1)) => if x j = C.S s.1 c then (1 : kF (K := K) p) else 0) ∈ DXf C PL ze m b N) ∧
  (∀ N, ∀ ch ∈ DXf C PL ze m b N, (∀ s x, ch s x = 0 ∨ ch s x = 1) → ∀ f ∈ LXf C PL ze m b N, ∀ g ∈ LXf C PL ze m b N,
    (fun (s : {s // s ∈ PL}) (x : Fin N → HPlace (kF (K := K) p) (C.L s.1)) => if ch s x = 1 then f s x else g s x) ∈ LXf C PL ze m b N) ∧
  (∀ ta : MarkedFamilyMember (TypeFamilyOnPlaces C PL ze m b) → kF (K := K) p, ta ∈ definableFunctionRing (TypeFamilyOnPlaces C PL ze m b) 0 ↔
    (fun (s : {s // s ∈ PL}) (_ : Fin 0 → HPlace (kF (K := K) p) (C.L s.1)) => ta (placeAsSizeZeroObject m b s)) ∈ DXf C PL ze m b 0) ∧
  (∀ f : (o : MarkedFamilyMember (TypeFamilyOnPlaces C PL ze m b)) → (TypeFamilyOnPlaces C PL ze m b).L o.i, f ∈ dfFn (TypeFamilyOnPlaces C PL ze m b) 0 →
    (fun (s : {s // s ∈ PL}) (_ : Fin 0 → HPlace (kF (K := K) p) (C.L s.1)) =>
      (show C.L s.1 from f (placeAsSizeZeroObject m b s))) ∈ LXf C PL ze m b 0) ∧
  (∀ N, ∀ f ∈ LXf C PL ze m b N, ∀ e : ℕ,
    (fun (s : {s // s ∈ PL}) (x : Fin N → HPlace (kF (K := K) p) (C.L s.1)) =>
      if UltralimitFunctionField.functionDegree₂ (kF (K := K) p) (C.L s.1) (f s x) = e then (1 : kF (K := K) p) else 0) ∈ DXf C PL ze m b N) ∧
  (1 ≤ b → (fun (s : {s // s ∈ PL}) (_ : Fin 0 → HPlace (kF (K := K) p) (C.L s.1)) => ze b s.1) ∈ DXf C PL ze m b 0) ∧
  (∀ N, ∀ f ∈ LXf C PL ze m b N, ∃ B : ℕ, ∀ s x, UltralimitFunctionField.functionDegree₂ (kF (K := K) p) (C.L s.1) (f s x) ≤ B)

def MemberFrobeniusRelations (Gla : ℕ → ℕ → Subgroup (HE.GK K)) : Prop :=
  ∀ (N : ℕ) (g : HE.GK K) (s : {s // s ∈ PL}) (d : ℕ) (hg : HE.act g s.1 = s.1), g ∈ Gla m b → HE.Fr p g s.1 d →
  ∀ x : Fin N → HPlace (kF (K := K) p) (C.L s.1),
  ∀ gx : Fin N → HPlace (kF (K := K) p) (C.L s.1), (∀ j, (gx j).1 = (x j).1.comap (C.tr g s.1 s.1 hg).symm.toRingHom) →
    (∀ ta ∈ DXf C PL ze m b N, ta s gx = ta s x ^ (p ^ d)) ∧
    ∀ f ∈ LXf C PL ze m b N, C.tr g s.1 s.1 hg (f s x) = f s gx

def WitnessPlacesFrobeniusBijection (Gla : ℕ → ℕ → Subgroup (HE.GK K)) : Prop :=
  ∀ w : FrobeniusWitness C PL Gla m b, Function.Bijective (plH C PL Gla m b w) ∧
    (∀ d' (y : CuspOrPoint (CurveFamilyPointData C PL Gla m b) n w), d' ∈ DgG w →
      (plH C PL Gla m b w (frA (CurveFamilyPointData C PL Gla m b) n w d' y)).1 =
        (plH C PL Gla m b w y).1.comap (C.tr (w.g ^ (d' / w.d)) w.s w.s (w.hpow _)).symm.toRingHom) ∧
    ∀ j, 1 ≤ j → HE.Fr p (w.g ^ j) w.s (w.d * j)

def DefinableClosureAndFrobenius : Prop := ∀ (p l n : ℕ) (K : Type) [Field K] (E : Type) [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker) (C : CurveFamilyAnyGenus p l n K π)
  (PL : Set (ValuationSubring (HE.Cl K))) (Gla : ℕ → ℕ → Subgroup (HE.GK K))
  (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) (m b : ℕ),
  Continuous π → GeneralFamilyTypeFiniteness.PrimeCharFamilyHypotheses (TypeFamilyOnPlaces C PL ze m b) → IsCurveFamily p l n π c PL C Gla ze →
    X5 C PL ze m b ∧ MemberFrobeniusRelations C PL ze m b Gla ∧ WitnessPlacesFrobeniusBijection C PL m b Gla

end HR
end G
end PadicSections
