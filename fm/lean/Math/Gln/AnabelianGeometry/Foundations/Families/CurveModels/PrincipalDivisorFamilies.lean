import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.CurveModels.PoleFunctions

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B FrattiniFrame

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}
  (C : CurveFamilyAnyGenus p l n K π) (PL : Set (ValuationSubring (HE.Cl K))) (Gla : ℕ → ℕ → Subgroup (HE.GK K))
  (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) (m b : ℕ) (r₀ : ℕ)
  (AF : Filter ((s : {s // s ∈ PL}) × (Fin r₀ → HPlace (kF (K := K) p) (C.L s.1))))

def G3 : Prop :=
  ∃ (r : ℕ) (μ : Fin (r + 1) → ℤ) (de : ℕ), ∃ ta ∈ DXf C PL ze m b (r₀ + (r + 1)), μ 0 = 0 ∧
    ¬ l ∣ de * ∑ i, (μ i).toNat ∧
    ∀ᶠ (o : (s : {s // s ∈ PL}) × (Fin r₀ → HPlace (kF (K := K) p) (C.L s.1))) in AF,
      {x : Fin (r + 1) → HPlace (kF (K := K) p) (C.L o.1.1) | ta o.1 (Fin.append o.2 x) = 0}.Finite ∧
      {x : Fin (r + 1) → HPlace (kF (K := K) p) (C.L o.1.1) | ta o.1 (Fin.append o.2 x) = 0}.ncard = de ∧
      ∀ x : Fin (r + 1) → HPlace (kF (K := K) p) (C.L o.1.1), ta o.1 (Fin.append o.2 x) = 0 →
        Function.Injective x ∧ ∃ f : C.L o.1.1, f ≠ 0 ∧
          IsDivOf (kF (K := K) p) (C.L o.1.1) f (∑ i, Finsupp.single (x i) (μ i))

open Classical in
def valAt {k L : Type} [Field k] [Field L] [Algebra k L] (V : HPlace k L) (f : L) : k :=
  if h : ∃ a, ValAt V f a then h.choose else 0

def KKs (q' : ℕ) : Finset ℕ := (Finset.range q').filter fun k => k % l ^ b = 1

open Classical in
def G5 (c : Fin n ⊕ Fin r₀) (q' : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (H : ι → (s : {s // s ∈ PL}) → (Fin r₀ → HPlace (kF (K := K) p) (C.L s.1)) → C.L s.1)
    (rh : ι → KKs (l := l) b q' → ℕ), (∀ i, H i ∈ LXf C PL ze m b r₀) ∧
    (fun k : KKs (l := l) b q' => if (k : ℕ) = 1 then (1 : ℤ) else 0) ∈
      Subring.closure (Set.range fun i => fun k => (rh i k : ℤ)) ∧
    ∀ᶠ (o : (s : {s // s ∈ PL}) × (Fin r₀ → HPlace (kF (K := K) p) (C.L s.1))) in AF,
      ∀ t ∈ FixedPointsWithPlaces (CurveFamilyPointData C PL Gla m b) n 0 r₀,
        (⟨tsub C PL Gla m b t, furtherPlacesOnCurve C PL Gla m b t⟩ :
          (s : {s // s ∈ PL}) × (Fin r₀ → HPlace (kF (K := K) p) (C.L s.1))) = o →
      ∀ i (k : KKs (l := l) b q'), ∃ α : Multiset (kF (K := K) p)ˣ, α.card = rh i k ∧ α.prod ^ q' = 1 ∧
        ∀ j : ℕ, 1 ≤ j →
          weightedOrbitZeta (phA (CurveFamilyPointData C PL Gla m b) n 1 t ^ j) (fun y =>
            if plH C PL Gla m b t.1.1 (y 0) = Sum.elim (C.S t.1.1.s) (furtherPlacesOnCurve C PL Gla m b t) c then 0 else
              valAt (plH C PL Gla m b t.1.1 (y 0)) (H i (tsub C PL Gla m b t) (furtherPlacesOnCurve C PL Gla m b t)) ^
                ((k : ℕ) * ((p ^ (t.1.2.1 * j) - 1) / q'))) =
            (α.map fun a => (1 - PowerSeries.C ((a : kF (K := K) p) ^ j) * PowerSeries.X :
              PowerSeries (kF (K := K) p))).prod

end HR
end G
end PadicSections
