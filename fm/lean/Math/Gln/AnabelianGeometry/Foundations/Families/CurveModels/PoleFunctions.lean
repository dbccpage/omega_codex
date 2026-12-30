import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.DefinableFunctions.ValuesAtPlaces
import Gln.AnabelianGeometry.Foundations.Families.DefinableFunctions.RiemannRochBases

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

def memberLabelledPlace (c : Fin n ⊕ Fin r₀) (o : (s : {s // s ∈ PL}) × (Fin r₀ → HPlace (kF (K := K) p) (C.L s.1))) :
    HPlace (kF (K := K) p) (C.L o.1.1) :=
  Sum.elim (C.S o.1.1) o.2 c

def PoleEx {k L : Type} [Field k] [Field L] [Algebra k L] (c : HPlace k L) (j : ℕ) (f : L) : Prop :=
  f ∈ LSp (K := k) (F := L) ((j : ℤ) • Finsupp.single c 1) ∧ f ∉ LSp (K := k) (F := L) (((j : ℤ) - 1) • Finsupp.single c 1)

def G4 (c : Fin n ⊕ Fin r₀) : Prop :=
  ∃ f ∈ LXf C PL ze m b r₀, ∃ f' ∈ LXf C PL ze m b r₀, ∀ᶠ o in AF,
    PoleEx (memberLabelledPlace C PL r₀ c o) (2 * C.g + 1) (f o.1 o.2) ∧ PoleEx (memberLabelledPlace C PL r₀ c o) (2 * C.g + 2) (f' o.1 o.2)

open Classical in
def G6 (c : Fin n ⊕ Fin r₀) (q' : ℕ) : Prop :=
  ∀ (D : ℕ) (pm : Fin D → (s : {s // s ∈ PL}) → (Fin r₀ → HPlace (kF (K := K) p) (C.L s.1)) → kF (K := K) p),
  (∀ i, pm i ∈ DXf C PL ze m b r₀) →
  (∀ᶠ (o : (s : {s // s ∈ PL}) × (Fin r₀ → HPlace (kF (K := K) p) (C.L s.1))) in AF,
    Polynomial.Separable (Polynomial.X ^ D + ∑ i, Polynomial.C (pm i o.1 o.2) * Polynomial.X ^ (i : ℕ))) →
  ∃ Th ∈ DXf C PL ze m b (r₀ + 2), ∃ h ∈ DXf C PL ze m b (r₀ + 2),
    (∀ s (x : Fin (r₀ + 2) → HPlace (kF (K := K) p) (C.L s.1)),
      (x (Fin.natAdd r₀ 0) = Sum.elim (C.S s.1) (fun a => x (Fin.castAdd 2 a)) c ∨
        x (Fin.natAdd r₀ 1) = Sum.elim (C.S s.1) (fun a => x (Fin.castAdd 2 a)) c) → h s x = 0) ∧
    ∀ᶠ (o : (s : {s // s ∈ PL}) × (Fin r₀ → HPlace (kF (K := K) p) (C.L s.1))) in AF,
      ∀ t ∈ FixedPointsWithPlaces (CurveFamilyPointData C PL Gla m b) n 0 r₀,
        (⟨tsub C PL Gla m b t, furtherPlacesOnCurve C PL Gla m b t⟩ :
          (s : {s // s ∈ PL}) × (Fin r₀ → HPlace (kF (K := K) p) (C.L s.1))) = o →
      ∀ th : kF (K := K) p, th ^ (p ^ t.1.2.1) = th →
      (Polynomial.X ^ D + ∑ i, Polynomial.C (pm i (tsub C PL Gla m b t) (furtherPlacesOnCurve C PL Gla m b t)) *
        Polynomial.X ^ (i : ℕ)).eval th = 0 →
      weightedOrbitZeta (phA (CurveFamilyPointData C PL Gla m b) n 2 t) (fun y =>
        let x : Fin (r₀ + 2) → HPlace (kF (K := K) p) (C.L t.1.1.s) :=
          Fin.append (furtherPlacesOnCurve C PL Gla m b t) (fun i => plH C PL Gla m b t.1.1 (y i))
        if Th (tsub C PL Gla m b t) x = th then
          h (tsub C PL Gla m b t) x ^ ((p ^ t.1.2.1 - 1) / q') else 0) = 1 - PowerSeries.X

end HR
end G
end PadicSections
