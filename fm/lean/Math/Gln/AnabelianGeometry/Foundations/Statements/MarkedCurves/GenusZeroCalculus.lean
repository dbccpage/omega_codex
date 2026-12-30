import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZeroFamily
import Gln.AnabelianGeometry.Foundations.Families.CurveModels.PositiveGenusReduction

noncomputable section

namespace PadicSections
namespace G
namespace HR

open ProjectiveLineFamily

def ExistsPlaceOverPoint : Prop := ∀ (k : Type) [Field k] (x : Option k), ∃ V : B.HPlace k (RatFunc k), OverPt x V

def PlaceOverPointUnique : Prop := ∀ (k : Type) [Field k] (x : Option k) (V V' : B.HPlace k (RatFunc k)),
  OverPt x V → OverPt x V' → V = V'

def AbsoluteGaloisPreservesConstants : Prop := ∀ (p : ℕ) (K : Type) [Field K] (g : HE.GK K) (x : HE.Cl K),
  x ∈ kF (K := K) p → g x ∈ kF (K := K) p

def CurveFamilyOfGenusZero : Prop := ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), Hyps p l n π c PL ka S →
    ∀ F : MarkedFamilyData p l n π, IsGenusZeroFamilyData p l n π c PL F → ∀ (hP : ∀ s c, ∃ V : B.HPlace (kF (K := K) p) (RatFunc (kF (K := K) p)), OverPt (F.aK s c) V)
      (hS : ∀ s, Set.range (fun c => placeOverPoint (F.aK s c) (hP s c)) = ptS (F.aK s))
      (hk : ∀ (g : HE.GK K) (x : HE.Cl K), x ∈ kF (K := K) p → g x ∈ kF (K := K) p),
      IsCurveFamily p l n π c PL (gOf F hP hS hk) F.Fm.Gla (rootAsConstant F)

def PointRelationsAgree : Prop := ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), Hyps p l n π c PL ka S →
    ∀ F : MarkedFamilyData p l n π, IsGenusZeroFamilyData p l n π c PL F → ∀ (hP : ∀ s c, ∃ V : B.HPlace (kF (K := K) p) (RatFunc (kF (K := K) p)), OverPt (F.aK s c) V)
      (hS : ∀ s, Set.range (fun c => placeOverPoint (F.aK s c) (hP s c)) = ptS (F.aK s))
      (hk : ∀ (g : HE.GK K) (x : HE.Cl K), x ∈ kF (K := K) p → g x ∈ kF (K := K) p),
    ∀ m b j r (x y : PointTupleWithDegree (CurveFamilyPointData (gOf F hP hS hk) PL F.Fm.Gla m b) r), 1 ≤ m → 1 ≤ b → x ∈ AXs _ r → y ∈ AXs _ r →
      (pointRelationOfFamily F hP hS hk PL m b j r x y ↔
        smG (C := gOf F hP hS hk) (PL := PL) (Gla := F.Fm.Gla) (ze := rootAsConstant F) m b j r x y)

def CalcZFam : Prop := WeilSchmidtFrobenius → ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), Hyps p l n π c PL ka S →
    ∀ (C : CurveFamilyAnyGenus p l n K π) (Gla : ℕ → ℕ → Subgroup (HE.GK K)) (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p),
      IsCurveFamily p l n π c PL C Gla ze → ∀ (_ : Fact l.Prime) (PP : ValuationSubring Qb), PP.valuation (p : Qb) < 1 →
      FamilyCalculusWithZeros p l n PP C PL Gla ze (smG (C := C) (PL := PL) (Gla := Gla) (ze := ze)) 0


theorem zeroCalculus_congr {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] {π : E →* HE.GK K}
    [Fact l.Prime] (PP : ValuationSubring Qb) (C : CurveFamilyAnyGenus p l n K π) (PL : Set (ValuationSubring (HE.Cl K)))
    (Gla : ℕ → ℕ → Subgroup (HE.GK K)) (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p)
    (sm sm' : (m b : ℕ) → ℕ → (r : ℕ) → PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → Prop)
    (h : ∀ m b j r x y, 1 ≤ m → 1 ≤ b → x ∈ AXs _ r → y ∈ AXs _ r → (sm m b j r x y ↔ sm' m b j r x y)) :
    FamilyCalculusWithZeros p l n PP C PL Gla ze sm 0 → FamilyCalculusWithZeros p l n PP C PL Gla ze sm' 0 := by
  classical
  intro hZ m b hm hb
  obtain ⟨RR, ⟨h0, h1, h2, h3, h5, h6⟩, h7⟩ := hZ m b hm hb
  refine ⟨RR, ⟨h0, h1, h2, h3, ?_, h6⟩, h7⟩
  intro r j hj1 hj2 y hy
  obtain ⟨e, he, hx⟩ := h5 r j hj1 hj2 y hy
  refine ⟨e, he, fun x hx' => ?_⟩
  rw [hx x hx']
  exact if_congr (h m b j r x y hm hb hx' hy) rfl rfl

theorem calcR2_of (hZ : CalcZFam) (hBr : GenusZeroCalculusTransfer) (hPx : ExistsPlaceOverPoint) (hPu : PlaceOverPointUnique) (hKs : AbsoluteGaloisPreservesConstants)
    (hFG : CurveFamilyOfGenusZero) (hSm : PointRelationsAgree) : CalcR2 := by
  intro hW p l n ka K _ _ _ _ _ E _ _ _ _ _ _ π c S PL hy F hF hl PP hPP
  have hP : ∀ s c, ∃ V : B.HPlace (kF (K := K) p) (RatFunc (kF (K := K) p)), OverPt (F.aK s c) V :=
    fun s c => hPx _ (F.aK s c)
  have hS : ∀ s, Set.range (fun c => placeOverPoint (F.aK s c) (hP s c)) = ptS (F.aK s) := by
    intro s; ext V; constructor
    · rintro ⟨c, rfl⟩; exact ⟨c, (hP s c).choose_spec⟩
    · rintro ⟨i, hi⟩; exact ⟨i, hPu _ _ _ _ (hP s i).choose_spec hi⟩
  have hk := hKs p K
  refine hBr p l n ka K E π c S PL hy F hF hP hS hk hl PP hPP ?_
  refine zeroCalculus_congr PP (gOf F hP hS hk) PL F.Fm.Gla (rootAsConstant F) _ _ ?_
    (hZ hW p l n ka K E π c S PL hy (gOf F hP hS hk) F.Fm.Gla (rootAsConstant F)
      (hFG p l n ka K E π c S PL hy F hF hP hS hk) hl PP hPP)
  intro m b j r x y hm hb hx hy'
  exact (hSm p l n ka K E π c S PL hy F hF hP hS hk m b j r x y hm hb hx hy').symm

end HR
end G
end PadicSections
