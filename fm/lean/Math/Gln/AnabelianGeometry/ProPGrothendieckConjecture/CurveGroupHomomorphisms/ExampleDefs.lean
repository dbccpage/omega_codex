import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ActionExtensionDefs

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.L0 (Qb)
def DoubleCoverNumberFieldExample : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ (K Ω E : Type) (_ : Field K) (_ : CharZero K) (_ : Field Ω) (_ : Algebra K Ω)
    (_ : IsAlgClosed Ω) (L L' : IntermediateField K Ω) (C : Set (ValuationSubring L)) (C' : Set (ValuationSubring L')) (_ : Group E)
    (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : T2Space E) (φ : (Ω ≃ₐ[L] Ω) →* E) (j : (Ω ≃ₐ[L'] Ω) →* E),
    L ≠ L' ∧ IsSubPadic p K ∧ Cv L C ∧ Cv L' C' ∧ Continuous j ∧ Function.Surjective j ∧
    j.ker = (MaxProPUnramifiedKernel L' C' p).map (Ge L').subtype ∧ (∃ x ∈ Ge L', ∃ y ∈ Ge L', j (x * y) ≠ j (y * x)) ∧ Continuous φ ∧
    IsOpen (φ.range : Set E) ∧ (∀ s ∈ MaxProPUnramifiedKernel L C p, φ s.1 = 1) ∧ ∀ s t, φ s = j t → ∀ x, IsAlgebraic K x → s x = t x
def SurfaceQuotientPadicExample : Prop := ∀ q g₀ : ℕ, q.Prime → q ≠ 2 → 2 ≤ g₀ → ¬ ForallSurfaceQuotients fun p _ _ _ _ _ _ _ L _ _ g a b h =>
  p = q → g = g₀ → ∀ ι, Lc p ι → ¬ (IsGroupOfUniqueCompleteCurve L p h ∧ InertiaInfiniteOnSecondHomology L p a b h ι)
def GroupExtensionExample : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ), p ≠ 2 → 2 ≤ g → ∃ (K Ω Q E : Type) (_ : Field K) (_ : CharZero K) (_ : Field Ω)
    (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (L : IntermediateField K Ω) (C : Set (ValuationSubring L)) (_ : Group Q) (_ : TopologicalSpace Q)
    (_ : IsTopologicalGroup Q) (_ : CompactSpace Q) (_ : TotallyDisconnectedSpace Q) (_ : Group E) (_ : TopologicalSpace E)
    (_ : IsTopologicalGroup E) (_ : T2Space E) (a b : Fin g → Q) (j : Q →* E) (φ : (Ω ≃ₐ[L] Ω) →* E),
    Cv L C ∧ IsProPSurfaceGroup p a b ∧ (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) ∧ Continuous j ∧ Function.Injective j ∧ j.range.Normal ∧
    Continuous φ ∧ j.range ⊔ φ.range = ⊤ ∧ j.range.comap φ = Ge L ∧ IsOpen (φ.range : Set E) ∧ (∀ s ∈ MaxProPUnramifiedKernel L C p, φ s.1 = 1) ∧
    IsSubPadic p K ∧ ∀ (s : Ω ≃ₐ[L] Ω) (c : Q → Q), (∀ x, j (c x) = φ s * j x * (φ s)⁻¹) →
      ∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m →
        om p (c ∘ a) (c ∘ b) l m = (cyclotomicCharacter Ω p s.toRingEquiv : ℤ_[p]ˣ) * om p a b l m
def FullTowerLevelsExample : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ g, 2 ≤ g → ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q)
  (_ : IsTopologicalGroup Q) (_ : CompactSpace Q) (_ : T2Space Q) (_ : TotallyDisconnectedSpace Q) (a b : Fin g → (⊤ : Subgroup Q))
  (T : BranchedGaloisCover (Qb p) Q), IsSubPadic p ℚ_[p] ∧ IsOddProPSurfaceGroup p a b ∧ T.IsFreeOnPlacesWithGenus g ∧ Cof p T ∧ T.SmallAutomorphismsLiftToTowers p T ℚ_[p] (Tr p) ∧ Quo T ⊤ (⊤ : Subgroup Q).subtype T (AlgHom.id _ _)
end ProPGrothendieck
