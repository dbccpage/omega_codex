import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.SubPadicGalois
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.ConditionalStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
def SubPadicGaloisFieldClass : Prop := ∀ (p : ℕ) [Fact p.Prime] (K K' : Type) [Field K] [Field K'] [Algebra K K'], IsGaloisOverSubPadic p K → Nonempty (AlgebraicClosure K →+* PadicAlgCl p) ∧ ((⊤ : IntermediateField K K').FG → IsGaloisOverSubPadic p K')
def AW' (T : ∀ (_ : ℕ) (_ : Set ℕ) (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω), Set (ValuationSubring L) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] C,
    p ≠ 2 → p ∈ P → IsGaloisOverSubPadic p K → L.FG → Algebra.trdeg K L = 1 → C.Finite → (∃ x y : ProPGrothendieck.Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p}) → T p P K Ω L C
def valuationSubringsOver {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L M : IntermediateField K Ω} (h : L ≤ M) (C : Set (ValuationSubring L)) : Set (ValuationSubring M) := {W | W.comap (inclusion h : L →+* M) ∈ C}
def ActsTriviallyOnProGroup (P : Set ℕ) {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) (C : Set (ValuationSubring L)) (τ : Ω ≃+* Ω) : Prop :=
  ∀ u : ProPGrothendieck.Ge L, ∃ v w : ProPGrothendieck.Ge L, (∀ x, v.1 (τ x) = τ (u.1 x) ∧ u.1 (τ x) = τ (w.1 x)) ∧ v * u⁻¹ ∈ NuS L C P ∧ w * u⁻¹ ∈ NuS L C P
def TrivialCentraliserInfiniteImageUp : Prop := AW' fun p P K Ω _ _ _ L C => ∀ (M : IntermediateField K Ω) (h : L ≤ M) D, M.FG → valuationSubringsOver h C ⊆ D → D.Finite → (∃ x y : ProPGrothendieck.Ge M, x * y * x⁻¹ * y⁻¹ ∉ NuS M D {p}) ∧ (HasInfiniteOuterImage₂ P L C → HasInfiniteOuterImage₂ P M D) ∧
  ∀ s : Ω ≃ₐ[L] Ω, (∀ u ∈ ProPGrothendieck.Ge L, (∀ x ∈ M, u x = x) → s * u * s⁻¹ * u⁻¹ ∈ (NuS L C P).map (ProPGrothendieck.Ge L).subtype) → ActsTriviallyOnProGroup P L C s ∧ (s ∈ ProPGrothendieck.Ge L → s ∈ (NuS L C P).map (ProPGrothendieck.Ge L).subtype)
def FiniteImageActsLinearly : Prop := AW' fun _ P K Ω _ _ _ L C => ¬ HasInfiniteOuterImage₂ P L C → ∀ s : Ω ≃ₐ[K] Ω, (∃ t ∈ L, Transcendental K t ∧ s t = t) → (∀ x, s x ∈ L ↔ x ∈ L) →
  (∀ V : ValuationSubring Ω, V.comap (algebraMap L Ω) ∈ C ↔ (V.comap (s : Ω →+* Ω)).comap (algebraMap L Ω) ∈ C) → ∃ θ : Ω ≃ₐ[K] Ω, (∀ x, IsAlgebraic K x → θ x = x) ∧ ActsTriviallyOnProGroup P L C (θ.toRingEquiv * s.toRingEquiv)
def IL' : Prop := AW' fun p P K Ω _ _ _ L C => HasInfiniteOuterImage₂ P L C → ∃ (M : IntermediateField K Ω) (h : L ≤ M), M.FG ∧ (∀ s ∈ NuS L C P, ∀ x ∈ M, s.1 x = x) ∧ HasInfiniteOuterImage₂ {p} M (valuationSubringsOver h C)
def ThreePointBranchedMap : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (t a : Ω), Transcendental K t → IsAlgebraic ℤ a → ∃ x : Ω, t ∈ K⟮x⟯ ∧
  ∀ V, IsPlaceTrivialOnConstants K V → V.valuation (t * (1 - t)) = 1 → V.valuation x = 1 ∧ V.valuation (1 - x) = 1 ∧ V.valuation (x - a) = 1 ∧ ∀ s : Ω ≃ₐ[K⟮t⟯] Ω, (∀ y ∈ V, V.valuation (s y - y) < 1) → s x = x
def TrivialActionPreservesCusps : Prop := AW' fun _ P K Ω _ _ _ L C => ∀ τ : Ω ≃+* Ω, (∀ x, IsAlgebraic K (τ x) ↔ IsAlgebraic K x) → ActsTriviallyOnProGroup P L C τ → ∀ x, (∀ s ∈ NuS L C P, s.1 x = x) →
  (∀ s ∈ ProPGrothendieck.Ge L, s x = x → s (τ x) = τ x) ∧ ∀ V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap L Ω) ∈ C → (τ x ∈ V ↔ x ∈ V)
def InfiniteImageOfUnitEquation : Prop := AW' fun _ P K _ _ _ _ L C => P = Set.univ → (∃ u, IsNonconstantCoveringUnit P L C u ∧ IsNonconstantCoveringUnit P L C (1 - u)) → MissesAlgebraicNumber K → HasInfiniteOuterImage₂ P L C
def N1 : Prop := AV' fun p P u c _ i _ g => P = {p} → OneOfThreeCases u c → i → g
def NPg : Prop := AV' fun _ _ u c _ i _ g => OneOfThreeCases u c → i → g
def OfF : Prop := SubPadicGaloisFieldClass → (UB' → TrivialCentraliserInfiniteImageUp) ∧ (TrivialCentraliserInfiniteImageUp → FiniteImageActsLinearly ∧ TrivialActionPreservesCusps) ∧ (TrivialCentraliserInfiniteImageUp → FiniteImageActsLinearly → IL') ∧ (TrivialCentraliserInfiniteImageUp → FiniteImageActsLinearly → ThreePointBranchedMap → TrivialActionPreservesCusps → InfiniteImageOfUnitEquation) ∧ (TrivialCentraliserInfiniteImageUp → GroupInvariantUnderConstantChange → NUg → N1) ∧ (TrivialCentraliserInfiniteImageUp → IL' → N1 → NPg) ∧ (NPg → (N0 → NP) ∧ (N0a → NPa) ∧ (N0p → NPn)) ∧ (InfiniteImageOfUnitEquation → NP → FullGroupMapsGeometric) ∧ (TrivialCentraliserInfiniteImageUp → TrivialActionPreservesCusps → FullGroupMapsGeometric → N6)
end ProPGrothendieck.HyperbolicCurves
