import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SubPadicFibres
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoveringInertiaStatements

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFalseCase
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
def HasLocallyActedCurve {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (ρ : RingAut k → MulAut Y.Q → Prop) : Prop :=
  ∃ (T : BranchedGaloisCover k Y.Q) (B : Finset T.KK) (C : Finset k), T.IsFreeOnPlacesWithGenus Y.g ∧ adjoin k B = fx k T.af ⊤ ∧ ∀ s κ, ρ s κ → (∀ z ∈ C, s z = z) → ∃ τ, T.LiesOverWithActionFixing s τ κ B
def Up {k Ω G : Type} [Field k] [Field Ω] [Algebra k Ω] {d : ℕ} {t : Fin d → Ω} (x : RationalPoints₂ k t) (ρ : RingAut k → G → Prop) (s : RingAut Ω) (κ : G) : Prop :=
  ∃ σ, ρ σ κ ∧ (∀ a, s (algebraMap k Ω a) = algebraMap k Ω (σ a)) ∧ (∀ i, s (t i) = t i) ∧ MovesPointTo₃ s σ x x
def ForAllClosedFieldTuples (d : ℕ) (T : ∀ (k Ω : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω], (Fin d → Ω) → Prop) : Prop :=
  ∀ (k Ω : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω] (t : Fin d → Ω), IsTranscendenceBasis k t → T k Ω t
def DK : Prop := ForAllClosedFieldTuples 1 fun k Ω _ _ _ _ _ _ _ _ => ∀ (O : ValuationSubring Ω) (π : Ω → k) (C : Finset Ω), NodalCurveReduction.IsResidueMap₂ O π → (∀ a, algebraMap k Ω a ∈ O ∧ π (algebraMap k Ω a) = a) →
  ∃ (s : RingAut Ω) (ν : Ω → ℚ), CurveFamilyReduction.IsInertiaGenerator O s ν ∧ (∀ a, s (algebraMap k Ω a) = algebraMap k Ω a) ∧ ∀ z ∈ C, s z = z
def PointFactorisation : Prop := ∀ d, ForAllClosedFieldTuples (d + 1) fun k Ω _ _ _ _ _ _ _ t => ∀ x : RationalPoints₂ k t, ∃ (L : IntermediateField k Ω) (u : Fin d → L) (y : RationalPoints₂ L ![t 0]) (z : RationalPoints₂ k u), IsAlgClosed L ∧ (∀ i, (u i).1 = t i.succ) ∧
  IsTranscendenceBasis k u ∧ IsTranscendenceBasis L ![t 0] ∧ ∀ a : CoordinateIntegralClosure k t, ∃ (b : CoordinateIntegralClosure L ![t 0]) (c : CoordinateIntegralClosure k u), b.1 = a.1 ∧ c.1 = y b ∧ x a = z c
def GoodReductionAtPoint (d : ℕ) : Prop := ForAllClosedFieldTuples d fun k Ω _ _ _ _ _ _ _ t => ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (x : RationalPoints₂ k t) (ρ : RingAut k → MulAut Y.Q → Prop), ρ 1 1 → HasLocallyActedCurve Y Ω (Up x ρ) → HasLocallyActedCurve Y k ρ
def CurveFromTower : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (K k : Type) [Field K] [Field k] [CharZero k] [IsAlgClosed k] [Algebra K k] [Algebra.IsAlgebraic K k] (ρ : RingAut k → MulAut Y.Q → Prop), Nonempty (k →+* Qb p) →
  HasLocallyActedCurve Y k ρ → ∃ F : IntermediateField K k, FiniteDimensional K F ∧ SurfaceActionLimitTower.IsCompleteCurveOuterAction p fun (σ : k ≃ₐ[F] k) c => ∃ κ : MulAut Y.Q, c = κ ∧ ρ σ.toRingEquiv κ
def OfF : Prop := (DK → GoodReductionAtPoint 1) ∧ (PointFactorisation → GoodReductionAtPoint 0 → GoodReductionAtPoint 1 → ∀ d, GoodReductionAtPoint d) ∧ (OpenSubgroupCriterionThirdCase.CurveModelExists → CurveFromTower) ∧ ((∀ d, GoodReductionAtPoint d) → CurveFromTower → SurfaceActionLimitTower.SubPadicCurveFibres)
end ProPGrothendieck.OpenSubgroupCriterionFalseCase
