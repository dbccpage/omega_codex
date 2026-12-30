import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart01

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Polynomial
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] (X : ClosedCurveField p)
def IsContinuousCharacterFixing (S : Set X.Ω) (l : X.Au → ℤ_[p]) : Prop := S.Finite ∧ (∀ s ∈ X.PointwiseFixingSubgroup S, ∀ s' ∈ X.PointwiseFixingSubgroup S, l (s * s') = l s + l s') ∧ ∀ ε > 0, ∃ T : Set X.Ω, T.Finite ∧ ∀ s ∈ X.PointwiseFixingSubgroup T, ‖l s‖ ≤ ε
def HasSameGerm (l : X.Au → ℤ_[p]) (V W : X.ValuationRings) : Prop := ∃ T : Set X.Ω, T.Finite ∧ ∀ g ∈ X.PointwiseFixingSubgroup T, ∀ s ∈ X.PointwiseFixingSubgroup T, g • V = V → s • W = W → X.res g = X.res s → l g = l s
end
def ForAllCircleCharacters (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (c : AnnulusChart X) (M : CompletedChartRing c), X.Ω → Set (Qb p) → Subgroup X.Au → Set X.ValuationRings → M.A → (X.Au → ℤ_[p]) → Prop) : Prop := ForAllCharts₂ fun p _ X c =>
  ∀ (M : CompletedChartRing c) t B J V ρ b ε (l : X.Au → ℤ_[p]), c.g = Polynomial.X → ChartRingElementCondition t B J c M V ρ b ε → IsUnramifiedContinuousRep X t B J (fun s => !![1, zC p (l s); 0, 1]) → T p X c M t B J (PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) ε l
def SecondHomologyCharacter : Prop := ForAllUnramifiedBaseExtensions fun _ _ _ Z W => ∃ l, IsContinuousCharacterFixing W.X W.S l ∧ (∀ e, Z.H2 e → l (W.π e) = 0) ∧ (Z.HoldsNearOne ⊤ fun e => l (W.π e) = 0 → Z.H2 e)
def Z0 : Prop := ForAllClosedCurveFields fun p _ X => ∀ S l t B J, IsContinuousCharacterFixing X S l → IsUnramifiedContinuousRep X t B J (fun s => !![1, zC p (l s); 0, 1]) → ∀ V ∈ X.PP t Bᶜ, cr X t 1 (fun s => zC p (l s)) V = 0
def CornerReadOnSheet : Prop := ForAllCircleCharacters fun p _ X c M t _ J U ε l => ∀ a β : M.A, ModelElementCondition c M β → (∀ s : c.G, s.1 ∈ J → ε * M.k (zC p (l s)) = ε * (s • a - a + (c.κ s : ℚ_[p]) • β)) →
  ∀ W : c.Y, W.1 ∈ U → cr X t 1 (fun s => zC p (l s)) W = 0 → M.e W β = 0
def SmallDerivativeBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (f g : (Qb p)[X]) (δ : ℝ), (∀ x, ‖x‖ < 1 → ‖f.eval x‖ = 1 ∧ ‖g.eval x‖ = 1 ∧ ‖(derivative f * g - f * derivative g).eval x‖ ≤ δ) →
  ∀ x, ‖x‖ * p ^ 2 ≤ 1 → ‖f.eval x / g.eval x - f.eval 0 / g.eval 0‖ ≤ δ * ‖x‖
def K1 : Prop := ForAllCircleCharacters fun p _ X c M _ _ J _ ε l => ∀ N : ℕ, ∃ (e : M.Aˣ) (f : X.Ω), (∀ W, ‖M.e W e‖ = 1) ∧ (∀ s : c.G, s.1 ∈ J → ε * (M.k (X.ζ N ^ (PadicInt.toZModPow N (l s)).val : Qb p) * s • e.1) = ε * e) ∧
  f ∈ (Qb p)⟮c.τ 0⟯ ∧ c.Bd f 1 ∧ c.Bd f⁻¹ 1 ∧ f ≠ 0 ∧ ‖ε * (e ^ p ^ N - M.j f)‖ * p ^ (N + 3) ≤ 1
def K2 : Prop := ForAllCharts₂ fun p _ X c => ∀ (M : CompletedChartRing c) (f : X.Ω) (D : Derivation (Qb p) X.Ω X.Ω), c.g = Polynomial.X → f ∈ (Qb p)⟮c.τ 0⟯ → c.Bd f 1 → c.Bd f⁻¹ 1 → f ≠ 0 → D (c.τ 0) = 1 →
  ∃ (r : ℕ → X.Ω) (k : X.Au → ℤ_[p]) (u : M.A), r 0 = f ∧ (∀ m, r (m + 1) ^ p = r m ∧ r m ∈ c.Rb ∧ (r m)⁻¹ ∈ c.Rb) ∧ c.τ 0 * D f / f ∈ c.Rb ∧ ModelElementCondition c M (M.j (c.τ 0 * D f / f)) ∧
    ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃ → X.Km r s (k s) ∧ M.k (zC p (k s)) = s • u - u + (c.κ s : ℚ_[p]) • M.j (c.τ 0 * D f / f)
def LevelsSplitOnDisc : Prop := ForAllCircleCharacters fun p _ X c M t B J U ε l => (∀ V ∈ X.PP t Bᶜ, cr X t 1 (fun s => zC p (l s)) V = 0) → ∀ N : ℕ, ∃ e : M.Aˣ, (∀ W, ‖M.e W e‖ = 1) ∧
  (∀ s : c.G, s.1 ∈ J → ε * (M.k (X.ζ N ^ (PadicInt.toZModPow N (l s)).val : Qb p) * s • e.1) = ε * e) ∧ ∀ W W' : c.Y, W.1 ∈ U → W'.1 ∈ U →
    ‖X.ev W (c.τ 0) - X.ev W' (c.τ 0)‖ * p ^ 8 ≤ 1 → ∃ n : ℕ, ‖M.e W e - (X.ζ N ^ n : Qb p) * M.e W' e‖ * p ^ 2 ≤ 1
def GermConstantOnDisc : Prop := ForAllClosedCurveFields fun p _ X => ∀ S l t B V ρ b, IsContinuousCharacterFixing X S l → t ∈ S → IsUnramifiedContinuousRep X t B (X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃)) (fun s => !![1, zC p (l s); 0, 1]) → IsSheetOverDisc X t B (X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃)) V ρ b →
  ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, ‖X.ev W t - X.ev V t‖ * p ^ 8 ≤ ‖ρ‖ → HasSameGerm X l V W
def LargeValuesNearSinglePole : Prop := ForAllClosedCurveFields fun p _ X => ∀ (L : IntermediateField (Qb p) X.Ω) V, L.FG → L ≠ ⊥ → IsPlaceTrivialOnConstants ℚ_[p] V → ∃ h ∈ L, (∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → (h ∉ W ↔ ∃ s ∈ X.PointwiseFixingSubgroup L, s • V = W)) ∧
  ∀ u ∈ L, u ∈ V → ∀ δ > 0, ∃ C : ℝ, ∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → (h ∈ W → C ≤ ‖X.ev W h‖) → u ∈ W ∧ ‖X.ev W u - X.ev V u‖ ≤ δ
def LC : Prop := ForAllClosedCurveFields fun p _ X => ∀ S l, IsContinuousCharacterFixing X S l → adjoin (Qb p) S ≠ ⊥ → (∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → ∀ s ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃), s • V = V → l s = 0) → ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → ∃ h ∈ adjoin (Qb p) S, ∃ C : ℝ,
  (∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → (h ∉ W ↔ ∃ s ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃), s • V = W)) ∧ ∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → (h ∈ W → C ≤ ‖X.ev W h‖) → HasSameGerm X l V W
def OfD : Prop := W0 → (FieldNaturality → CornerGermSemilinear ∧ Z0) ∧ (SystemActionOnSecondHomology → SecondHomologyCharacter) ∧ (RestrictionSmallCharts → FieldOnChart₂ → FirstAuxiliaryReduction → CornerReadOnSheet) ∧ (RestrictionSmallCharts → LevelZeroOnSheet → FX → PadicSimpsonCocycles.CircleLineUnitGenerator → K1) ∧ (DL → K2) ∧ (RestrictionSmallCharts → LevelZeroOnSheet → CornerReadOnSheet → SmallDerivativeBound → K1 → K2 → LevelsSplitOnDisc) ∧ (LevelZeroOnSheet → FX → Z0 → LevelsSplitOnDisc → GermConstantOnDisc) ∧
  (CurveGroupComparison → LargeValuesNearSinglePole) ∧ (UnramifiedCoordinateExists → RestrictionSmallCharts → GermConstantOnDisc → LargeValuesNearSinglePole → LC)
end ProPGrothendieck.SurfaceActionWeightCriterion
