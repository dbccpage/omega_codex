import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CurveGroupAndCusps

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
abbrev RatModInt₂ : Type := AddCircle (1 : ℚ)
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
def cj (M : Type) [AddCommGroup M] (g : X.Au) : Module.End ℤ (X.Au → M) := LinearMap.funLeft ℤ M fun s => g⁻¹ * s * g
variable (X) in
structure SheetVertexData where
  (t b y : X.Ω)
  V : X.ValuationRings
  ρ : Qb p
variable (A U : CurveWithCusps X) (v : SheetVertexData X) {N : ℕ} (χ : X.Au → ZMod N) (r : Qb p → PrimeFieldAlgClosure p)
def SheetVertexData.P : Set X.ValuationRings := PadicSimpsonCocycles.SheetPlacesOverDisc X v.t v.V v.ρ v.b
def SheetVertexData.S (W : X.ValuationRings) : Qb p := (X.ev W v.t - X.ev v.V v.t) / v.ρ
def IsArtinSchreierVertex : Prop := Transcendental (Qb p) v.t ∧ A.J ≤ X.PointwiseFixingSubgroup {v.t} ∧ PadicSimpsonCocycles.IsSheetOverDisc X v.t ∅ {s ∈ A.J | p • χ s = 0} v.V v.ρ v.b ∧ (∀ W ∈ v.P, W ∉ A.C ∧ v.y ∈ W ∧ ‖X.ev W v.y ^ p - X.ev W v.y - v.S W ^ 2‖ < 1) ∧
  (∃ s ∈ A.J, p • χ s = 0 ∧ χ s ≠ 0) ∧ ∀ s ∈ A.J, p • χ s = 0 → (χ s = 0 → s v.y = v.y) ∧ (χ s ≠ 0 → ∃ j : ℕ, ¬ p ∣ j ∧ ∀ W ∈ v.P, ‖X.ev (s • W) v.y - X.ev W v.y - j‖ < 1)
def SheetVertexData.ShiftsReductionBy (g : X.Au) (j : ℕ) : Prop := g • v.P = v.P ∧ ∀ W ∈ v.P, ‖v.S (g • W) - v.S W‖ < 1 ∧ ‖X.ev (g • W) v.y - X.ev W v.y - j‖ < 1
def IsDivisorReduction₃ (w : X.Ω) (E : QuadraticArtinSchreierPoint p →₀ ℤ) : Prop := ∃ (k : ℕ) (W : Fin k → X.ValuationRings) (n : Fin k → ℤ) (x : Fin k → QuadraticArtinSchreierPoint p), E = ∑ i, Finsupp.single (x i) (n i) ∧ (∀ i, W i ∈ v.P ∧ (x i).1 = (r (v.S (W i)), r (X.ev (W i) v.y)) ∧
  (W i).valuation w = (W i).valuation (v.t - X.c (X.ev (W i) v.t)) ^ n i ∧ ∀ j, ∀ s ∈ U.J, s • W i = W j → i = j) ∧ ∀ W' ∈ v.P, W'.valuation w = 1 ∨ ∃ i, ∃ s ∈ U.J, s • W i = W'
def IsReducedClassOfCharacter (ξ : AddChar RatModInt₂ (Qb p)) (h : X.Au → RatModInt₂) (c : DivisorClassGroup₂ p) : Prop := ∃ w E, w ≠ 0 ∧ (∀ s ∈ U.J, s w = X.c (ξ (h s)) * w) ∧ IsDivisorReduction₃ U v r w E ∧ c = E
def IsPrimaryTorsionCharacter (q : ℕ) (h : X.Au → RatModInt₂) : Prop := U.IsHomExtendedByZero (pure 0) h ∧ ∃ k, q ^ k • h = 0
def IsFaithfulTorsionCharacter (q N : ℕ) (o : X.Au) (h : X.Au → RatModInt₂) : Prop := IsPrimaryTorsionCharacter U q h ∧ aeval (cj RatModInt₂ o) (cyclotomic N ℤ) h = 0
def KillsFaithfulPart (q N : ℕ) (o g : X.Au) {k : ℕ} (u : Fin k → X.Au) : Prop := ∀ h, IsFaithfulTorsionCharacter U q N o h → (List.ofFn fun j => cj RatModInt₂ g - cj RatModInt₂ (u j)).prod h = 0
def IsInertiaFixingCharacter (g : X.Au) : Prop := A.NormalisesGroupAndCusps g ∧ X.res g ∈ padicInertiaSubgroup p ∧ cj (ZMod N) g χ = χ
end
def AV (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (_ _ : CurveWithCusps X) (_ n : ℕ), (X.Au → ZMod (n * p)) → X.Au → ∀ k, (Fin k → SheetVertexData X) → Prop) : Prop := ForallCurvesWithCusps fun p _ X A => ∀ U q n χ o k (v : Fin k → SheetVertexData X), A.C.Nonempty → q.Prime → ¬ q ∣ n * p →
  A.IsHomExtendedByZero (pure 0) χ → A.IsCoveringWithSameCusps U → (∀ s, s ∈ U.J ↔ s ∈ A.J ∧ χ s = 0) → o ∈ A.J → χ o = 1 → (∀ i, IsArtinSchreierVertex A (v i) χ ∧ ∀ j, ∀ s ∈ A.J, ∀ W ∈ (v i).P, s • W ∈ (v j).P → i = j) → T p X A U q n χ o k v
def ForallSubgroupsAndVertexData (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p), Subgroup X.Au → SheetVertexData X → Prop) : Prop := ForAllClosedCurveFields fun p _ X => ∀ (H : Subgroup X.Au) (v : SheetVertexData X), Transcendental (Qb p) v.t → H ≤ X.PointwiseFixingSubgroup (insert v.t X.ConstantField₃) → AutomorphismCondition X (· ∈ H) → PadicSimpsonCocycles.IsSheetOverDisc X v.t ∅ H v.V v.ρ v.b →
  (∀ s ∈ H, s v.y = v.y) → T p X H v
def LevelsRanksParameters : Prop := ForallCurvesWithCusps fun p _ X A => (∀ H, A.IsCoveringGroup H → ∃ A₁, A.IsCoveringWithSameCusps A₁ ∧ A₁.J = H) ∧ (∀ A₁, A.IsCoveringWithSameCusps A₁ → A₁.K = A.K ∧ (A.IsHyperbolic₂ → A₁.IsHyperbolic₂) ∧ (A.C4 → A₁.C4) ∧ A₁.J.relIndex A.J ≠ 0 ∧ ∀ H, A₁.IsCoveringGroup H ↔ A.IsCoveringGroup H ∧ H ≤ A₁.J) ∧ HyperbolicCurves.HoldsNearIdentity₃ X A.NormalisesGroupAndCusps ∧
  (∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → (∃ t ρ b, A.IsDiscSheet₂ t V ρ b) ∧ HyperbolicCurves.HoldsNearIdentity₃ X fun g => ∃ s ∈ A.J, (s * g) • V = V) ∧ (A.IsHyperbolic₂ → A.C.Nonempty → ∃ A₁, A.IsCoveringWithSameCusps A₁ ∧ A₁.C4)
def EulerRankExistsUnique : Prop := ForallCurvesWithCusps fun _ _ X A => A.C.Nonempty → (A.K ≠ A.J → ∃! r, A.HasEulerRank r) ∧ ∀ (A₁ : CurveWithCusps X) V, A₁.J = A.J → V ∉ A.C → (∀ W, W ∈ A₁.C ↔ W ∈ A.C ∨ ∃ s ∈ A.J, s • V = W) → (∀ r, A.HasEulerRank r ↔ A₁.HasEulerRank (r + 1)) ∧
  ∀ (q : ℕ) [Fact q.Prime], ∃ l, A₁.IsPadicClass q l ∧ ∃ s ∈ A.J, s • V = V ∧ l s = 1
def SheetFunctionsSeriesZerosUnits : Prop := ForallSubgroupsAndVertexData fun p _ X _ v => ∀ M : ℝ, (∀ W ∈ v.P, v.y ∈ W ∧ ‖X.ev W v.y‖ ≤ M) → ∃! a : ℕ → ℂ_[p], (∀ k, ‖a k‖ ≤ M) ∧ Tendsto a atTop (𝓝 0) ∧ ∀ W ∈ v.P, (X.ev W v.y : ℂ_[p]) = ser a (v.S W)
def SheetWeierstrassFactorization : Prop := ForallSubgroupsAndVertexData fun p _ X H v => (v.y ≠ 0 → ∃ (c : Qb p) (n : Qb p →₀ ℤ) (u : X.Ω), v.y = X.c c * n.prod (fun a k => (v.t - X.c a) ^ k) * u ∧ (∀ a ∈ n.support, ‖a - X.ev v.V v.t‖ ≤ ‖v.ρ‖) ∧ ∀ W ∈ v.P, u ∈ W ∧ ‖X.ev W u - 1‖ < 1 ∧ ‖X.ev W u - 1‖ ≤ ‖v.S W‖) ∧
  (∀ ρ b, ‖ρ‖ ≤ ‖v.ρ‖ → PadicSimpsonCocycles.IsSheetOverDisc X v.t ∅ H v.V ρ b → PadicSimpsonCocycles.SheetPlacesOverDisc X v.t v.V ρ b ⊆ v.P) ∧ ∀ H' ≤ H, AutomorphismCondition X (· ∈ H') → (∀ s ∈ H, s • v.V = v.V → s ∈ H') → ∃ ρ b, PadicSimpsonCocycles.IsSheetOverDisc X v.t ∅ H' v.V ρ b
def S2 : Prop := AV fun p _ X _ U _ _ _ _ _ v => ∀ r i, IsResidueReductionMap p r → (∀ w E, w ≠ 0 → (∀ s ∈ U.J, s w = w) → IsDivisorReduction₃ U (v i) r w E → E ∈ PrincipalDivisors₃ p) ∧ ∀ x : QuadraticArtinSchreierPoint p, ∃ W ∈ (v i).P, x.1 = (r ((v i).S W), r (X.ev W (v i).y))
def S4 : Prop := AV fun p _ _ A U q _ χ _ _ v => ∀ r (ξ : AddChar RatModInt₂ (Qb p)) i h, IsResidueReductionMap p r → Function.Injective ξ → IsPrimaryTorsionCharacter U q h → (∃! c, IsReducedClassOfCharacter U (v i) r ξ h c) ∧ ∀ c, IsReducedClassOfCharacter U (v i) r ξ h c → (∀ h' c', IsPrimaryTorsionCharacter U q h' → IsReducedClassOfCharacter U (v i) r ξ h' c' → IsReducedClassOfCharacter U (v i) r ξ (h + h') (c + c')) ∧
  ∀ g j τ, IsInertiaFixingCharacter A χ g → (v i).ShiftsReductionBy g j → InducesDivisorClassMap (fun x => (x.1, x.2 + 1)) τ → IsReducedClassOfCharacter U (v i) r ξ (cj RatModInt₂ g h) ((τ ^ j) c)
def S3 : Prop := AV fun p _ _ _ U q n _ o k v => ∀ r (ξ : AddChar RatModInt₂ (Qb p)) (c : Fin k → Fin n → DivisorClassGroup₂ p) e, IsResidueReductionMap p r → Function.Injective ξ → q ^ e • c = 0 → ∃ h, IsPrimaryTorsionCharacter U q h ∧ ∀ i a, IsReducedClassOfCharacter U (v i) r ξ (cj RatModInt₂ (o ^ a.1) h) (c i a)
def S5 : Prop := AV fun p _ _ A U q n _ o k v => ∀ r (ξ : AddChar RatModInt₂ (Qb p)), IsResidueReductionMap p r → Function.Injective ξ → (∀ h, IsFaithfulTorsionCharacter U q (n * p) o h → ∃ h', IsFaithfulTorsionCharacter U q (n * p) o h' ∧ q • h' = h) ∧ (A.HasEulerRank k → {h | IsFaithfulTorsionCharacter U q (n * p) o h ∧ ∀ i (a : ℕ), IsReducedClassOfCharacter U (v i) r ξ (cj RatModInt₂ (o ^ a) h) 0}.Finite)
def InertiaFixingCharacterAction : Prop := AV fun p _ X A U q n χ o k v => A.HasEulerRank k → ∀ g (u : Fin k → X.Au), IsInertiaFixingCharacter A χ g → (∀ i, u i ∈ A.J ∧ (v i).ShiftsReductionBy ((u i)⁻¹ * g) 0) → KillsFaithfulPart U q (n * p) o g u
def InertiaActionOnFaithfulPart : Prop := AV fun p _ X A U q n χ o _ v => ∀ g i k' (u' : Fin k' → X.Au), ∀ u ∈ A.J, IsInertiaFixingCharacter A χ g → (v i).ShiftsReductionBy (u⁻¹ * g) 0 → (∀ j, u' j ∈ A.J) → KillsFaithfulPart U q (n * p) o g u' → ∃ j, χ u = χ (u' j)
def M3 : Prop := AV fun p _ X A U q n χ o k _ => ∀ A₀ : CurveWithCusps X, A₀.J = A.J → A₀.C ⊆ A.C → A₀.C.Nonempty → A₀.IsHomExtendedByZero (pure 0) χ → A₀.HasEulerRank k → HyperbolicCurves.HoldsNearIdentity₃ X fun g => X.res g ∈ padicInertiaSubgroup p → ∀ h, IsFaithfulTorsionCharacter U q (n * p) o h → cj RatModInt₂ g h = h
def OfB : Prop := LevelsRanksParameters ∧ SheetFunctionsSeriesZerosUnits ∧ (LevelsRanksParameters → EulerRankExistsUnique) ∧ (SheetFunctionsSeriesZerosUnits → SheetWeierstrassFactorization) ∧ (LevelsRanksParameters → EulerRankExistsUnique → SheetFunctionsSeriesZerosUnits → SheetWeierstrassFactorization → WildInertiaAndTameGroup → A0 → S2 ∧ (S2 → S4 ∧ (F1 → A1 → S3)) ∧ (S3 → S4 → F3 → (F2 → F4 → A3 → S5) ∧ (F4 → A3 → InertiaActionOnFaithfulPart) ∧ (S5 → InertiaFixingCharacterAction ∧ M3)))
end ProPGrothendieck.CurvesOverTowers
