import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part06

noncomputable section
namespace ProPGrothendieck.SO.G
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles Matrix
open scoped Kronecker Pointwise
section
variable {p : ℕ} [Fact p.Prime] (X : ClosedCurveField p) (t : X.Ω) (B : Set (Qb p)) {n : ℕ} (ρ : X.Au → Matrix (Fin n) (Fin n) ℤ_[p])
abbrev cx (s : X.Au) : Matrix (Fin n) (Fin n) ℂ_[p] := (ρ s).map (zC p)
def LiesOverDiscRim (w : AbsoluteValue X.Ω ℝ) : Prop := IsNonarchimedean w ∧ (∀ a, w (X.c a) = ‖a‖) ∧ ∃ z r : Qb p, r ≠ 0 ∧ ∀ a, w (t - X.c a) = max ‖r‖ ‖a - z‖
def AbsoluteValueInertiaSet (w : AbsoluteValue X.Ω ℝ) : Set X.Au := {s | ∀ a, w a ≤ 1 → w (s a - a) < 1}
def Z0 : Prop := ∀ V ∈ X.PP t Bᶜ, th X t (cx X ρ) V = 0
end
def ForallFamilyRepresentations (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p), X.Ω → Set (Qb p) → Set X.Ω → ∀ n, (X.Au → Matrix (Fin n) (Fin n) ℤ_[p]) → Prop) : Prop :=
  SenTheoryCharts.ForAllClosedCurveFields fun p _ X => ∀ t B S n ρ, Transcendental (Qb p) t → Set.Finite B → t ∈ S → X.IsFixingGroupRep S ρ → X.IsUnramifiedAtPlaces S ρ t (X.PP t Bᶜ) → T p X t B S n ρ
def PairAtPoint : Prop := ForallFamilyRepresentations fun _ _ X t B _ _ ρ => ∀ V ∈ X.PP t Bᶜ, ∀ Θ, X.IsSenOperatorAt ρ V Θ → Θ * th X t (cx X ρ) V = th X t (cx X ρ) V * Θ + th X t (cx X ρ) V
def FieldIndependentFormsConstant : Prop := ForallFamilyRepresentations fun p _ X t B _ n ρ => ∀ Φ : MvPolynomial (Fin n × Fin n) ℂ_[p], (∀ V ∈ X.PP t Bᶜ, ∀ Θ (β : ℂ_[p]), X.IsSenOperatorAt ρ V Θ → Φ.eval (fun i => (Θ + β • th X t (cx X ρ) V) i.1 i.2) = Φ.eval fun i => Θ i.1 i.2) →
  ∀ V ∈ X.PP t Bᶜ, ∀ W ∈ X.PP t Bᶜ, ∀ Θ Ξ, X.IsSenOperatorAt ρ V Θ → X.IsSenOperatorAt ρ W Ξ → Φ.eval (fun i => Θ i.1 i.2) = Φ.eval fun i => Ξ i.1 i.2
def InertiaProductsStatement : Prop := SenTheoryCharts.ForAllClosedCurveFields fun p _ X => ∀ t B J n m (ρ : _ → Matrix (Fin n) (Fin n) ℂ_[p]) (ρ' : _ → Matrix (Fin m) (Fin m) ℂ_[p]), IsUnramifiedContinuousRep X t B J ρ → IsUnramifiedContinuousRep X t B J ρ' → ∀ V ∈ X.PP t Bᶜ,
  th X t (fun s => reindex finProdFinEquiv finProdFinEquiv (ρ s ⊗ₖ ρ' s)) V = reindex finProdFinEquiv finProdFinEquiv (th X t ρ V ⊗ₖ (1 : Matrix _ _ ℂ_[p]) + (1 : Matrix _ _ ℂ_[p]) ⊗ₖ th X t ρ' V)
def InertiaActsAlikeAtAllPoints : Prop := ForallFamilyRepresentations fun p _ X t B S _ ρ => Z0 X t B ρ → ∀ V ∈ X.PP t Bᶜ, ∃ T ⊇ S, T.Finite ∧ X.IsUnramifiedAtPlaces T ρ t (X.PP t Bᶜ) ∧ ∀ s' ∈ X.PointwiseFixingSubgroup T, s' • V = V → (∀ c : Qb p, ‖c‖ ≤ 1 → ‖X.res s' c - c‖ < 1) →
  (∀ g ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃), Commute (ρ g) (ρ s')) ∧ (∀ i j, (p : ℤ_[p]) ∣ (ρ s' - 1) i j) ∧ ∀ W ∈ X.PP t Bᶜ, ∀ s ∈ X.PointwiseFixingSubgroup T, s • W = W → X.res s = X.res s' → ρ s = ρ s'
def ForallAbsoluteValueData (R : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p), X.Ω → Set (Qb p) → AbsoluteValue X.Ω ℝ → Set X.Ω → Subgroup X.Au → Prop) : Prop := SenTheoryCharts.ForAllClosedCurveFields fun p _ X => ∀ t (B : Set (Qb p)) w (T : Set X.Ω) (N : Subgroup X.Au), B.Finite → LiesOverDiscRim X t w → T.Finite → t ∈ T →
  N ≤ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) → (∀ g ∈ X.PointwiseFixingSubgroup T, ∀ s ∈ N, g * s * g⁻¹ ∈ N) → (∀ s ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), s ∉ N → ∃ U : Subgroup X.Au, N ≤ U ∧ s ∉ U ∧ IsOpen (U : Set X.Au) ∧ ∃ e, ∀ g ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), g ^ p ^ e ∈ U) →
  (∀ V ∈ X.PP t Bᶜ, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s ∈ N) → R p X t B w T N
def SplitTowerUnramifiedAtRim : Prop := ForallAbsoluteValueData fun p _ X t B w T N => ∀ M : Subgroup X.Au, M ⊓ X.PointwiseFixingSubgroup X.ConstantField₃ = N → (∀ V ∈ X.PP t Bᶜ, ∀ s ∈ X.PointwiseFixingSubgroup T, s • V = V → (∀ c : Qb p, ‖c‖ ≤ 1 → ‖X.res s c - c‖ < 1) → s ∈ M) → AbsoluteValueInertiaSet X w ∩ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) ⊆ N
def D0 : Prop := SenTheoryCharts.ForAllClosedCurveFields fun p _ X => ∀ t w (T F : Set X.Ω) L, LiesOverDiscRim X t w → T.Finite → t ∈ T → L = IntermediateField.adjoin (Qb p) T → F.Finite → F ⊆ L →
  (∀ g ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), ∀ a ∈ T, g a ∈ T) → ∃ D s W, CurveTowers.F.IsSmoothWithCoordinate w D L s ∧ CurveTowers.T.L.IsDiscParameter₂ w D L W s ∧ ∀ f ∈ F, ∀ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W V → f ∈ V ∧ ‖X.ev V f‖ = w f
def UnramifiedTowerSplitsOverDisc : Prop := ForallAbsoluteValueData fun p _ X t B w T N => AbsoluteValueInertiaSet X w ∩ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) ⊆ N → ∀ D s W (L : IntermediateField (Qb p) X.Ω), CurveTowers.F.IsSmoothWithCoordinate w D (IntermediateField.adjoin (Qb p) T) s → CurveTowers.T.L.IsDiscParameter₂ w D (IntermediateField.adjoin (Qb p) T) W s →
  (∀ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W V → V ∈ X.PP t Bᶜ) → (∀ a, a ∈ L ↔ ∀ g ∈ N, g a = a) → ∃ W', CurveTowers.T.L.IsDiscParameter₂ w D L W' s ∧ W.A ≤ W'.A ∧ ∀ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W' V → ∃ U : Set X.Ω, U.Finite ∧ ∀ g ∈ X.PointwiseFixingSubgroup U, g • V = V →
    (∀ c : Qb p, ‖c‖ ≤ 1 → ‖X.res g c - c‖ < 1) → ∃ h ∈ N, h * g ∈ AbsoluteValueInertiaSet X w
def RimInertiaCoversOpen : Prop := SenTheoryCharts.ForAllClosedCurveFields fun p _ X => ∀ t w (T : Set X.Ω), LiesOverDiscRim X t w → T.Finite → ∃ U : Set (Qb p), U.Finite ∧ ∀ σ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p, (∀ c ∈ U, σ c = c) → (∀ c : Qb p, ‖c‖ ≤ 1 → ‖σ c - c‖ < 1) → ∃ s ∈ AbsoluteValueInertiaSet X w ∩ X.PointwiseFixingSubgroup T, X.res s = σ
def U1 : Prop := ForallFamilyRepresentations fun _ _ X t B S _ ρ => (∀ w, LiesOverDiscRim X t w → (ρ '' (AbsoluteValueInertiaSet X w ∩ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃))).Finite) → Z0 X t B ρ
def U2 : Prop := ForallFamilyRepresentations fun _ _ X t B _ _ ρ => Z0 X t B ρ → ∀ w, LiesOverDiscRim X t w → ∀ V ∈ X.PP t Bᶜ, ∃ T : Set X.Ω, T.Finite ∧ ∀ s ∈ AbsoluteValueInertiaSet X w ∩ X.PointwiseFixingSubgroup T, ∀ s' ∈ X.PointwiseFixingSubgroup T, s' • V = V → X.res s' = X.res s → ρ s = ρ s'
def OfG : Prop := (FieldIndependentFormsConstant → InertiaActsAlikeAtAllPoints) ∧ (D0 → UnramifiedTowerSplitsOverDisc → SplitTowerUnramifiedAtRim ∧ U1 ∧ (InertiaActsAlikeAtAllPoints → SplitTowerUnramifiedAtRim → U2))
end ProPGrothendieck.SO.G
