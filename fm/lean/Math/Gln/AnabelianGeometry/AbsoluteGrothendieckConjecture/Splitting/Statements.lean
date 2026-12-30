import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Defs

namespace AbsoluteGrothendieck.WeightTowerSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Fact_Cut : Prop := ∀ h : ℕ, UniqueFactorizationMonoid (padicIntMvPowerSeries p h)
def Cnt_Cut : Prop := ∀ (h : ℕ) (ι : Type) [Fintype ι] (f : ι → padicIntMvPowerSeries p h), 2 ≤ h →
    (∀ π : padicIntMvPowerSeries p h, Prime π → ∃ i, ¬ π ∣ f i) → ∃ c : ℕ, ∀ k : ℕ,
      Set.ncard {ζ | ζ ∈ Lev p h k ∧ ∀ i, ev p ζ (f i) = 0} * p ^ (2 * k) ≤ c * p ^ (k * h)
def GroupBasisCoefficientBound : Prop := ∀ h : ℕ, ∃ c : ℝ, ∀ (k : ℕ) (f : padicComplexPowerSeries p h) (K : ℝ), f ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) →
    (∀ r ∈ admissibleNormRadii ℂ_[p] p, f ∈ tateAlgebraEqualRadius ℂ_[p] h r) → polyradiusGaussNorm (fun _ : Fin h => torsionPointRadius p k) f ≤ K →
    ∃ x : (Fin h → ZMod (p ^ k)) → ℂ_[p], (∀ y, ‖x y‖ ≤ c * K) ∧
      ∀ ζ ∈ Lev p h k, evA p ζ f = ∑ᶠ y, x y * ∏ i, ζ i ^ (y i).val
def Van_Cut : Prop := ∀ (h : ℕ) (N : Matrix (Fin h) (Fin h) ℂ_[p]) (g : padicIntMvPowerSeries p h) (a : padicComplexPowerSeries p h),
    (∃ (c : Fin h → Fin h → ℂ_[p]) (w : Fin h → ℕ), LinearIndependent ℂ_[p] c ∧
      ∀ l, N *ᵥ c l = (w l : ℂ_[p]) • c l) → g ≠ 0 → LogarithmicVectorField p N (zA p g) = a * zA p g →
    (∀ r ∈ admissibleNormRadii ℂ_[p] p, a ∈ tateAlgebraEqualRadius ℂ_[p] h r) →
    (∃ (n1 : ℕ) (c' : ℝ), ∀ k, n1 ≤ k → polyradiusGaussNorm (fun _ : Fin h => torsionPointRadius p k) a ≤ (p : ℝ) ^ ((k : ℝ) + c')) →
    (∃ c : ℕ, ∀ k : ℕ, Set.ncard {ζ | ζ ∈ Lev p h k ∧ ¬ ∃ γ : ℤ, γ ≤ 0 ∧ evA p ζ a = γ} * p ^ (2 * k) ≤
      c * p ^ (k * h)) → ∀ ζ, Tor p ζ → evA p ζ a = 0
def Lnk_Cut : Prop := ∀ (h : ℕ) (act : OpenInertiaAction p h) (N : Matrix (Fin h) (Fin h) ℂ_[p]) (g : padicIntMvPowerSeries p h)
    (u : padicInertiaSubgroup p → padicIntMvPowerSeries p h), OpenSubgroupModule.Lat p act N → g ≠ 0 →
    (∀ σ ∈ act.G, openActionSubst p act σ g = u σ * g) → ∃ a : padicComplexPowerSeries p h, LogarithmicVectorField p N (zA p g) = a * zA p g ∧
      (∀ r ∈ admissibleNormRadii ℂ_[p] p, a ∈ tateAlgebraEqualRadius ℂ_[p] h r) ∧
      (∃ (n1 : ℕ) (c' : ℝ), ∀ k, n1 ≤ k → polyradiusGaussNorm (fun _ : Fin h => torsionPointRadius p k) a ≤ (p : ℝ) ^ ((k : ℝ) + c')) ∧
      (∀ ζ, Tor p ζ → ∀ γ : ℤ, WtU p u ζ γ → evA p ζ a = γ) ∧
      ((∀ ζ, Tor p ζ → evA p ζ a = 0) → ∃ H : Subgroup (padicInertiaSubgroup p), H ≤ act.G ∧ DeterminantFactorization.Act p H (openActionMatrixEntry p act) ∧
        DeterminantFactorization.IsOneUnitMulCocycle p H (openActionMatrixEntry p act) u ∧ DeterminantFactorization.HasCharacterSenWeights p u 0)
def Cob_Cut : Prop := p ≠ 2 → ∀ (h : ℕ) (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (u : padicInertiaSubgroup p → padicIntMvPowerSeries p h), DeterminantFactorization.Act p H a → DeterminantFactorization.IsOneUnitMulCocycle p H a u → DeterminantFactorization.HasCharacterSenWeights p u 0 →
    (∀ (H' : Subgroup (padicInertiaSubgroup p)) (y : Fin h → ℤ_[p]), IsOpen (H' : Set (padicInertiaSubgroup p)) → H' ≤ H →
      (∀ σ ∈ H', y ᵥ* a σ = y) → y = 0) →
    ∃ f : padicIntMvPowerSeries p h, IsUnit f ∧ ∀ σ ∈ H, u σ * f = DeterminantFactorization.grp p (DeterminantFactorization.lin p (u σ)) * DeterminantFactorization.push p (a σ) f
def Mea_Cut : Prop := p ≠ 2 → ∀ (h : ℕ) (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (κ : padicInertiaSubgroup p → Fin h → ℤ_[p]) (f : padicIntMvPowerSeries p h), DeterminantFactorization.Act p H a → (∀ i, ContinuousOn (fun σ => κ σ i) H) →
    f ≠ 0 → (∀ σ ∈ H, DeterminantFactorization.push p (a σ) f = DeterminantFactorization.grp p (κ σ) * f) →
    (∀ (H' : Subgroup (padicInertiaSubgroup p)) (y : Fin h → ℤ_[p]), IsOpen (H' : Set (padicInertiaSubgroup p)) → H' ≤ H →
      (∀ σ ∈ H', y ᵥ* a σ = y) → y = 0) →
    ∃ (c : ℤ_[p]) (y : Fin h → ℤ_[p]), f = MvPowerSeries.C c * DeterminantFactorization.grp p y

def Kos_Cut : Prop := ∀ A : ChainFormData p, A.Ok → 3 ≤ A.h →
    (∀ π : padicIntMvPowerSeries p A.h, Prime π → ∃ i, ¬ π ∣ A.ρ i) ∧
    (∀ x : A.P, (∀ i j, A.ρ i * x j = A.ρ j * x i) → A.Nil x) ∧
    (∀ x : A.P, (∀ w, A.d w = 0 → A.b x w = 0) → A.Nil x) ∧
    ∀ w : Fin A.R → Fin A.R → padicIntMvPowerSeries p A.h, (∀ i j, w i j = -w j i) →
      (∀ i j l, A.ρ i * w j l - A.ρ j * w i l + A.ρ l * w i j = 0) →
      ∃ z : A.P, ∀ i j, w i j = A.ρ i * z j - A.ρ j * z i
def Gen_Cut : Prop := ∀ A : ChainFormData p, A.Ok → (∀ ζ, Tor p ζ → A.kz ζ ≤ A.kg) ∧ ∃ c : ℕ, ∀ k : ℕ,
    Set.ncard {ζ | ζ ∈ Lev p A.h k ∧ (A.kz ζ ≠ A.kg ∨
      Module.finrank ℂ_[p] (A.SpanOfValuesAt ζ) ≠ Module.finrank (padicIntMvPowerSeries p A.h) A.J)} * p ^ k ≤ c * p ^ (k * A.h)
def Pt_Cut : Prop := ∀ (A : ChainFormData p) (act : OpenInertiaAction p A.h) (U : padicInertiaSubgroup p → Matrix (Fin A.R) (Fin A.R) (padicIntMvPowerSeries p A.h))
    (N : Matrix (Fin A.h) (Fin A.h) ℂ_[p]) (T : Matrix (Fin A.R) (Fin A.R) (padicComplexPowerSeries p A.h)), A.Ok → A.Act0 act U N T →
    (∀ ζ, Tor p ζ → ∀ (k k' : ℤ) (x x' v : Fin A.R → ℂ_[p]), A.EigR act U ζ k x → A.EigR act U ζ⁻¹ k' x' →
      k + k' ≠ 1 → A.B.map (ev p ζ) *ᵥ v = x' → x ⬝ᵥ v = 0) ∧
    (∀ ζ, Tor p ζ → ∀ (k : ℤ) (x z : Fin A.R → ℂ_[p]), A.EigR act U ζ k x → A.dz ζ ⬝ᵥ z = 0 →
      x ⬝ᵥ (T.map (evA p ζ) *ᵥ z) = k * (x ⬝ᵥ z)) ∧
    (∀ r, ∑ l, T l r * zA p (th p (A.δ l) - 1) = LogarithmicVectorField p N (zA p (th p (A.δ r) - 1))) ∧
    ((∀ (w : ℤ) (c : Fin A.h → ℂ_[p]), WtF p act w c → c ≠ 0 → 1 ≤ w) →
      OpenSubgroupModule.SenOperatorOnVectors p N T (fun r => zA p (A.ρ r)) = fun r => zA p (A.ρ r))
def R1_Cut : Prop := ∀ (A : ChainFormData p) (act : OpenInertiaAction p A.h) (U : padicInertiaSubgroup p → Matrix (Fin A.R) (Fin A.R) (padicIntMvPowerSeries p A.h))
    (N : Matrix (Fin A.h) (Fin A.h) ℂ_[p]) (T : Matrix (Fin A.R) (Fin A.R) (padicComplexPowerSeries p A.h)) (s : ℤ → ℕ),
    A.Gal act U N T s → A.Plus act →
    ∃ (g : padicIntMvPowerSeries p A.h) (m : Fin A.h → A.P), MvPowerSeries.constantCoeff g ≠ 0 ∧ (∀ l, m l ∈ A.J) ∧
      g • A.ρ = ∑ l, (MvPowerSeries.X l : padicIntMvPowerSeries p A.h) • m l
def R_Cut : Prop := ∀ (A : ChainFormData p) (act : OpenInertiaAction p A.h) (U : padicInertiaSubgroup p → Matrix (Fin A.R) (Fin A.R) (padicIntMvPowerSeries p A.h))
    (N : Matrix (Fin A.h) (Fin A.h) ℂ_[p]) (T : Matrix (Fin A.R) (Fin A.R) (padicComplexPowerSeries p A.h)) (s : ℤ → ℕ),
    A.Gal act U N T s → A.Plus act →
    A.h + (Set.ncard {k | s k ≠ 0} + 2) * A.kz 1 ≤ (Set.ncard {k | s k ≠ 0} + 2) * (1 + A.kg)
def Rank_Cut : Prop := ∀ (A : ChainFormData p) (act : OpenInertiaAction p A.h) (U : padicInertiaSubgroup p → Matrix (Fin A.R) (Fin A.R) (padicIntMvPowerSeries p A.h))
    (N : Matrix (Fin A.h) (Fin A.h) ℂ_[p]) (T : Matrix (Fin A.R) (Fin A.R) (padicComplexPowerSeries p A.h)) (s : ℤ → ℕ),
    A.Gal act U N T s → 2 ≤ A.h →
    Module.finrank (padicIntMvPowerSeries p A.h) A.rad = 1 → Module.finrank (padicIntMvPowerSeries p A.h) A.J = 2 * neg s + 1
def TraceFormAndProjector : Prop := ∀ (A : ChainFormData p) (r : ℕ), A.Ok → 3 ≤ A.h → Module.finrank (padicIntMvPowerSeries p A.h) A.rad = 1 →
    Module.finrank (padicIntMvPowerSeries p A.h) A.J = r + 1 → (∃ m a lam g, A.WedgeDeterminantFactorisation r m a lam g) ∧
    ∀ m a lam g, A.WedgeDeterminantFactorisation r m a lam g → (∃ (μ : ℕ) (e : padicIntMvPowerSeries p A.h), IsUnit e ∧ g = (p : padicIntMvPowerSeries p A.h) ^ μ * e) →
      A.Proj
def TraceFormSemiInvariantWeight : Prop := ∀ (A : ChainFormData p) (act : OpenInertiaAction p A.h) (U : padicInertiaSubgroup p → Matrix (Fin A.R) (Fin A.R) (padicIntMvPowerSeries p A.h))
    (N : Matrix (Fin A.h) (Fin A.h) ℂ_[p]) (T : Matrix (Fin A.R) (Fin A.R) (padicComplexPowerSeries p A.h)) (s : ℤ → ℕ),
    A.Gal act U N T s → 3 ≤ A.h →
    Module.finrank (padicIntMvPowerSeries p A.h) A.J = 2 * neg s + 1 → ∀ m a lam g, A.WedgeDeterminantFactorisation (2 * neg s) m a lam g →
    ∃ u : padicInertiaSubgroup p → padicIntMvPowerSeries p A.h, (∀ σ ∈ act.G, openActionSubst p act σ g = u σ * g) ∧
      ∀ ζ, Tor p ζ → ζ ≠ 1 → (∃ I, ev p ζ (lam I) ≠ 0) → (∃ I, ev p ζ⁻¹ (lam I) ≠ 0) → ∃ γ : ℤ, γ ≤ 0 ∧ WtU p u ζ γ
def Ext_Cut : Prop := ∀ (A : ChainFormData p) (act : OpenInertiaAction p A.h) (U : padicInertiaSubgroup p → Matrix (Fin A.R) (Fin A.R) (padicIntMvPowerSeries p A.h))
    (N : Matrix (Fin A.h) (Fin A.h) ℂ_[p]) (T : Matrix (Fin A.R) (Fin A.R) (padicComplexPowerSeries p A.h)) (s : ℤ → ℕ),
    A.Gal act U N T s → A.Clean act U → 4 ≤ A.h →
    Module.finrank (padicIntMvPowerSeries p A.h) A.rad = 1 → Module.finrank (padicIntMvPowerSeries p A.h) A.J = 2 * neg s + 1 → A.Proj →
    A.Spl (2 * neg s)
def Twelve_Cut : Prop := ∀ (A : ChainFormData p) (act : OpenInertiaAction p A.h) (U : padicInertiaSubgroup p → Matrix (Fin A.R) (Fin A.R) (padicIntMvPowerSeries p A.h))
    (N : Matrix (Fin A.h) (Fin A.h) ℂ_[p]) (T : Matrix (Fin A.R) (Fin A.R) (padicComplexPowerSeries p A.h)) (s : ℤ → ℕ),
    A.Gal act U N T s → A.Clean act U → 4 ≤ A.h →
    Module.finrank (padicIntMvPowerSeries p A.h) A.rad = 1 → A.Spl (2 * neg s)

def rkRad (A : ChainFormData p) : ℕ := Module.finrank (padicIntMvPowerSeries p A.h) A.rad

def Deg_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (U M : Subgroup F) (g g' : ℕ) (a b : Fin g → U) (a' b' : Fin g' → M), p ≠ 2 →
    ProP p F → IsOpen (U : Set F) → IsOpen (M : Set F) → M ≤ U → SurfSys p U g a b → SurfSys p M g' a' b' →
    ∃ d : ℤ_[p], d ≠ 0 ∧ (M = U → IsUnit d) ∧
      ∀ l l', IsHom p U l → IsHom p U l' → SecondMomentModules.om p a' b' l l' = d * SecondMomentModules.om p a b l l'
def Quo_Cut : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (s : ℤ → ℕ), UniformWeightSurfaceGroups.Hyp p ρ g a b s →
    ∀ (W : Subgroup F) (Y : Submodule ℂ_[p] (ContinuousPadicComplexHoms p W)) (H : Subgroup (padicInertiaSubgroup p)), IsOpen (W : Set F) →
    IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 → actionPreservesSubgroup p ρ H W →
    Y ≤ Submodule.span ℂ_[p] {φ | φ ∈ Y ∧ ∃ l, IsHom p W l ∧ ∀ v : W, (φ : W → ℂ_[p]) v = GaussFieldAbelConverse.zc p (l v)} →
    (∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ l, IsHom p W l → ∀ φ φ' : ContinuousPadicComplexHoms p W, (∀ v : W, (φ : W → ℂ_[p]) v = GaussFieldAbelConverse.zc p (l v)) →
      (∀ v : W, (φ' : W → ℂ_[p]) v = GaussFieldAbelConverse.zc p (l (ρ σ v))) → φ ∈ Y → φ' ∈ Y) →
    ∃ (h : ℕ) (act : OpenInertiaAction p h) (N : Matrix (Fin h) (Fin h) ℂ_[p]) (ab : F → Fin h → ℤ_[p]) (ψ : W →* (padicIntMvPowerSeries p h)ˣ),
      OpenSubgroupModule.Lat p act N ∧ Pair p ρ W act ab ∧ act.G ≤ H ∧ Chr p W ab ψ ∧ h = Module.finrank ℂ_[p] Y ∧
      (∀ φ : ContinuousPadicComplexHoms p W, φ ∈ Y ↔ ∃ c, ∀ v : W, (φ : W → ℂ_[p]) v = form c (ab v)) ∧
      ∀ (w : ℤ) (c : Fin h → ℂ_[p]), WtF p act w c ↔ (fun v : W => form c (ab v)) ∈ HomsOfWeight₂ p ρ W w
def FloorSatisfiesDuality : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (W N : Subgroup F) (g h : ℕ) (s : ProPSurfaceGroupDuality.Gen g 0 → W) (ab : F → Fin h → ℤ_[p])
    (ψ : W →* (padicIntMvPowerSeries p h)ˣ), ProP p F → IsOpen (W : Set F) → Sys p W g s → Chr p W ab ψ →
    (∀ y ∈ W, y ∈ N → ab y = 0) → (al p s ab ψ N).Ok ∧ ∀ y : W, ∃ k, IsChainOf₂ p s ψ y k
def Real_Cut : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (s : ℤ → ℕ), UniformWeightSurfaceGroups.Hyp p ρ g a b s →
    ∀ W : Subgroup F, IsOpen (W : Set F) → ∃ (g' : ℕ) (s' : ProPSurfaceGroupDuality.Gen g' 0 → W), Sys p W g' s' ∧
      ∀ (N : Subgroup F) (h : ℕ) (act : OpenInertiaAction p h) (Nm : Matrix (Fin h) (Fin h) ℂ_[p]) (ab : F → Fin h → ℤ_[p])
        (ψ : W →* (padicIntMvPowerSeries p h)ˣ), 2 ≤ h → OpenSubgroupModule.Lat p act Nm → Pair p ρ W act ab → Chr p W ab ψ →
        (∀ y ∈ W, y ∈ N → ab y = 0) → actionPreservesSubgroup p ρ act.G N →
        ∃ U T, (al p s' ab ψ N).Act0 act U Nm T ∧ ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ act.G → ∀ (y y' : W) k,
          (y' : F) = ρ σ y → IsChainOf₂ p s' ψ y k → IsChainOf₂ p s' ψ y' (auxiliaryActionDatum p act U σ k)
def TorsionPointWeightsExist : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (s : ℤ → ℕ), UniformWeightSurfaceGroups.Hyp p ρ g a b s → NoNeg p ρ →
    ∀ V W : Subgroup F, IsOpen (V : Set F) → IsOpen (W : Set F) → TowerIntersection p ρ V ≤ W → W ≤ V →
    ∀ (g' : ℕ) (s' : ProPSurfaceGroupDuality.Gen g' 0 → W) (h : ℕ) (act : OpenInertiaAction p h) (ab : F → Fin h → ℤ_[p]) (ψ : W →* (padicIntMvPowerSeries p h)ˣ)
      (U : padicInertiaSubgroup p → Matrix (Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g' 0))) (Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g' 0))) (padicIntMvPowerSeries p h)),
      2 ≤ h → Sys p W g' s' → Pair p ρ W act ab → Chr p W ab ψ → (∀ y ∈ TowerIntersection p ρ V, ab y = 0) →
      (∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ act.G → ∀ (y y' : W) k, (y' : F) = ρ σ y → IsChainOf₂ p s' ψ y k →
        IsChainOf₂ p s' ψ y' (auxiliaryActionDatum p act U σ k)) →
      (∀ ζ, Tor p ζ → (al p s' ab ψ (TowerIntersection p ρ V)).HasWeightBasisAt act U (fun k => W.index * s k) ζ) ∧
      ∀ (k : ℤ) (x : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g' 0)) → ℂ_[p]), (al p s' ab ψ (TowerIntersection p ρ V)).EigR act U 1 k x ↔
        ∃ φ ∈ HomsOfWeight₂ p ρ W k, x = fun r => φ (s' ((eG g').symm r))
def Shp_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (W N : Subgroup F) (g h : ℕ) (s : ProPSurfaceGroupDuality.Gen g 0 → W) (ab : F → Fin h → ℤ_[p])
    (ψ : W →* (padicIntMvPowerSeries p h)ˣ), p ≠ 2 → 2 ≤ h → ProP p F → IsOpen (W : Set F) → Sys p W g s → Chr p W ab ψ → N ≤ W →
    (∀ v ∈ W, ∀ y ∈ N, v * y * v⁻¹ ∈ N) → (∀ y ∈ N, ab y = 0) →
    (∀ (M : Subgroup F) (k : ℕ) (Ξ : Set (Fin h → ℂ_[p])), M ≤ W →
      (∀ v ∈ W, (∀ j, (p : ℤ_[p]) ^ k ∣ ab v j) → v ∈ M) →
      Ξ = {ζ | ζ ∈ Lev p h k ∧ ∀ v ∈ M, ev p ζ (th p (ab v)) = 1} →
      Ξ.Finite ∧ Ξ.ncard = M.relIndex W ∧ kap p M N = ∑ᶠ ζ ∈ Ξ, (al p s ab ψ N).kz ζ ∧
        Module.finrank ℂ_[p] (Rad p M N) + Ξ.ncard =
          1 + ∑ᶠ ζ ∈ Ξ, Module.finrank ℂ_[p] ((al p s ab ψ N).radicalAt ζ)) ∧
    ∀ x : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → ℂ_[p],
      ((∀ z ∈ (al p s ab ψ N).SpanOfValuesAt 1, x ⬝ᵥ z = 0) ∧ ∀ z ∈ (al p s ab ψ N).orthogonalComplementAt 1, x ⬝ᵥ z = 0) ↔
        ∃ φ ∈ Rad p W N, x = fun r => (φ : W → ℂ_[p]) (s ((eG g).symm r))
def GroupRankBound : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (s : ℤ → ℕ), UniformWeightSurfaceGroups.Hyp p ρ g a b s → NoNeg p ρ →
    ∀ V : Subgroup F, IsOpen (V : Set F) → ∃ C : ℕ, ∀ U : Subgroup F, IsOpen (U : Set F) → TowerIntersection p ρ V ≤ U → U ≤ V →
      ∀ τ : ℝ, (∀ U' : Subgroup F, IsOpen (U' : Set F) → TowerIntersection p ρ V ≤ U' → U' ≤ U →
        (kap p U' (TowerIntersection p ρ V) : ℝ) ≤ τ * U'.relIndex U) →
      (Module.finrank ℂ_[p] (Rad p U (TowerIntersection p ρ V)) : ℝ) + C * kap p U (TowerIntersection p ρ V) ≤ C * (1 + τ)
def Small_Cut : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (s : ℤ → ℕ), UniformWeightSurfaceGroups.Hyp p ρ g a b s → NoNeg p ρ →
    ∀ V : Subgroup F, IsOpen (V : Set F) → ∃ i0 : ℕ, ∀ i, i0 ≤ i → ∀ L : UniformWeightSurfaceGroups.SurfaceTowerFloor p ρ (tow p ρ V i), 4 ≤ L.h ∧
      rkRad p (al p L.s L.ab L.ψ (TowerIntersection p ρ V)) ≤ (tow p ρ V i).relIndex V
def Elv_Cut : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (s : ℤ → ℕ), UniformWeightSurfaceGroups.Hyp p ρ g a b s → NoNeg p ρ →
    ∀ V : Subgroup F, IsOpen (V : Set F) → ∃ i0 : ℕ, ∀ i, i0 ≤ i → ∀ L : UniformWeightSurfaceGroups.SurfaceTowerFloor p ρ (tow p ρ V i), 4 ≤ L.h ∧
      rkRad p (al p L.s L.ab L.ψ (TowerIntersection p ρ V)) = 1
def Tr_Cut : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (ρ : H0 →* MulAut F) (W N : Subgroup F) (L : UniformWeightSurfaceGroups.SurfaceTowerFloor p ρ W) (r : ℕ), (al p L.s L.ab L.ψ N).Spl r → L.Spl N r

end
end AbsoluteGrothendieck.WeightTowerSplitting
