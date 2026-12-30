import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletedRiemannHypothesis.StepStatements

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Link
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SelbergMembership (ig)
open GeneralLinearForms.SpinorDefinitions (TranslatedInnerProduct)
open GeneralLinearForms.DeepCharacters (dc)

section
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K]
def Sgn (v : Pl K) (f : Form K) (e : ℂ) : Prop := ∀ φ, InCuspidalClass f φ → ∀ g, φ (g * finitePlaceEmbedding v (-1)) = e * φ g
def eul' (v : Pl K) (β : Multiset ℂ) (X : ℂ) : ℂ := conj (eulerFactorPolynomial β (conj (1 / (q v * X))))
def Gam (v : Pl K) (f : Form K) (β : Multiset ℂ) (j : ℤ) (C : ℂ) : Prop := ∀ (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure] c P Q, HasScalarZetaCoefficients v μ f c → Rep v f.n c P Q →
  ∃ r > (0 : ℝ), ∀ X ≠ 0, P.eval X * eulerFactorPolynomial β X = r * C * X ^ j * Q.eval X * eul' v β X
def Dif (d : Pl K → ℕ) : Prop := ∀ D, IsDif D → ∀ v, ‖pv v D.val‖ = q v ^ d v
variable (K)
def Base : Prop := Main.Unramified K ∧ LocalRootRules K ∧ ∀ γ : Sys K, IsWeaklyAutomorphic γ → ∃ μ N ε, HasFunctionalEquation q (lr γ) μ N ε
structure LocalDataRules : Prop where
  loc : Local K
  dif : ∃ d : Pl K → ℕ, Dif d ∧ ∀ᶠ v in cofinite, d v = 0
  sgn : ∀ (f : Form K) v, Eigen f → ∃ e, e ^ 2 = 1 ∧ Sgn v f e
  one : ∀ (f : Form K) v β (a : ℤ) w (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure] D φ (r : ℝ), (∀ z ∈ β, z ≠ 0 ∧ ‖z‖ ≤ 1) → ‖w‖ = 1 → IsDif D → InCuspidalClass f φ → 0 < r →
    (∀ᶠ R : ℝ in atTop, ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → ∀ g, w * ((q v ^ a * ‖pv v D.val‖ ^ f.n : ℝ) : ℂ) ^ (-s) * eulerFactorPolynomial β (qs v s) * LocalGodementJacquetZeta μ (finitePlaceEmbedding v) (fun x => TruncatedTraceCharacter₂ v f.n R (-x)) φ s g =
      r * conj (eulerFactorPolynomial β (qs v (1 - conj s))) * φ g) → IsEps v f β a w
  gam : ∀ (f : Form K) v e d, Eigen f → Sgn v f e → Dif d → Gam v f (lr (FunctorialLifts₂.sat f) v) (-(epsilonExponentAndRootNumber v f).1 - f.n * d v) (e / (epsilonExponentAndRootNumber v f).2)
  bar : ∀ f : Form K, Eigen f → ∃ g : Form K, g.n = f.n ∧ (∀ v a, Sat v f.φ a → Sat v g.φ (a.map conj)) ∧
    ∀ v d, Dif d → Gam v g ((lr (FunctorialLifts₂.sat f) v).map conj) (-(epsilonExponentAndRootNumber v f).1 - f.n * d v) (epsilonExponentAndRootNumber v f).2
def Unr : Prop := (∀ (f : Form K) v a d, Eigen f → Sat v f.φ a → Dif d → epsilonExponentAndRootNumber v f = (0, a.prod ^ d v)) ∧ ∃ f : Form K, f.n = 1 ∧ ∀ v, Sat v f.φ {1}
def All : Prop := Base K ∧ LocalDataRules K ∧ Unr K
end

def St_eps : Prop := ∀ (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K], Base K → LocalDataRules K
def IwahoriAndUnramifiedCases : Prop := ∀ (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K], Base K → LocalDataRules K → Iwahori K ∧ Unr K
def St_side : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (V : Finset (Pl k)) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (f : Form k) φ M, (∀ u, (μ u).IsAddHaarMeasure) → InCuspidalClass f φ → (∀ u ∈ V, ‖pv u M.val‖ < 1) → (∀ u ∈ V, IsSimpleVector u M φ) →
  ∃ c : ℝ, 0 < c ∧ ∀ (χ : (Ad k)ˣ →* ℂ) (ζ : Pl k → ℂ) (Γ : G k f.n → ℂ) (w : ℂ), IsChar χ → (∀ u ∈ V, IsUnramifiedWithValueAt χ u (ζ u)) → Measurable Γ → (∀ u ∈ V, ∀ y x, Γ (y * finitePlaceEmbedding u x) = Γ y) → (f.n : ℝ) ≤ w.re →
  ∀ Ψ : ∀ u : Pl k, Mx f.n (u.adicCompletion k) → ℂ, (∀ u ∈ V, Ψ u ∈ TsF (u.adicCompletion k) f.n ∧ IsCongruenceBiInvariant u (pv u M.val) (Ψ u)) →
  (∀ l ⊆ V, Integrable (fun y : G k f.n => (∏ u ∈ V \ l, Ψ u (gv u y).val) * (AvV l f.n M).indicator (fun _ => (1 : ℂ)) y * Γ y * exp (w.re * lnd y)) Measure.haar) →
  ∫ y, (∏ u ∈ V, Ψ u (gv u y).val) * Γ y * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar =
    c * (∏ u ∈ V, ∑' e : ℤ, ζ u ^ e * qe u f.n (w - (f.n - 1) / 2) e * tc u (μ u) (Ψ u) φ e) * ∫ y in AvV V f.n M, Γ y * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar
section
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels GeneralLinearForms.FunctionalEquationLevel
def FeX : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (μ : Measure ℝ) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)), IsSelfDualMeasure μ → ∀ (f : Form k) S a L (μ' : ∀ u : Pl k, Measure (u.adicCompletion k)) (c : Pl k → ℤ → ℂ) (P Q : Pl k → ℂ[X]) H u m d (e : Pl k → ℂ),
  Par f S a → IsArchimedeanParameterList μ A f L → (∀ u, (μ' u).IsAddHaarMeasure) → (∀ u ∈ S, HasScalarZetaCoefficients u (μ' u) f (c u) ∧ Rep u f.n (c u) (P u) (Q u) ∧ P u ≠ 0) → Differentiable ℂ H → PairGroupings.IsZeroFreePairContinuation S a one H u m →
  Dif d → (∀ v ∉ S, d v = 0) → (∀ v ∈ S, Sgn v f (e v)) → ∃ r > (0 : ℝ), StandardFunctionalEquationIdentity H u m (pe S P) (pe S Q) (fun s => ∏ i, GaussianGammaProductLeft ℝ (L i) s) (fun s => ∏ i, GaussianGammaProductRight ℝ (L i) s) (r * ∏ v ∈ S, e v) 0
def ExplicitFunctionalEquationStep : Prop := St_side → FeX
def St_arch : Prop := ∀ (L : Multiset CharacterEntry) (μ : Multiset ℂ) (c : ℂ), c ≠ 0 → μ.card = L.card → (∀ s, GaussianGammaProductRight ℝ L s * ig μ s = c * GaussianGammaProductLeft ℝ L s * conj (ig μ (1 - conj s))) →
  ∃ k : ℤ, μ.sum.re = k ∧ c = I ^ (-k)
end
def RationalRootNumberProductStep : Prop := St_cancel → FunctionalEquationRules → St_zeta → FeX → St_arch → Main.Everywhere ℚ → ∀ [AdeleTopologyProperties ℚ], All ℚ → Product ℚ
def IsDeepEvenCharacterNegOne (M j : ℕ) (χ : DirichletCharacter ℂ (M ^ (2 * j))) : Prop := χ.Even ∧ ∀ y : ℤ, χ (1 + M ^ j * y) = exp (2 * Real.pi * I * (-y / M ^ j))
def St_lift : Prop := (∀ M j : ℕ, 2 ≤ M → 2 ≤ j → ∃ χ, IsDeepEvenCharacterNegOne M j χ) ∧ ∀ (k : Type) [Field k] [NumberField k] (M j : ℕ) (S : Finset (Pl k)) χ, DeepCharacters.IsPlacesOverModulus M S → 0 < j → IsDeepEvenCharacterNegOne M j χ → ∃ N a χ', MatrixZetaIntegrals.TwistingDatum S N a χ' ∧
  (∀ v ∉ S, IsUnramifiedWithValueAt χ' v (dc χ v)) ∧ (∀ v ∈ S, pv v N.val = M ^ j ∧ pv v a.val * M ^ (2 * j) = -1) ∧ ∃ r > 0, χ' ^ r = 1
section
variable (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K]
def Two {K : Type} [Field K] [NumberField K] (S V : Finset (Pl K)) (a : Sys K) (e : Pl K → ℂ) (l r : Pl K → ℂ → ℂ) (A B : ℂ → ℂ) (c : ℂ) (b : ℝ) : Prop :=
  ∃ (Z : ℂ → ℂ) (ρ σ : ℝ), Differentiable ℂ Z ∧ Z ≠ 0 ∧ 0 < ρ ∧ ∀ s : ℂ, σ < s.re → ∃ L L' : ℂ, L ≠ 0 ∧ L' ≠ 0 ∧ LR S a e s L ∧ LR S (iv a) e⁻¹ s L' ∧
    (∏ u ∈ V, l u (e u * qs u s)) * Z s = (∏ u ∈ V, r u (e u * qs u s)) * A s * L ∧ Z (1 - s) = ρ * c * exp (b * s) * B s * L'
def GjX : Prop := ∃ g : ∀ M j : ℕ, DirichletCharacter ℂ (M ^ (2 * j)) → ℂ, ∀ M₁ S (f : Form K) a d (μ : ∀ u : Pl K, Measure (u.adicCompletion K)) (c : Pl K → ℤ → ℂ) (P Q : Pl K → ℂ[X]),
  DeepCharacters.IsPlacesOverModulus M₁ S → Par f S a → Dif d → (∀ v ∉ S, d v = 0) → (∀ u, (μ u).IsAddHaarMeasure) → (∀ u ∈ S, HasScalarZetaCoefficients u (μ u) f (c u) ∧ Rep u f.n (c u) (P u) (Q u)) →
  ∃ A B : ℂ → ℂ, Differentiable ℂ A ∧ A ≠ 0 ∧ ∀ M T, M ∣ M₁ → DeepCharacters.IsPlacesOverModulus M T → ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ᶠ j in atTop, ∀ χ, IsDeepEvenCharacterNegOne M j χ →
    Two S (S \ T) a (dc χ) (fun u X => (Q u).eval X) (fun u X => (P u).eval X) A B (ω ^ j * g M j χ ^ f.n) (2 * j * f.n * Module.finrank ℚ K * Real.log M)
def Twist : Prop := ∃ g : ∀ M j : ℕ, DirichletCharacter ℂ (M ^ (2 * j)) → ℂ, ∀ M₁ S (f : Form K) a d, DeepCharacters.IsPlacesOverModulus M₁ S → Par f S a → Dif d → (∀ v ∉ S, d v = 0) →
  ∃ A B : ℂ → ℂ, Differentiable ℂ A ∧ A ≠ 0 ∧ ∀ M T, M ∣ M₁ → DeepCharacters.IsPlacesOverModulus M T → ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ᶠ j in atTop, ∀ χ, IsDeepEvenCharacterNegOne M j χ →
    Two S (S \ T) a (fun u => conj (dc χ u)) (fun u X => (epsilonExponentAndRootNumber u f).2 * X ^ ((epsilonExponentAndRootNumber u f).1 + f.n * d u) * eulerFactorPolynomial (lr (FunctorialLifts₂.sat f) u) X) (fun u => eul' u (lr (FunctorialLifts₂.sat f) u)) A B
      (ω ^ j * g M j χ ^ f.n) (2 * j * f.n * Module.finrank ℚ K * Real.log M)
end
def ExplicitGodementJacquetStep : Prop := St_side → St_lift → ∀ (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K], GjX K
def St_twist : Prop := ∀ (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K], LocalDataRules K → GjX K → Twist K
def Inductive (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] [RankinSelbergDefinitions.AdeleTopologyProperties ℚ] : Prop := ∀ (Y : RealIsobaricSum K) γ (F F₀ : RealIsobaricSum ℚ), Has Y γ → Has F (inductionToRat γ) → Has F₀ (inductionToRat (ch 1 : Sys K)) → ∀ w : Pl ℚ,
  ∑ᶠ v ∈ {v : Pl K | v.under (𝓞 ℚ) = w}, primeDegreeK v * cond Y v = cond F w - Y.rank * cond F₀ w ∧
  ∏ᶠ v ∈ {v : Pl K | v.under (𝓞 ℚ) = w}, root Y v = root F w / root F₀ w ^ Y.rank
def St_ind : Prop := St_lift → ∀ (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] [AdeleTopologyProperties ℚ], All K → All ℚ → LrInd K → Twist K → Twist ℚ → Inductive K
def DedekindZetaRootNumberOne : Prop := ∀ (K : Type) [Field K] [NumberField K], ∃ μ, HasFunctionalEquation q (ch 1 : Sys K) μ |(discr K : ℝ)| 1 ∧ μ.sum.re = InfinitePlace.nrComplexPlaces K
def NumberFieldRootNumberProductStep : Prop := FunctionalEquationRules → DedekindZetaRootNumberOne → ∀ (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] [AdeleTopologyProperties ℚ], All K → All ℚ → LrInd K → Product ℚ → Inductive K → Product K
def Deep (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] : Prop := ∀ (f : Form K) v (B : ℤ), Eigen f → ∃ (θ g : Form K) (e : Pl K → ℂ), g.n = f.n ∧ (∀ u ≠ v, Sat u θ.φ {e u}) ∧
  (∀ᶠ u in cofinite, Sat u g.φ (tw (FunctorialLifts₂.sat f) e u)) ∧ B < (epsilonExponentAndRootNumber v θ).1 ∧ (epsilonExponentAndRootNumber v g).1 = f.n * (epsilonExponentAndRootNumber v θ).1 ∧ lr (FunctorialLifts₂.sat θ) v = 0 ∧ lr (FunctorialLifts₂.sat g) v = 0 ∧
  ∀ u ≠ v, (epsilonExponentAndRootNumber u g).1 = (epsilonExponentAndRootNumber u f).1 ∧ (lr (FunctorialLifts₂.sat g) u).card = (lr (FunctorialLifts₂.sat f) u).card
def St_deep : Prop := St_lift → ∀ (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K], LocalDataRules K → Deep K
def St_equal : Prop := St_codim → ∀ M : Model, M.Rules → M.PlacesHaveEmbeddings → M.Well → M.Good → ∀ (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K],
  All K → Product K → Deep K → Conductor K M.fam → Equal K M.fam

end GeneralLinearForms.EpsilonFactors₂
