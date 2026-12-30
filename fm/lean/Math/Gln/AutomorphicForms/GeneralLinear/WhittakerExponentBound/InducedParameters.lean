import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.FunctionalEquation
import Gln.AutomorphicForms.GeneralLinear.Background.DiagonalCharacterForms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.WhittakerExponentBound
open GeneralLinearForms.DeepCharacters GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def ind {k : Type} (K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (b : Sys K) : Sys k :=
  fun v => ∑ᶠ w ∈ {w : Pl K | w.under (𝓞 k) = v}, (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 k)))

def CMFieldQuadraticOverTotallyReal : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K], ∃ (k : Type) (_ : Field k) (_ : NumberField k) (_ : IsTotallyReal k) (_ : Algebra k K), Module.finrank k K = 2
def St_cS : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (p : ℕ) (Bk : Finset (Pl k)) (BK : Finset (Pl K)), p.Prime →
  ∃ (M N : ℕ) (V T : Finset (Pl k)) (V' T' : Finset (Pl K)) (fd : Pl k → ℕ) (fd' : Pl K → ℕ), OvP p V fd ∧ OvP p V' fd' ∧ DeepCharacters.IsPlacesOverModulus M T ∧ DeepCharacters.IsPlacesOverModulus M T' ∧ p.Coprime M ∧ Bk ⊆ V ∪ T ∧ BK ⊆ V' ∪ T' ∧ Over (V ∪ T) (V' ∪ T') ∧
    N ≠ 0 ∧ 6 * discr k ∣ N ∧ 6 * discr K ∣ N ∧ (∀ v, v ∈ V ∪ T ↔ (N : 𝓞 k) ∈ v.asIdeal) ∧ ∀ w, w ∈ V' ∪ T' ↔ (N : 𝓞 K) ∈ w.asIdeal
def St_cIv : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (b : Sys K), iv (ind K b) = (ind K (iv b) : Sys k)
def St_cL : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (S : Finset (Pl k)) (S' : Finset (Pl K)) (b : Sys K) (e : Pl k → ℂ) (s L : ℂ), Over S S' →
  LR S' b (characterBaseChange K e) s L → LR S (ind K b) e s L
def InducedParametersPoleOrders : Prop := ∀ (k K : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] [Field K] [NumberField K] [TrivialFieldCondition K] [AdeleTopologyProperties K] [Algebra k K] (p M : ℕ) (V T : Finset (Pl k)) (V' T' : Finset (Pl K)) (fd : Pl k → ℕ) (fd' : Pl K → ℕ)
  (f : Form K) (b : Sys K) (Y : RealIsobaricSum k) (o : Pl K → ℂ → ℤ) (o' : Fin Y.r → Pl k → ℂ → ℤ), OvP p V fd → OvP p V' fd' → DeepCharacters.IsPlacesOverModulus M T → DeepCharacters.IsPlacesOverModulus M T' → p.Coprime M → Over (V ∪ T) (V' ∪ T') → Par f (V' ∪ T') b →
  (∀ v ∉ V ∪ T, Y.HasIsobaricSatakeParameters v (ind K b v)) → (∀ w ∈ V', HasRationalZetaIntegral w f (o w)) → (∀ i, ∀ u ∈ V, HasRationalZetaIntegral u (Y.f i) (o' i u)) →
  ∀ z ≠ 0, ∑ i, ∑ u ∈ V, o' i u (z ^ fd u * (q u ^ Y.x i : ℝ)) = ∑ w ∈ V', o w (z ^ fd' w)

end GeneralLinearForms.WhittakerExponentBound
