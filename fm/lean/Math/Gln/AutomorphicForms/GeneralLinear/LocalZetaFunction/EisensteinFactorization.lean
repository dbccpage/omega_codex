import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.WhittakerFactorization
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.UnipotentAveraging
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FamiliesModelsDefs
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.WhittakerCoefficient

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.MirabolicExpansion GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.EisensteinSums

section
variable {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ}
def aJ (m : GL (Fin n) (v.adicCompletion k) →₀ ℂ) (F : G k n → ℂ) : G k n → ℂ := act (m.mapDomain (finitePlaceEmbedding v)) F
def NP (c : k) (m : GL (Fin n) (v.adicCompletion k) →₀ ℂ) : Prop := (∀ y ∈ m.support, Uni y) ∧ (m.sum fun y a => a * psi (algebraMap k _ c * ev v (sup 0 y))) = 1
def constOneGLOne : G k 1 → ℂ := fun _ => 1
def sv (i : ℕ) (w : GL (Fin i) (v.adicCompletion k) → ℂ) (z : ℂ) (t : v.adicCompletion k) (x : GL (Fin (i + 1)) (v.adicCompletion k)) : ℂ :=
  if h : ∃ (a : GL (Fin i) (v.adicCompletion k)) (d : GL (Fin 1) (v.adicCompletion k)), ∃ u x', x = uni (i := i) u * bl a d * wb i 1 * uni (i := 1) x' ∧ ∀ p, ‖x' p‖ ≤ ‖t‖
  then exp ((Real.log ‖h.choose.val.det‖ - i * Real.log ‖h.choose_spec.choose.val.det‖) / 2 - z * Real.log ‖h.choose_spec.choose.val.det‖) * w h.choose else 0
end

def ScaledCharacterConductor : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (c : k), c ≠ 0 → ∃ ρ, Chr (fun x : v.adicCompletion k => psi (algebraMap k _ c * ev v x)) ρ
def AdelicUnipotentAveraging : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (c : k) (t : v.adicCompletion k), c ≠ 0 → t ≠ 0 → ∃ (m : GL (Fin (n + 1)) (v.adicCompletion k) →₀ ℂ) (t' : v.adicCompletion k) (ε' : ℝ), t' ≠ 0 ∧ 0 < ε' ∧ NP v c m ∧
  ∀ F : G k (n + 1) → ℂ, (∀ (x : Fin n → Ad k) h, F (col n x * h) = F h) → HasLevelAlong v (finitePlaceEmbedding v) t F → HasLevelAlong v (finitePlaceEmbedding v) t' (aJ v m F) ∧ ∀ h, Nst 1 ε' (gv v h) → aJ v m F h = 0
def AveragingKeepsWhittakerCoefficient : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (n : ℕ) (c : k) (Θ : G k n → ℂ) m, Continuous Θ → IsInvariantRationalUnipotentFromRow 0 Θ → NP v c m → ∀ y, gv v y = 1 → co c 0 (aJ v m Θ) y = co c 0 Θ y
def EisensteinSumOverOpenCell : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (i : ℕ) (f : G k (i + 1) → ℂ), (∀ γ ∈ RationalParabolicSubgroup k i 1, ∀ g, f (rat γ * g) = f g) → (∀ g, f g ≠ 0 → lr (gv v g) 0 ≠ 0) →
  ∀ g, Uni (gv v g) → eis f g = ∑' ξ : Blk (i + 1) 1 → k, f (rat (wb i 1 * uni ξ) * g)
def EisensteinWhittakerUnfolding : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (i : ℕ) (c : k) (S : Finset (Pl k)) M b (Φ : G k i → ℂ) (z : ℂ) (V : (Blk (i + 1) 1 → k) → ℝ) (r : ℕ) m (g : GL (Fin (i + 1)) (v.adicCompletion k)) y, c ≠ 0 → SecD S M b Φ constOneGLOne → IsInvariantRationalUnipotentFromRow i Φ → Summable V →
  (∀ ξ h, ‖sec S M b Φ constOneGLOne z (rat (wb i 1 * uni ξ) * h)‖ ≤ V ξ * hh h ^ r) → (∃ U r', Summable U ∧ ∀ (γ : RationalParabolicCosets k i 1) h, ‖sec S M b Φ constOneGLOne z (rat γ.out * h)‖ ≤ U γ * hh h ^ r') → NP v c m → (∀ h, aJ v m (fun h => sec S M b Φ constOneGLOne z (h * finitePlaceEmbedding v g)) h ≠ 0 → lr (gv v h) 0 ≠ 0) → gv v y = 1 →
  Integrable (fun X => aJ v m (fun h => sec S M b (co c 0 Φ) constOneGLOne z (h * finitePlaceEmbedding v g)) (wb i 1 * uni X * y) * conj (psi (algebraMap k _ c * sup 0 (uni X : G k (i + 1))))) (muP k (Blk (i + 1) 1)) ∧
  co c 0 (eis (sec S M b Φ constOneGLOne z)) (y * finitePlaceEmbedding v g) = ∫ X, aJ v m (fun h => sec S M b (co c 0 Φ) constOneGLOne z (h * finitePlaceEmbedding v g)) (wb i 1 * uni X * y) * conj (psi (algebraMap k _ c * sup 0 (uni X : G k (i + 1)))) ∂muP k (Blk (i + 1) 1)
def EisensteinSectionAtPlace : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (i : ℕ) (c : k) (S : Finset (Pl k)) M b (Φ : G k i → ℂ) (z : ℂ) w κ, v ∈ S → SecD S M b Φ constOneGLOne → WhittakerFactorsAtPlace₂ v c Φ w κ → ∃ s' : G k (i + 1) → ℂ, (∀ x h, s' (h * finitePlaceEmbedding v x) = s' h) ∧
  ∀ h, sec S M b (co c 0 Φ) constOneGLOne z h = sv v i w z (pv v M.val) (gv v h) * s' h
def IntegralFactorsAtPlace : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (J : Type) [Fintype J] (θ : (J → v.adicCompletion k) → ℂ) (Gf : (J → Ad k) → ℂ), IsLocallyConstant θ → HasCompactSupport θ → (∀ X (x : J → v.adicCompletion k), Gf (X + fun j => ev v (x j)) = Gf X) →
  Integrable (fun X => θ (fun j => pv v (X j)) * Gf X) (muP k J) → ∫ X, θ (fun j => pv v (X j)) * Gf X ∂muP k J =
    (∫ x, θ x ∂Measure.pi fun _ : J => μ) / ((Measure.pi fun _ : J => μ) {x | ∀ j, ‖x j‖ ≤ 1}).toReal * ∫ X, (if ∀ j, ‖pv v (X j)‖ ≤ 1 then Gf X else 0) ∂muP k J
def EisensteinKeepsFactorization : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (i : ℕ) (c : k) (S : Finset (Pl k)) M b (Φ : G k i → ℂ) (z : ℂ) (V : (Blk (i + 1) 1 → k) → ℝ) (r : ℕ) w κ, c ≠ 0 → v ∈ S → SecD S M b Φ constOneGLOne → IsInvariantRationalUnipotentFromRow i Φ → Summable V →
  (∀ ξ h, ‖sec S M b Φ constOneGLOne z (rat (wb i 1 * uni ξ) * h)‖ ≤ V ξ * hh h ^ r) → (∃ U r', Summable U ∧ ∀ (γ : RationalParabolicCosets k i 1) h, ‖sec S M b Φ constOneGLOne z (rat γ.out * h)‖ ≤ U γ * hh h ^ r') → WhittakerFactorsAtPlace₂ v c Φ w κ → ∃ w' κ', WhittakerFactorsAtPlace₂ v c (eis (sec S M b Φ constOneGLOne z)) w' κ'
def St_aaC : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (c : k) (S : Finset (Pl k)) (f : Form k) (af : Sys k), v ∈ S → IsUnramifiedCharacterOff c (S : Set (Pl k)) → Par f S af → ∃ (Ξ : G k f.n → ℂ) (w : GL (Fin f.n) (v.adicCompletion k) → ℂ) (κ : G k f.n → ℂ), AA c S af Ξ ∧ WhittakerFactorsAtPlace₂ v c Ξ w κ
def ConstOneHasParameterOne : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (c : k) (S : Finset (Pl k)), AA c S (fun _ => {1}) (constOneGLOne : G k 1 → ℂ)

end GeneralLinearForms.LocalZetaFunction
