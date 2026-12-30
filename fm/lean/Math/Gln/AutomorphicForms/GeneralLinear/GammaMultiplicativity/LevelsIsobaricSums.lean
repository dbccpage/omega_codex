import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.IdentityCharacterSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

def LocalWhittakerFactorHasLevel : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (n : ℕ) (c : k) (Φ : G k n → ℂ) w κ M, Continuous Φ → IsInvariantRationalUnipotentFromRow n Φ → Lev Set.univ M Φ → WhittakerFactorsAtPlace₂ v c Φ w κ → κ ≠ 0 → IsLocalWhittakerType v c w ∧ ∃ t : v.adicCompletion k, t ≠ 0 ∧ IsCongruenceRightInvariant v t w
def AdditiveCharacterTrivialNearZero : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (c : k), ∃ t : v.adicCompletion k, t ≠ 0 ∧ ‖t‖ ≤ 1 ∧ ∀ x : v.adicCompletion k, ‖x‖ ≤ ‖t‖ → psi (algebraMap k _ c * ev v x) = 1
def St_gc : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (f e1 : Form k) o_f o_1 (B : ℕ) (z' : Fin B → ℝ), HasRationalZetaIntegral v f o_f → HasRationalZetaIntegral v e1 o_1 → ∃ P Q, HasQuotientOrderFormula v o_f o_1 z' P Q
def IsobaricSumCharactersTensorPadded : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (S : Finset (Pl k)) (f e1 : Form k) (af : Sys k) (A B : ℕ) (z : Fin A → ℝ) (z' : Fin B → ℝ) o_f o_1, Par f S af → (∀ u, Sat u e1.φ {1}) → HasRationalZetaIntegral v f o_f → HasRationalZetaIntegral v e1 o_1 →
  ∃ (Y : RealIsobaricSum k) (o'' : Fin Y.r → ℂ → ℤ), (∀ u ∉ S, Y.HasIsobaricSatakeParameters u (ten (pw z u) (af u + pw z' u))) ∧ (∀ i, HasRationalZetaIntegral v (Y.f i) (o'' i)) ∧
    ∀ t : ℂ, ∑ i, o'' i (t * (q v ^ Y.x i : ℝ)) = ∑ j, (o_f (t * (q v ^ z j : ℝ)) + ∑ i, o_1 (t * (q v ^ (z j + z' i) : ℝ)))
def IsobaricSumPaddedTensorPadded : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (S : Finset (Pl k)) (f d e1 : Form k) (W : RealIsobaricSum k) (af ad : Sys k) (A B : ℕ) (z : Fin A → ℝ) (z' : Fin B → ℝ) o_f o_d o_1 (o' : Fin W.r → ℂ → ℤ), Par f S af → Par d S ad →
  (∀ u ∉ S, W.HasIsobaricSatakeParameters u (ten (af u) (ad u))) → (∀ u, Sat u e1.φ {1}) → HasRationalZetaIntegral v f o_f → HasRationalZetaIntegral v d o_d → HasRationalZetaIntegral v e1 o_1 → (∀ i, HasRationalZetaIntegral v (W.f i) (o' i)) →
  ∃ (Y : RealIsobaricSum k) (o'' : Fin Y.r → ℂ → ℤ), (∀ u ∉ S, Y.HasIsobaricSatakeParameters u (ten (ad u + pw z u) (af u + pw z' u))) ∧ (∀ i, HasRationalZetaIntegral v (Y.f i) (o'' i)) ∧
    ∀ t : ℂ, ∑ i, o'' i (t * (q v ^ Y.x i : ℝ)) = ∑ i, o' i (t * (q v ^ W.x i : ℝ)) + ∑ j, o_f (t * (q v ^ z j : ℝ)) + ∑ i, o_d (t * (q v ^ z' i : ℝ)) + ∑ j, ∑ i, o_1 (t * (q v ^ (z j + z' i) : ℝ))
def MultiplicityDifferenceSum : Prop := ∀ (β : List ℂ) (t Q : ℂ), (0 : ℂ) ∉ β → Q ≠ 0 → (β.map fun b => (([1] : List ℂ).count (t / b) : ℤ) - ([1] : List ℂ).count (t / b / Q)).sum = (β.count t : ℤ) - β.count (t / Q)
def TorusPointEntrySumSplit : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n A : ℕ) (βd : List ℂ) (z : Fin A → ℝ) (G : ℂ → ℤ), βd.length + A = n → (0 : ℂ) ∉ βd → (bj v βd z : Fin n → ℂ) ∈ Tor n ∧
  ∑ j : Fin n, G (bj v βd z j) = (βd.map G).sum + ∑ j : Fin A, G (((q v) ^ (-z j) : ℝ) : ℂ)

end GeneralLinearForms.GammaMultiplicativity
