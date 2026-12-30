import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.SectionBounds
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.CutoffDataExistence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.EisensteinSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

section
variable {k : Type} [Field k] [NumberField k] {i l : ℕ}
def fin (ξ : Blk (i + l) l → k) : Blk (i + l) l → Ad k := fun p => algebraMap k _ (ξ p) - infiniteInclusion (pinf (algebraMap k (Ad k) (ξ p)))
def AdelicBlockBox (S : Finset (Pl k)) (M : (Ad k)ˣ) : Set (Blk (i + l) l → Ad k) := {X | ∀ p v, ‖pv v (X p)‖ ≤ if v ∈ S then ‖pv v M.val‖ else 1}
variable (i l) in
def mV (S : Finset (Pl k)) (M : (Ad k)ˣ) : AddSubgroup (Blk (i + l) l → k) := AddSubgroup.closure {ξ | (fun p => algebraMap k (Ad k) (ξ p)) ∈ AdelicBlockBox S M}
variable [AdeleTopologyProperties k]
def ca (c : k) (f : G k (i + l) → ℂ) (g : G k (i + l)) : ℂ := co c 0 (fun a : G k i => f (bl a 1 * g)) 1
def cd (c : k) (f : G k (i + l) → ℂ) (g : G k (i + l)) : ℂ := co c 0 (fun d : G k l => f (bl 1 d * g)) 1
structure EisensteinWhittakerCoefficientData (c : k) (S : Finset (Pl k)) (M : (Ad k)ˣ) (b : (Blk (i + l) l → EE k) → ℝ) (Φ : G k i → ℂ) (Φ' : G k l → ℂ) : Prop extends SecD S M b Φ Φ' where
  b0 : b 0 = 1
  psM : ∀ x : Ad k, pinf x = 0 → (∀ v, ‖pv v x‖ ≤ if v ∈ S then ‖pv v M.val‖ else 1) → psi (algebraMap k _ c * x) = 1
  sm : ∀ x, b x ≠ 0 → 0 < (psi (algebraMap k _ c * infiniteInclusion (sup 0 (uni x : GL (Fin (i + l)) (EE k))))).re
def UnfoldedWhittakerIntegrand (c : k) (S : Finset (Pl k)) (M : (Ad k)ˣ) (b : (Blk (i + l) l → EE k) → ℝ) (W : G k i → ℂ) (W' : G k l → ℂ) (z : ℂ) (g : G k (i + l)) (X : Blk (i + l) l → Ad k) : ℂ :=
  sec S M b W W' z (wb i l * uni X * g) * conj (psi (algebraMap k _ c * sup 0 (uni X : G k (i + l))))
def wF (c : k) (S : Finset (Pl k)) (M : (Ad k)ˣ) (b : (Blk (i + l) l → EE k) → ℝ) (W : G k i → ℂ) (W' : G k l → ℂ) (z : ℂ) (t : GL (Fin (i + l)) (EE k)) : ℂ :=
  ∫ X in AdelicBlockBox S M, UnfoldedWhittakerIntegrand c S M b W W' z (jE t) X ∂muP k (Blk (i + l) l)
def cF (c : k) (S : Finset (Pl k)) (M : (Ad k)ˣ) (b : (Blk (i + l) l → EE k) → ℝ) (W : G k i → ℂ) (W' : G k l → ℂ) (z : ℂ) : ℂ :=
  ∑' y : (Blk (i + l) l → k) ⧸ mV i l S M, UnfoldedWhittakerIntegrand c S M b W W' z 1 (fin y.out) / (W 1 * W' 1)
end

def FourierCoefficientSlowlyIncreasing : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n r : ℕ) (c : k) (Φ : G k n → ℂ) p, HasModerateGrowthOfOrder r Φ → HasModerateGrowthOfOrder r (co c p Φ) ∧ ∀ M, Lev Set.univ M Φ → Lev Set.univ M (co c p Φ)
def St_big : Prop := ∀ (k : Type) [Field k] [NumberField k] (i l : ℕ) (S : Finset (Pl k)) M b (Φ : G k i → ℂ) (Φ' : G k l → ℂ) (z : ℂ), SecD S M b Φ Φ' → S.Nonempty → IsInvariantRationalUnipotentFromRow i Φ → IsInvariantRationalUnipotentFromRow l Φ' →
  ∀ g, (∀ v ∈ S, Uni (gv v g)) → eis (sec S M b Φ Φ' z) g = ∑' ξ : Blk (i + l) l → k, sec S M b Φ Φ' z (rat (wb i l * uni ξ) * g)
def St_ord : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (i l : ℕ) (c : k) (φ : G k (i + l) → ℂ) (g : G k (i + l)), Continuous φ → IsInvariantRationalUnipotentFromRow 0 φ →
  co c 0 φ g = co c 0 (fun d : G k l => co c 0 (fun a : G k i => avg fun X : Blk (i + l) l → Ad k =>
    φ (uni X * ((wb i l)⁻¹ * bl a d * wb i l) * g) * conj (psi (algebraMap k _ c * sup 0 (uni X : G k (i + l))))) 1) 1
def BigCellUnfolding₃ : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (i l : ℕ) (c : k) (f : G k (i + l) → ℂ) (V : (Blk (i + l) l → k) → ℝ) (r : ℕ) (g : G k (i + l)), Continuous f → (∀ (u : Blk (i + l) i → Ad k) h, f (uni u * h) = f h) →
  (∀ γ ∈ RationalParabolicSubgroup k i l, ∀ h, f (rat γ * h) = f h) → Summable V → (∀ ξ h, ‖f (rat (wb i l * uni ξ) * h)‖ ≤ V ξ * hh h ^ r) →
  Integrable (fun X : Blk (i + l) l → Ad k => cd c (ca c f) (wb i l * uni X * g)) (muP k _) ∧
  co c 0 (fun h => ∑' ξ : Blk (i + l) l → k, f (rat (wb i l * uni ξ) * h)) g =
    ∫ X, cd c (ca c f) (wb i l * uni X * g) * conj (psi (algebraMap k _ c * sup 0 (uni X : G k (i + l)))) ∂muP k (Blk (i + l) l)
def BigCellSectionWhittaker : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (i l : ℕ) (c : k) (S : Finset (Pl k)) M b (Φ : G k i → ℂ) (Φ' : G k l → ℂ) (z : ℂ), SecD S M b Φ Φ' →
  cd c (ca c (sec S M b Φ Φ' z)) = sec S M b (co c 0 Φ) (co c 0 Φ') z
def WhittakerIntegrandFactorisation : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (i l : ℕ) (c : k) (S : Finset (Pl k)) M b (W : G k i → ℂ) (W' : G k l → ℂ) (z : ℂ), EisensteinWhittakerCoefficientData c S M b W W' →
  (∀ y x, (∀ u ∉ S, gv u y = 1) → IsTrivialAtInfinityAndOn S x → W (y * x) * W 1 = W y * W x) → (∀ y x, (∀ u ∉ S, gv u y = 1) → IsTrivialAtInfinityAndOn S x → W' (y * x) * W' 1 = W' y * W' x) →
  ∀ (ξ : Blk (i + l) l → k) (X : Blk (i + l) l → Ad k) (t : GL (Fin (i + l)) (EE k)), X ∈ AdelicBlockBox S M →
    UnfoldedWhittakerIntegrand c S M b W W' z (jE t) ((fun p => algebraMap k _ (ξ p)) + X) * (W 1 * W' 1) = UnfoldedWhittakerIntegrand c S M b W W' z 1 (fin ξ) * UnfoldedWhittakerIntegrand c S M b W W' z (jE t) ((fun p => infiniteInclusion (pinf (algebraMap k (Ad k) (ξ p)))) + X)
def St_split : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (i l : ℕ) (S : Finset (Pl k)) (M : (Ad k)ˣ) (H : (Blk (i + l) l → Ad k) → ℂ), IsModulus₂ S M → Integrable H (muP k _) →
  HasSum (fun y : (Blk (i + l) l → k) ⧸ mV i l S M => ∫ X in AdelicBlockBox S M, H ((fun p => algebraMap k _ (y.out p)) + X) ∂muP k _) (∫ X, H X ∂muP k _)
def St_cc : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (i l : ℕ) (c : k) (S : Finset (Pl k)) M b (W : G k i → ℂ) (W' : G k l → ℂ) (r : ℕ), EisensteinWhittakerCoefficientData c S M b W W' → HasModerateGrowthOfOrder r W → HasModerateGrowthOfOrder r W' → W 1 ≠ 0 → W' 1 ≠ 0 →
  ∃ R₀ : ℕ, ∀ z : ℂ, R₀ ≤ z.re → Summable (fun y : (Blk (i + l) l → k) ⧸ mV i l S M => UnfoldedWhittakerIntegrand c S M b W W' z 1 (fin y.out) / (W 1 * W' 1)) ∧ ‖cF c S M b W W' z - 1‖ ≤ 1 / 2
def St_wf : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (i l : ℕ) (c : k) (S : Finset (Pl k)) M b (W : G k i → ℂ) (W' : G k l → ℂ), EisensteinWhittakerCoefficientData c S M b W W' → W 1 ≠ 0 → W' 1 ≠ 0 → ∃ ε₀, WhittakerFamilyData ε₀ (wF c S M b W W')
def EisensteinWhittakerDataExists : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (i l : ℕ) (c : k) (S : Finset (Pl k)) a a' (Φ : G k i → ℂ) (Φ' : G k l → ℂ), S.Nonempty → IsUnramifiedCharacterOff c S → AA c S a Φ → AA c S a' Φ' →
  ∃ M b, EisensteinWhittakerCoefficientData c S M b Φ Φ' ∧ EisensteinWhittakerCoefficientData c S M b (co c 0 Φ) (co c 0 Φ')
def St_line : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (i l n : ℕ) (c : k) (S : Finset (Pl k)) a b (Φ : G k i → ℂ) (Φ' : G k l → ℂ) (ω ω' : (Ad k)ˣ → ℂ), n = i + l → S.Nonempty → IsUnramifiedCharacterOff c S → AA c S a Φ → AA c S b Φ' →
  (∀ t g, Φ (blockScalarDiagonal i t * g) = ω t * Φ g) → (∀ t g, Φ' (blockScalarDiagonal l t * g) = ω' t * Φ' g) → ∃ (M : (Ad k)ˣ) (ε₀ : ℝ) (Wf : ℂ → GL (Fin n) (EE k) → ℂ) (R₀ : ℕ), IsModulus₂ S M ∧ WhittakerFamilyData ε₀ Wf ∧
    ∀ R : ℕ, R₀ ≤ R → ∃ (C : ℝ) (r : ℕ) (E : ℂ → G k n → ℂ) (cc : ℂ → ℂ), VerticalLineFamilyData c S a b l ω ω' M ε₀ Wf R C r E cc

end GeneralLinearForms.EisensteinSums
