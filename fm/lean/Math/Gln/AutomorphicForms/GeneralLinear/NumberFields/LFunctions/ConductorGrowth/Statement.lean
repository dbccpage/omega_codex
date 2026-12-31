import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.Arcs (HasRoots FarRight eulerTw)
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff)
variable {k : Type} [Field k] [NumberField k]

structure Cond [AdeleTopologyProperties k] (f : Form k) (S : Finset (Pl k)) (a : Pl k → ℕ) (l : (k →+* ℂ) → Multiset ℂ) : Prop where
  fin : ∀ v ∈ S, ∃ (μ : Measure (v.adicCompletion k)) (_ : μ.IsAddHaarMeasure) (c : ℤ → ℂ), LocalZetaFunction.HasScalarZetaCoefficients v μ f c ∧ LocalLevelBound.Ord c (a v)
  inf : ∀ σ, ∃ g : Form k, ConverseTheoremPreliminaries.Same f g ∧ RamanujanSelberg.HasInfinitesimalCharacter σ g.φ (l σ)
def analyticConductor (S : Finset (Pl k)) (a : Pl k → ℕ) (l : (k →+* ℂ) → Multiset ℂ) (y : ℝ) : ℝ :=
  (∏ v ∈ S, q v ^ a v) * ((∑ σ, l σ).map fun z => 1 + ‖z + y * I‖).prod
def Std (β : Sys k) (L : ℂ → ℂ) : Prop := Differentiable ℂ L ∧ FarRight fun s => L s = eulerTw 1 β s
def IsEntirePartialLFunction (S : Finset (Pl k)) (γ : Sys k) (L : ℂ → ℂ) : Prop := Differentiable ℂ L ∧ IsEuler S (fun v => eulerFactorPolynomial (γ v)) L

variable (k) [AdeleTopologyProperties k]
structure St_cond : Prop where
  ex : ∀ (f : Form k) S, Eigen f → ∃ a l, Cond f S a l
  card : ∀ (f : Form k) S a l, Cond f S a l → ∀ σ, (l σ).card = f.n
  tw : ∀ (f : Form k) S α a l (y : ℝ), Par f S α → Cond f S a l →
    ∃ g : Form k, g.n = f.n ∧ Par g S (fun v => (α v).map (· * qs v (y * I))) ∧ Cond g S a fun σ => (l σ).map (· + y * I)
def ForAllRanksAndPlaceSets (P : ℕ → Finset (Pl k) → Prop) : Prop := ∀ M ≥ 2, ∀ S : Finset (Pl k), S.Nonempty → IsUnramifiedCharacterOff (1 : k) S → P M S
def St_shift : Prop := ∀ M ≥ 2, ∃ C ≠ (0 : ℂ), ∀ S : Finset (Pl k), S.Nonempty → IsUnramifiedCharacterOff (1 : k) S → ∀ (f : Form k) α β a l, f.n = M → Par f S α → HasRoots f β → Cond f S a l →
  (∀ v, (β v).card ≤ M ∧ (∀ z ∈ β v, ‖z‖ ^ 2 < q v) ∧ (v ∉ S → β v = α v ∧ ∀ z ∈ α v, ‖z‖ = 1)) ∧ ∃ L, Std β L ∧ ∀ s, C * L (s - 2) * conj (L (conj (1 - s))) =
    (∏ v ∈ S, (q v : ℂ) ^ ((a v : ℤ) - (β v).card)) ^ 2 * ((∑ σ, l σ).map fun z => (s - 1 + z) * (s - 2 + z)).prod * L s * conj (L (conj (3 - s)))
def StandardLFunctionGrowth : Prop := ForAllRanksAndPlaceSets k fun M S => (∀ (f : Form k) α, f.n = M → Par f S α → ∃ β L L', HasRoots f β ∧ Std β L ∧ IsEntirePartialLFunction S α L') ∧
  ∀ j ≥ 2, Even j → ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (f : Form k) α β a l L L', f.n = M → Par f S α → HasRoots f β → Cond f S a l → Std β L → IsEntirePartialLFunction S α L' → ∀ y : ℝ,
    (∀ P, P = (∏ v ∈ S, q v ^ a v) ^ j * ((∑ σ, l σ).map fun z => ∏ r ∈ Finset.Icc 1 j, ‖1 / 2 - (r : ℕ) + y * I + z‖).prod →
      ‖L (1 / 2 - j + y * I)‖ ≤ C * P ∧ P ≤ C * ‖L (1 / 2 - j + y * I)‖) ∧
    ‖L (1 / 2 - j + y * I)‖ ≤ C * analyticConductor S a l y ^ j ∧ ‖L' (1 / 2 - j + y * I)‖ ≤ C * analyticConductor S a l y ^ j ∧
    ((∀ z ∈ ∑ σ, l σ, ε ≤ |y + z.im|) → analyticConductor S a l y ^ j ≤ C * ‖L (1 / 2 - j + y * I)‖) ∧
    volume {t ∈ Set.Icc y (y + 1) | ¬(analyticConductor S a l t ^ j ≤ C * ‖L (1 / 2 - j + t * I)‖ ∧ analyticConductor S a l t ^ j ≤ C * ‖L' (1 / 2 - j + t * I)‖)} ≤ .ofReal ε
def RankinSelbergStripBound : Prop := ForAllRanksAndPlaceSets k fun M S => ∀ (π : Form k) γ, π.n < M → Par π S γ → (∀ (f : Form k) α, f.n = M → Par f S α → ∃ Λ, IsEntirePartialLFunction S (fun v => ten (α v) (γ v)) Λ) ∧
  ∃ b : ℕ, ∀ R : ℝ, ∃ C : ℝ, ∀ (f : Form k) α a l Λ, f.n = M → Par f S α → Cond f S a l → IsEntirePartialLFunction S (fun v => ten (α v) (γ v)) Λ →
    ∀ x y : ℝ, |x| ≤ R → ‖Λ (x + y * I)‖ ≤ C * analyticConductor S a l y ^ (π.n * |x| + b)
def RankinSelbergParameterBound : Prop := ForAllRanksAndPlaceSets k fun M S => ∀ (π : Form k) (γ : ℕ → Pl k → ℂ) (θ : ℝ), Par π S (fun v => (Multiset.range π.n).map (γ · v)) → (∀ i, ∀ v ∈ S, γ i v = 0) → 1 < θ →
  ∀ᶠ j in atTop, ∃ C, ∀ (r : ℕ) (f : Fin r → Form k) (α β : Fin r → Sys k), r ≤ M → (∀ i, π.n < (f i).n ∧ (f i).n ≤ M ∧ Par (f i) S (α i) ∧ HasRoots (f i) (β i)) →
    Arcs.Growth γ π.n θ j C (∑ i, β i)
def ConductorGrowthTheorem : Prop := St_cond k ∧ St_shift k ∧ StandardLFunctionGrowth k ∧ RankinSelbergStripBound k ∧ RankinSelbergParameterBound k

end GeneralLinearForms.Growth
