import Gln.AutomorphicForms.GeneralLinear.Background.ExponentsFromTransfers
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.GodementJacquetDenominator
import Gln.AutomorphicForms.GeneralLinear.SelbergClass.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GammaPoleCount
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

abbrev ArchimedeanParameterMultiset : Type := Multiset (ℤ × ℂ)
def IsSymmetricInOpenHalfStrip (a : ArchimedeanParameterMultiset) : Prop := IsSignSymmetricList a ∧ ∀ x ∈ a, |x.2.re| < 1 / 2
def orb (t : ℤ × ℂ) : ArchimedeanParameterMultiset := if t.1 = 0 then {t} else {t, (-t.1, t.2)}
def withUnitShift (Y : ArchimedeanParameterMultiset) : ArchimedeanParameterMultiset := Y + shR Y (-1)
def bxF (Y : ArchimedeanParameterMultiset) : ArchimedeanParameterMultiset := tR Y {(1, 1 / 2), (-1, 1 / 2)}
section
variable {k : Type} [Field k] [NumberField k] (S : Finset (Pl k)) (γ : Sys k)
def EuR (Λ : ℂ → ℂ) : Prop := ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (γ v) (qs v.1 s))⁻¹) (Λ s)
def HasContinuationWithZeroOrders (n : ℂ → ℕ) : Prop := ∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s | 0 < s.re} ∧ EuR S γ H ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → (n s : ℕ∞) ≤ analyticOrderAt H s
def O2 (b : Sys k) (X : (k →+* ℂ) → ArchimedeanParameterMultiset) : Prop := HasContinuationWithZeroOrders S (fun u => ten (γ u) (b u)) (fun s => ∑ τ, pc (X τ) s) ∧
  HasContinuationWithZeroOrders S (fun u => ten ((γ u).map (·⁻¹)) ((b u).map (·⁻¹))) fun s => ∑ τ, pc (dualParameter (X τ)) s
end
structure Env {F K : Type} [Field F] [NumberField F] [IsTotallyReal F] [AdeleTopologyProperties F] [Field K] [NumberField K] [Algebra F K] [AdeleTopologyProperties K] (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (A' : UniformInfinitePlaces K ℂ (InfinitePlace K)) (μ' : Measure ℂ)
    (Φ : Form K → InfinitePlace K → Multiset CharacterEntry) (π : (F →+* ℂ) ≃ InfinitePlace K) (P : Form F → (F →+* ℂ) → ArchimedeanParameterMultiset) (T : Finset (Pl F)) (η : Form F) (κ : Pl F → ℂ) : Prop where
  f0 : LiftsAndProducts ∧ PrimeBaseChange
  h2 : Module.finrank F K = 2
  sd : IsSelfDualMeasure μ'
  art : ArT A
  ph : ComplexPlaceParameterProperties A' μ' Φ
  pp : ArchimedeanParameters.PP A volume Φ π P
  ad : ∀ τ, AdP P τ
  th : ThP P
  odd : IsOddCharacterWithParameters T η κ
  ql : QuadLaw K κ T
  il : ArchimedeanParameters.IsArchimedeanParameterList volume A η fun _ => [(1, 0)]
def InE (X : ∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F] [AdeleTopologyProperties F] [Field K] [NumberField K] [Algebra F K], UniformInfinitePlaces F ℝ (F →+* ℂ) → (Form F → (F →+* ℂ) → ArchimedeanParameterMultiset) → Finset (Pl F) → (Pl F → ℂ) → Prop) : Prop :=
  ∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F] [AdeleTopologyProperties F] [Field K] [NumberField K] [Algebra F K] [IsTotallyComplex K] [IsCMField K] [IsGalois F K] [AdeleTopologyProperties K] A A' μ' Φ π P T η κ,
    Env (F := F) (K := K) A A' μ' Φ π P T η κ → X F K A P T κ
def IsGoodRamificationSet {F : Type} (K : Type) [Field F] [NumberField F] [Field K] [NumberField K] (T S : Finset (Pl F)) : Prop := T ⊆ S ∧ ∃ (N : ℕ) (S' : Finset (Pl K)), ArePlacesDividing N S S' ∧ WhittakerRays.IsUnramifiedCharacterOff (1 : K) (S' : Set (Pl K))
def St_box : Prop := (∀ (Y p : ArchimedeanParameterMultiset) s, pc (tR (withUnitShift Y) p) s = pc (tR (bxF Y) p) s + (tR Y p).count (0, -s) ∧ pc (dualParameter (tR (withUnitShift Y) p)) (1 - s) = pc (dualParameter (tR (bxF Y) p)) (1 - s) + (tR Y p).count (0, -s)) ∧
  (∀ Y, pR (withUnitShift Y) = pR (bxF Y) ∧ (IsSignSymmetricList Y → IsSignSymmetricList (withUnitShift Y) ∧ IsSignSymmetricList (bxF Y))) ∧ ∀ (c a b : ArchimedeanParameterMultiset) s, IsSignSymmetricList a → IsSignSymmetricList b → pR a = pR b → pc (tR c a) s + pc (dualParameter (tR c b)) (1 - s) = pc (tR c b) s + pc (dualParameter (tR c a)) (1 - s)
def RealParameterPoleCombinatorics : Prop := ∀ (ι : Type) [Fintype ι] (τ₀ : ι) (C D A : ι → ArchimedeanParameterMultiset) (x y : ℤ × ℂ) (s₀ : ℂ), (∀ τ, IsSymmetricInOpenHalfStrip (C τ) ∧ IsSymmetricInOpenHalfStrip (D τ) ∧ IsSymmetricInOpenHalfStrip (A τ) ∧ pR (A τ) = pR (tR (C τ) (D τ))) → x ∈ C τ₀ → y ∈ D τ₀ → x + y = (0, -s₀) → 1 / 2 ≤ s₀.re →
  ∃ Y : ι → ArchimedeanParameterMultiset, (∀ τ, ∀ t ∈ Y τ, -2 < t.2.re ∧ t.2.re < 1 ∧ (τ ≠ τ₀ → -1 / 2 < t.2.re)) ∧ pc (withUnitShift ((Y τ₀).bind orb)) s₀ ≤ (bxF ((Y τ₀).bind orb)).count (0, -s₀) ∧
    ∀ p X : ι → ArchimedeanParameterMultiset, (∀ τ, IsSymmetricInOpenHalfStrip (p τ) ∧ IsSymmetricInOpenHalfStrip (X τ) ∧ pR (X τ) = pR (tR (D τ) (p τ))) → ∀ s : ℂ,
      (1 / 2 ≤ s.re → ∑ τ, pc (tR (A τ) (p τ)) s + (tR {(0, -s₀)} (p τ₀)).count (0, -s) ≤ ∑ τ, pc (tR (C τ) (X τ)) s + ∑ τ, (tR ((Y τ).bind orb) (p τ)).count (0, -s)) ∧
      (s.re ≤ 1 / 2 → ∑ τ, pc (dualParameter (tR (A τ) (p τ))) (1 - s) + (tR {(0, -s₀)} (p τ₀)).count (0, -s) ≤ ∑ τ, pc (dualParameter (tR (C τ) (X τ))) (1 - s) + ∑ τ, (tR ((Y τ).bind orb) (p τ)).count (0, -s))
def RankinSelbergFinitePartsExist : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (m : ℕ) (ν : Measure (GL (Fin m) ℝ)) (h0 : 0 < m) φ hφ (S : Finset (Pl k)) M a b κ' (sh : G k (m + 1) → ℂ) a₁ b₁,
  (∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) → NuK ν → WhittakerRays.IsUnramifiedCharacterOff (1 : k) S → IsSphericalWhittakerOff 1 S a sh → IsWhittakerTypeWeight S 1 a₁ → IsWhittakerTypeWeight S (-1) b₁ → (∀ u ∉ S, (b u).card = m ∧ (0 : ℂ) ∉ b u) → ∃ ZA ZB za zb, ZetaIntegralFiniteParts₃ A ν h0 φ hφ S M b κ' sh a₁ b₁ ZA ZB ∧ IsFiniteExponentialSum za ∧ IsFiniteExponentialSum zb ∧
    ∀ Λ Λ', EuR S (fun u => ten (a u) (b u)) Λ → EuR S (fun u => ten ((a u).map (·⁻¹)) ((b u).map (·⁻¹))) Λ' → ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → ZA s = za s * Λ s ∧ ZB s = zb s * Λ' s
def ConverseForIsobaricSum : Prop := InE fun F K _ _ _ _ _ _ _ _ P T κ => 1 < Module.finrank ℚ F → ∀ S (mm : Multiset (ℝ × Form F × Sys F)) (R : (F →+* ℂ) → ArchimedeanParameterMultiset) (n : ℕ), MembersHaveParameters mm S → 2 ≤ n →
  (∀ v ∉ S, (shiftedSatakeUnion mm v).card = n ∧ ∀ z ∈ shiftedSatakeUnion mm v, (q v ^ 2)⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ q v ^ 2) → (∀ τ, IsSignSymmetricList (R τ) ∧ pR (R τ) = pR (lsm mm P τ)) →
  (∀ S₁ ⊇ S, IsGoodRamificationSet K T S₁ → ∀ (φ : Form F) b, φ.n + 1 = 2 * n → φ.IsTemperedAtAlmostAllPlaces → Par φ S₁ b → O2 S₁ (ArchimedeanConverse.dbl κ (shiftedSatakeUnion mm)) b fun τ => tR (R τ) (P φ τ)) → ∀ τ s, (R τ).count (0, -s) ≤ pc (lsm mm P τ) s
def St_main : Prop := InE fun F K _ _ _ _ _ _ _ _ P T κ => ∀ S (c d φ : Form F) a b e, IsGoodRamificationSet K T S → Par c S a → Par d S b → Par φ S e → c.IsTemperedAtAlmostAllPlaces → d.IsTemperedAtAlmostAllPlaces → c.n * d.n < φ.n →
  ∃ X : (F →+* ℂ) → ArchimedeanParameterMultiset, (∀ τ, IsSymmetricInOpenHalfStrip (X τ) ∧ pR (X τ) = pR (tR (P d τ) (P φ τ))) ∧ O2 S (ArchimedeanConverse.dbl κ fun u => ten (a u) (b u)) e fun τ => tR (P c τ) (X τ)
def TrivialZerosOfPartialLFunction : Prop := InE fun F _ _ _ _ _ _ _ _ _ P T κ => ∀ S (e : Form F) a, T ⊆ S → Par e S a → (∀ u : ℝ, ¬ (∀ v ∉ S, a v = {qs v (u * I)}) ∧ ¬ ∀ v ∉ S, (a v).map (· * κ v) = {qs v (u * I)}) →
  ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ IsEuler S (fun v => eulerFactorPolynomial (ArchimedeanConverse.dbl κ a v)) H ∧ ∀ s, ((∑ τ, pc (P e τ) s : ℕ) : ℕ∞) ≤ analyticOrderAt H s
def St_th : Prop := InE fun F K _ _ _ _ _ _ _ _ P T κ => ∀ S (Θ φ : Form F) t e (y : ℝ), IsGoodRamificationSet K T S → Par Θ S t → Par φ S e → Θ.IsTemperedAtAlmostAllPlaces → (∀ τ, ∀ x ∈ P Θ τ, x.2.re = 0) → Θ.n < φ.n →
  O2 S (ArchimedeanConverse.dbl κ fun u => (t u).map (· * ((q u ^ y : ℝ) : ℂ))) e fun τ => tR (shR (P Θ τ) y) (P φ τ)
def RealParameterRealisedByLowRankForm : Prop := InE fun F _ _ _ _ _ _ _ _ _ P _ _ => ∀ τ (i : ℤ) (y : ℝ), ∃ Θ : Form F, Θ.n ≤ 2 ∧ Θ.IsTemperedAtAlmostAllPlaces ∧ (∀ τ', ∀ x ∈ P Θ τ', x.2.re = 0) ∧ P Θ τ = orb (i, y * I)
def St_top : Prop := InE fun F _ _ _ _ _ _ _ _ _ P _ _ => 1 < Module.finrank ℚ F → ∀ c : Form F, c.IsTemperedAtAlmostAllPlaces → ∀ τ, ∀ x ∈ P c τ, -1 / 4 < x.2.re
def RealParametersOfLiftsAndBaseChange : Prop := LiftsAndProducts → PrimeInduction → PrimeBaseChange → ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], 1 < Module.finrank ℚ F → HalfIntegralAtInfinity F
def ExponentsAdditiveHalfIntegral : Prop := ExponentsAddAndHalfIntegral
def St_R3 : Prop := LastR3
def St_W2 : Prop := LastW2

end GeneralLinearForms.GammaPoleCount
