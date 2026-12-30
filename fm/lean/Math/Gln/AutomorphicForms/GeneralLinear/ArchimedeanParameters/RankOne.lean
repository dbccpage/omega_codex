import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ReducedGammaFactors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker

def St_c1 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (ξ : GL (Fin 1) 𝕜 → ℂ) (x : CharacterEntry), (∀ s t, ξ (s * t) = ξ s * ξ t) → ξ 1 = 1 →
  InfAt (MonoidHom.id _) ξ {rA 𝕜 x} → HasAntiholomorphicInfinitesimalCharacter (MonoidHom.id _) ξ {rB 𝕜 x} → (∀ t, ξ t = ch x (dt t)) ∨ (dd 𝕜 = 1 ∧ ∀ t, ξ t = ch (x + (1, 0)) (dt t))
def St_c2 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (x : CharacterEntry), dd 𝕜 = 1 →
  ¬ ∀ s, ArchimedeanConverse.pL 𝕜 ([x] : List CharacterEntry) s * ArchimedeanConverse.reducedGammaFactorProd 𝕜 ([x + (1, 0)] : List CharacterEntry) s = ArchimedeanConverse.pL 𝕜 ([x + (1, 0)] : List CharacterEntry) s * ArchimedeanConverse.reducedGammaFactorProd 𝕜 ([x] : List CharacterEntry) s
def RankOneListDeterminesCharacter : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (μ : Measure 𝕜) (χ : Form k) (x : ι → CharacterEntry), IsSelfDualMeasure μ → χ.n = 1 → Eigen χ →
  IsArchimedeanParameterList μ A χ (fun i => [x i]) → ∀ i (t : GL (Fin χ.n) 𝕜) g, χ.φ (g * jA A i t) = ch (x i) (dt t) * χ.φ g
def TwistShiftsInfinitesimalCharacter : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (H : Type) [Group H] (j : GL (Fin n) 𝕜 →* H) (δ : H →* 𝕜ˣ) (x : CharacterEntry) (w : H → ℂ) (l : Multiset ℂ), (∀ y, δ (j y) = dt y) →
  (InfAt j w l → InfAt j (fun g => w g * ch x (δ g)) (l.map (· + rA 𝕜 x))) ∧ (HasAntiholomorphicInfinitesimalCharacter j w l → HasAntiholomorphicInfinitesimalCharacter j (fun g => w g * ch x (δ g)) (l.map (· + rB 𝕜 x)))

end GeneralLinearForms.ArchimedeanParameters
