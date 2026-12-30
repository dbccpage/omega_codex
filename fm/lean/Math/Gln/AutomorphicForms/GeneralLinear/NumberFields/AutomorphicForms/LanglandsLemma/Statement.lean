import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.FirstBlockHecke
import Gln.AutomorphicForms.GeneralLinear.KernelsHeckeCharacters.SmoothingKernels

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}
def Egn (a : Sys k) (Φ : G k n → ℂ) : Prop := Φ ≠ 0 ∧ (∃ r, HasModerateGrowthOfOrder r Φ) ∧ IsInvariantRationalUnipotentFromRow n Φ ∧ ∀ᶠ v in cofinite, Sat v Φ (a v)
variable [AdeleTopologyProperties k]
structure ModerateGrowthLevelVector (S : Finset (Pl k)) (b : Sys k) (ω : (Ad k)ˣ →* ℂ) (e : G k n → ℂ) : Prop where
  mg : HasModerateGrowthOfOrder 0 e
  sp : In ω S b e
  lev : ∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M e
  rd : IsRapidlyDecreasingOnBands e
end

def SmoothedCuspidalRapidDecay : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m r : ℕ) M (α : G k m → ℝ) (F : G k m → ℂ), 0 < m → KernelsHeckeCharacters.Ker M α → HasModerateGrowthOfOrder r F → HasModerateGrowthOfOrder r (cv α F) ∧ (IsCuspidalFunction₂ F → IsRapidlyDecreasingOnBands (cv α F))
def BandConvolutionSelfAdjoint : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m r : ℕ) M (α : G k m → ℝ) (z : (Ad k)ˣ) (w : ℝ) (c c' : ℂ) (F H : G k m → ℂ), 0 < m → KernelsHeckeCharacters.Ker M α → 0 < w →
  lnd (blockScalarDiagonal m z : G k m) = -w → HasModerateGrowthOfOrder r F → IsInvariantRationalUnipotentFromRow m F → Continuous H → IsInvariantRationalUnipotentFromRow m H → IsRapidlyDecreasingOnBands H → c * c' = 1 →
  (∀ g, F (blockScalarDiagonal m z * g) = c * F g ∧ H (blockScalarDiagonal m z * g) = c' * H g) → ∫ g, cv α F g * H g ∂mb k m w = ∫ g, F g * cv α H g ∂mb k m w
def SmoothedEigenformTwists : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) h φ hφ M (α : G k m → ℝ) (y : ℂ), Eigen ⟨m, h, φ, hφ⟩ → IsModulus₂ Set.univ M → KernelsHeckeCharacters.Ker M α → ∃ S b ω, IsChar ω ∧
  ModerateGrowthLevelVector S b ω fun g => cv α (cv α fun x => φ x * exp (y * lnd x)) g * exp (-(y.re : ℂ) * lnd g)
def TwistedEigenformNonvanishingPairing : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m r : ℕ) (z : (Ad k)ˣ) (w : ℝ) (c : ℂ) (D : G k m → ℂ), 0 < m → 0 < w → lnd (blockScalarDiagonal m z : G k m) = -w → HasModerateGrowthOfOrder r D →
  IsCuspidalFunction₂ D → D ≠ 0 → (∀ g, D (blockScalarDiagonal m z * g) = c * D g) → ∃ (y : ℝ) (S : Finset (Pl k)) (b : Sys k) (ω : (Ad k)ˣ →* ℂ) (e : G k m → ℂ),
    CentralExponentRelation m 0 z c w y ω ∧ ModerateGrowthLevelVector S b ω e ∧ ∫ g, D g * exp (-(y : ℂ) * lnd g) * e (transposeInverse₃ g) ∂mb k m w ≠ 0
def DescentSatakeParameters : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (i l r : ℕ) z c w y ω (Θ : G k (i + l) → ℂ) (e : G k i → ℂ) S b v a, CentralExponentRelation i l z c w y ω → HasModerateGrowthOfOrder r Θ → PP z c Θ →
  ModerateGrowthLevelVector S b ω e → v ∉ S → Sat v Θ a → (dn w y e Θ ≠ 0 → (b v).map (· * ((q v ^ (-y) : ℝ) : ℂ)) ≤ a) ∧
    ((b v).map (· * ((q v ^ (-y) : ℝ) : ℂ)) ≤ a → Sat v (dn w y e Θ) (a - (b v).map (· * ((q v ^ (-y) : ℝ) : ℂ))))
def LanglandsLemmaDescentStep : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (i l r : ℕ) z c (w y : ℝ) ω (Θ : G k (i + l) → ℂ) (e : G k i → ℂ) S b v ϖ, CentralExponentRelation i l z c w y ω → HasModerateGrowthOfOrder r Θ → PP z c Θ →
  ModerateGrowthLevelVector S b ω e → v ∉ S → (∀ κ ∈ KO v (i + l), ∀ g, Θ (g * finitePlaceEmbedding v κ) = Θ g) → Unif v ϖ → ∀ p ≤ i, ∀ d,
    ∑ᶠ h ∈ MulAction.orbit (KO v i) ((blockScalarDiagonal p ϖ : GL (Fin i) (v.adicCompletion k)) : _ ⧸ KO v i), dn w y e (fun g => Θ (g * bl (finitePlaceEmbedding v h.out) 1)) d =
      ((q v ^ (-(y + l / 2) * p) : ℝ) : ℂ) * (√(q v) : ℂ) ^ (p * (i - p)) * (b v).esymm p * dn w y e Θ d
def CuspidalEigenformCompleteness₂ : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (h : 0 < m) (D : G k m → ℂ), Continuous D → IsCuspidalFunction₂ D →
  (∀ a b : ℝ, IntegrableOn D {g | lnd g ∈ Set.Icc a b} (qm k m m)) →
  (∀ φ hφ (a b : ℝ), Eigen (⟨m, h, φ, hφ⟩ : Form k) → ∫ g in {g | lnd g ∈ Set.Icc a b}, D g * φ g ∂qm k m m = 0) → D = 0
def ConstantTermScalarEigenfunction : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (i l : ℕ) (a : Sys k) (Φ : G k (i + l) → ℂ), 0 < i → Egn a Φ →
  ct i Φ ≠ 0 → (∀ i', 0 < i' → i' < i → ct i' Φ = 0) → ∃ (Θ : G k (i + l) → ℂ) (r : ℕ) (z : (Ad k)ˣ) (c : ℂ) (w : ℝ),
    0 < w ∧ lnd (blockScalarDiagonal i z : G k i) = -w ∧ Θ 1 ≠ 0 ∧ HasModerateGrowthOfOrder r Θ ∧ PP z c Θ ∧ IsCuspidalFunction₂ (fun x : G k i => Θ (bl x (1 : G k l))) ∧
    ∀ᶠ v in cofinite, Sat v Θ (a v)
def ShiftedCuspFormSplitting : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (i l r : ℕ) (z : (Ad k)ˣ) (c : ℂ) (w : ℝ) (a : Sys k) (Θ : G k (i + l) → ℂ),
  0 < i → 0 < w → lnd (blockScalarDiagonal i z : G k i) = -w → Θ 1 ≠ 0 → HasModerateGrowthOfOrder r Θ → PP z c Θ → IsCuspidalFunction₂ (fun x : G k i => Θ (bl x (1 : G k l))) →
  (∀ᶠ v in cofinite, Sat v Θ (a v)) → ∃ (f : Form k) (y : ℝ) (b a' : Sys k) (Ψ : G k l → ℂ), Egn a' Ψ ∧
    ∀ᶠ v in cofinite, Sat v f.φ (b v) ∧ a v = (b v).map (· * ((q v ^ (-y) : ℝ) : ℂ)) + a' v
def LanglandsIsobaricLemma : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (a : Sys k) (Φ : G k n → ℂ), Egn a Φ →
  ∃ Y : RealIsobaricSum k, ∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (a v)

end GeneralLinearForms.GodementJacquet
