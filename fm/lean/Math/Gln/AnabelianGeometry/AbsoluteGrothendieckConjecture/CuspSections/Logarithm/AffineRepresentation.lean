import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Logarithm.WeightVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.DerivativeNaturality.Main
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
  Filter Topology Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem log_dvd_of_tendsto {X : Type} {l : Filter X} (g : X → ℤ_[p]) (a : ℤ_[p])
    (h : Tendsto g l (𝓝 a)) (k : ℕ) : ∀ᶠ x in l, (p : ℤ_[p]) ^ k ∣ g x - a := by
  have hε : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  filter_upwards [Metric.tendsto_nhds.1 h _ hε] with x hx
  rw [dist_eq_norm] at hx
  have := (PadicInt.norm_le_pow_iff_mem_span_pow (g x - a) k).1 hx.le
  exact Ideal.mem_span_singleton.1 this

theorem log_chi_mul (σ τ : padicInertiaSubgroup p) : inertiaCyclotomicCharVal p (σ * τ) = inertiaCyclotomicCharVal p σ * inertiaCyclotomicCharVal p τ := by
  simp [inertiaCyclotomicCharVal]

theorem log_chi_near (k : ℕ) : ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), (p : ℤ_[p]) ^ k ∣ inertiaCyclotomicCharVal p σ - 1 := by
  have hc : Continuous fun σ : padicInertiaSubgroup p => inertiaCyclotomicCharVal p σ := inertiaCyclotomicChar_cont
  have h1 : inertiaCyclotomicCharVal p (1 : padicInertiaSubgroup p) = 1 := by simp [inertiaCyclotomicCharVal]
  have := hc.tendsto 1
  rw [h1] at this
  exact log_dvd_of_tendsto p _ 1 this k

def affineQuadraticRep (κ : padicInertiaSubgroup p → ℤ_[p]) : padicInertiaSubgroup p → Matrix (Fin 3) (Fin 3) ℤ_[p] := fun σ =>
  !![1, 0, 0; κ σ, inertiaCyclotomicCharVal p σ, 0; κ σ ^ 2, 2 * κ σ * inertiaCyclotomicCharVal p σ, inertiaCyclotomicCharVal p σ ^ 2]
def log_B2 (κ : padicInertiaSubgroup p → ℤ_[p]) : padicInertiaSubgroup p → Matrix (Fin 2) (Fin 2) ℤ_[p] := fun σ =>
  !![1, 0; κ σ, inertiaCyclotomicCharVal p σ]
def log_B1 : padicInertiaSubgroup p → Matrix (Fin 1) (Fin 1) ℤ_[p] := fun _ => 1

variable {Hr : Subgroup (padicInertiaSubgroup p)} {κ : padicInertiaSubgroup p → ℤ_[p]}

theorem isContinuousPadicRep_affineQuadraticRep (hκ : ∀ σ ∈ Hr, ∀ τ ∈ Hr, κ (σ * τ) = κ σ + inertiaCyclotomicCharVal p σ * κ τ)
    (hκc : ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ Hr → (p : ℤ_[p]) ^ k ∣ κ σ) :
    isContinuousPadicRep p Hr (affineQuadraticRep p κ) := by
  constructor
  · intro σ hσ τ hτ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [affineQuadraticRep, Matrix.mul_apply, Fin.sum_univ_three, hκ σ hσ τ hτ, log_chi_mul] <;> ring
  · intro k
    filter_upwards [hκc k, log_chi_near p k] with σ h1 h2 hσ i j
    have h1 := h1 hσ
    have h3 : (p : ℤ_[p]) ^ k ∣ inertiaCyclotomicCharVal p σ ^ 2 - 1 := by
      have : inertiaCyclotomicCharVal p σ ^ 2 - 1 = (inertiaCyclotomicCharVal p σ - 1) * (inertiaCyclotomicCharVal p σ + 1) := by ring
      rw [this]; exact Dvd.dvd.mul_right h2 _
    have h4 : (p : ℤ_[p]) ^ k ∣ κ σ ^ 2 := Dvd.dvd.pow h1 (by norm_num)
    have h5 : (p : ℤ_[p]) ^ k ∣ 2 * κ σ * inertiaCyclotomicCharVal p σ :=
      Dvd.dvd.mul_right (Dvd.dvd.mul_left h1 _) _
    fin_cases i <;> fin_cases j <;> simp [affineQuadraticRep, h1, h2, h3, h4, h5]

theorem log_B2_rep (hκ : ∀ σ ∈ Hr, ∀ τ ∈ Hr, κ (σ * τ) = κ σ + inertiaCyclotomicCharVal p σ * κ τ)
    (hκc : ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ Hr → (p : ℤ_[p]) ^ k ∣ κ σ) :
    isContinuousPadicRep p Hr (log_B2 p κ) := by
  constructor
  · intro σ hσ τ hτ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [log_B2, Matrix.mul_apply, Fin.sum_univ_two, hκ σ hσ τ hτ, log_chi_mul]
  · intro k
    filter_upwards [hκc k, log_chi_near p k] with σ h1 h2 hσ i j
    have h1 := h1 hσ
    fin_cases i <;> fin_cases j <;> simp [log_B2, h1, h2]

theorem log_B1_rep : isContinuousPadicRep p Hr (log_B1 p) := by
  constructor
  · intro σ _ τ _
    simp [log_B1]
  · intro k
    exact Eventually.of_forall fun σ _ i j => by simp [log_B1]

end
end AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂
