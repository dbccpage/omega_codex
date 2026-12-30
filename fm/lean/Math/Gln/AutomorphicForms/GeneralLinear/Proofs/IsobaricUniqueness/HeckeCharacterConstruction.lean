import Gln.AutomorphicForms.GeneralLinear.IsobaricUniqueness.IdeleOrders
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.DeterminantMap

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric Topology
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.IsobaricHeckeCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.IsobaricUniqueness

variable {k : Type} [Field k] [NumberField k]

def P (μ : Pl k → ℂ) (ord : Pl k → (Ad k)ˣ → ℤ) (x : (Ad k)ˣ) : ℂ := ∏ᶠ v, μ v ^ ord v x

def chi (μ : Pl k → ℂ) (ord : Pl k → (Ad k)ˣ → ℤ) (ar : (Ad k)ˣ → ℂ) (m : ℕ) (x : (Ad k)ˣ) : ℂ :=
  P μ ord x / ar x ^ m

section
variable {μ : Pl k → ℂ} {ord : Pl k → (Ad k)ˣ → ℤ} {ar : (Ad k)ˣ → ℂ} {m : ℕ}

theorem P_fin (hfin : ∀ x, {v | ord v x ≠ 0}.Finite) (x : (Ad k)ˣ) :
    (Function.mulSupport fun v => μ v ^ ord v x).Finite := by
  refine (hfin x).subset fun v hv h0 => hv ?_
  show μ v ^ ord v x = 1
  rw [h0, zpow_zero]

theorem P_mul (hμ : ∀ v, μ v ≠ 0) (hmul : ∀ v x y, ord v (x * y) = ord v x + ord v y)
    (hfin : ∀ x, {v | ord v x ≠ 0}.Finite) (x y : (Ad k)ˣ) : P μ ord (x * y) = P μ ord x * P μ ord y := by
  unfold P
  rw [← finprod_mul_distrib (P_fin hfin x) (P_fin hfin y)]
  congr 1; funext v
  rw [hmul, zpow_add₀ (hμ v)]

theorem P_one_of {y : (Ad k)ˣ} (hy : ∀ v, ord v y = 0) : P μ ord y = 1 := by
  simp [P, hy]

theorem P_norm (hμ : ∀ v, ‖μ v‖ = 1) (x : (Ad k)ˣ) : ‖P μ ord x‖ = 1 := by
  unfold P
  refine finprod_induction (fun z : ℂ => ‖z‖ = 1) (by simp) (fun a b ha hb => by rw [norm_mul, ha, hb, one_mul])
    fun v => by rw [norm_zpow, hμ v, one_zpow]

theorem P_cont (hμ : ∀ v, μ v ≠ 0) (hmul : ∀ v x y, ord v (x * y) = ord v x + ord v y)
    (hfin : ∀ x, {v | ord v x ≠ 0}.Finite) (hopen : IsOpen {x : (Ad k)ˣ | ∀ v, ord v x = 0}) :
    Continuous (P μ ord) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hO : IsOpen {y : (Ad k)ˣ | ∀ v, ord v (x⁻¹ * y) = 0} :=
    hopen.preimage (continuous_const.mul continuous_id)
  have hx : x ∈ {y : (Ad k)ˣ | ∀ v, ord v (x⁻¹ * y) = 0} := by
    intro v
    simp only [inv_mul_cancel]
    have := hmul v 1 1
    rw [one_mul] at this
    omega
  have hev : ∀ᶠ y in 𝓝 x, (fun _ => P μ ord x) y = P μ ord y := by
    filter_upwards [hO.mem_nhds hx] with y hy
    have e : y = x * (x⁻¹ * y) := by group
    rw [e, P_mul hμ hmul hfin, P_one_of hy, mul_one]
  exact continuousAt_const.congr hev

theorem ar_ne (harn : ∀ x, ‖ar x‖ = 1) (x : (Ad k)ˣ) : ar x ≠ 0 := by
  intro h; have := harn x; rw [h, norm_zero] at this; exact zero_ne_one this

theorem chi_mul (hμ : ∀ v, μ v ≠ 0) (hmul : ∀ v x y, ord v (x * y) = ord v x + ord v y)
    (hfin : ∀ x, {v | ord v x ≠ 0}.Finite) (harm : ∀ x y, ar (x * y) = ar x * ar y) (x y : (Ad k)ˣ) :
    chi μ ord ar m (x * y) = chi μ ord ar m x * chi μ ord ar m y := by
  unfold chi
  rw [P_mul hμ hmul hfin, harm, mul_pow, mul_div_mul_comm]

theorem chi_norm (hμ : ∀ v, ‖μ v‖ = 1) (harn : ∀ x, ‖ar x‖ = 1) (x : (Ad k)ˣ) : ‖chi μ ord ar m x‖ = 1 := by
  unfold chi
  rw [norm_div, norm_pow, P_norm hμ, harn, one_pow, div_one]

theorem chi_cont (hμ : ∀ v, μ v ≠ 0) (hmul : ∀ v x y, ord v (x * y) = ord v x + ord v y)
    (hfin : ∀ x, {v | ord v x ≠ 0}.Finite) (hopen : IsOpen {x : (Ad k)ˣ | ∀ v, ord v x = 0})
    (harc : Continuous ar) (harn : ∀ x, ‖ar x‖ = 1) : Continuous (chi μ ord ar m) :=
  (P_cont hμ hmul hfin hopen).div (harc.pow m) fun x => pow_ne_zero _ (ar_ne harn x)

end

end GeneralLinearForms.Proofs₂.IsobaricHeckeCharacter
