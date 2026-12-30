import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ModerateGrowth.LevelSplitting

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ModerateGrowthBound₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem fin_bd {α : Type*} (t : Finset α) (Cx : α → ℝ) (rx : α → ℕ) (x : α) (hx : x ∈ t) (T : ℝ) (T1 : 1 ≤ T) :
    |Cx x| * T ^ rx x ≤ (∑ z ∈ t, |Cx z|) * T ^ t.sup rx :=
  mul_le_mul (Finset.single_le_sum (f := fun z => |Cx z|) (fun _ _ => abs_nonneg _) hx)
    (pow_le_pow_right₀ T1 (Finset.le_sup hx)) (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem num (N Cκ C T D h : ℝ) (r R c : ℕ) (ν : ℝ) (h1 : N ≤ Cκ * ν ^ r) (ν0 : 0 ≤ ν) (νT : ν ≤ T) (T1 : 1 ≤ T)
    (h2 : |Cκ| * T ^ r ≤ C * T ^ R) (C0 : 0 ≤ C) (TB : T ≤ D * h ^ c) : N ≤ C * D ^ R * h ^ (c * R) :=
  calc N ≤ Cκ * ν ^ r := h1
    _ ≤ |Cκ| * T ^ r := mul_le_mul (le_abs_self _) (pow_le_pow_left₀ ν0 νT _) (by positivity) (abs_nonneg _)
    _ ≤ C * T ^ R := h2
    _ ≤ C * (D * h ^ c) ^ R := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans T1) TB R) C0
    _ = C * D ^ R * h ^ (c * R) := by rw [mul_pow, ← pow_mul]; ring

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem tb (H : AdelicHeightRules k n) (c : ℕ)
    (hc2 : ∀ γ (x : Fin n → ℝ) j, |x j| ≤ c * Real.log (hh (rat γ * dg fun j => zr k (x j) : G k n)))
    (B : ℝ) (g a κ κ₀ : G k n) (γ : GL (Fin n) k) (x : Fin n → ℝ) (ha : a = dg fun i => zr k (x i))
    (hκd : κ = a⁻¹ * (rat γ * g)) (kB : hh κ ≤ B) (k0 : hh κ₀ ≤ B) :
    hh (a * κ * κ₀⁻¹) ≤ (3 * B ^ c * B * B) * hh g ^ c := by
  have g1 : 1 ≤ hh g := (H.one g).1
  have k1 : 1 ≤ hh κ := (H.one κ).1
  have B1 : 1 ≤ B := k1.trans kB
  have B0 : 0 ≤ B := zero_le_one.trans B1
  have k0B : hh κ₀⁻¹ ≤ B := by rw [(H.one κ₀).2.1]; exact k0
  have w1 : 1 ≤ hh (rat γ⁻¹ * a) := (H.one _).1
  have wg : hh (rat γ⁻¹ * a) ≤ hh g * B := by
    have : rat γ⁻¹ * a = g * κ⁻¹ := by rw [hκd, map_inv]; group
    rw [this]
    refine ((H.one g).2.2.2 κ⁻¹).trans ?_
    rw [(H.one κ).2.1]
    exact mul_le_mul_of_nonneg_left kB (zero_le_one.trans g1)
  have aB : hh a ≤ 3 * (hh g * B) ^ c := by
    have h0 : 0 ≤ (c : ℝ) * Real.log (hh (rat γ⁻¹ * a)) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg w1)
    have h3 : hh a ≤ 3 * Real.exp ((c : ℝ) * Real.log (hh (rat γ⁻¹ * a))) := by
      have := H.zr x _ h0 (fun j => by rw [ha]; exact hc2 γ⁻¹ x j)
      rwa [← ha] at this
    refine h3.trans ?_
    rw [Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans_le w1)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans w1) wg c) (by norm_num)
  have hg0 : 0 ≤ hh g := zero_le_one.trans g1
  calc hh (a * κ * κ₀⁻¹) ≤ hh (a * κ) * hh κ₀⁻¹ := (H.one _).2.2.2 _
    _ ≤ (hh a * hh κ) * hh κ₀⁻¹ := mul_le_mul_of_nonneg_right ((H.one _).2.2.2 _) (zero_le_one.trans (H.one _).1)
    _ ≤ (3 * (hh g * B) ^ c * B) * B :=
        mul_le_mul (mul_le_mul aB kB (zero_le_one.trans k1) (by positivity)) k0B (zero_le_one.trans (H.one _).1) (by positivity)
    _ = (3 * B ^ c * B * B) * hh g ^ c := by rw [mul_pow]; ring

end GeneralLinearForms.GodementJacquet.ModerateGrowthBound₂
