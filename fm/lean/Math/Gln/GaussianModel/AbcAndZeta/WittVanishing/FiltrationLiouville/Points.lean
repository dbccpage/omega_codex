import Gln.ForMathlib.WittJet.Basic
import Gln.GaussianModel.AbcAndZeta.WittVanishing.JetDuality.Block
import Gln.GaussianModel.AbcAndZeta.WittVanishing.Interpolant.Fractions
import Gln.GaussianModel.AbcAndZeta.WittVanishing.FractionHeight.TaylorCoefficients
import Gln.GaussianModel.AbcAndZeta.WittVanishing.FiltrationLiouville.UniformModel
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Discrete NumberField DigitHeight DigitWeight WittJet Finset FiltrationCone RealFiltration
  MetricLattice
open scoped NNReal

noncomputable section

namespace WittVanishing

structure JetScales {F : Type} [Field F] [NumberField F] (R : Subring (𝓞 F)) (n : ℕ) {C : Type}
    [Fintype C] (dep : C → ℕ) extends HeightScales F n where
  u : ℕ
  log_eq : Real.log u = J
  Q : ℕ
  Q_le : Q ≤ toHeightScales.W
  errorRatio : ℕ
  exists_errorRatio_eq : ∃ j : ℕ, errorRatio = 2 ^ j
  smallInterpolants₂ : toHeightScales.SmallInterpolants R
  nonempty : Nonempty C
  depth_mem : ∀ c, dep c ∈ Set.Icc 1 n
  mul_le_errorRatio : 2 ^ 126 * (Fintype.card (WittIndex dep) * n) ^ 2 ≤ errorRatio
  pow_le : errorRatio ^ (20 * Fintype.card (WittIndex dep)) ≤ Q

namespace JetScales

variable {F : Type} [Field F] [NumberField F] {R : Subring (𝓞 F)} {n : ℕ} {C : Type} [Fintype C]
  {dep : C → ℕ} (X : JetScales R n dep)

include X in
theorem nonempty_wittIndex : Nonempty (WittIndex dep) :=
  X.nonempty.map fun c => ⟨c, 0, (X.depth_mem c).1⟩

theorem card_le_errorRatio : 1000 * Fintype.card (WittIndex dep) ≤ X.errorRatio := by
  grw [← X.mul_le_errorRatio, ← Nat.le_self_pow two_ne_zero, ← X.depth_pos.nat_succ_le]
  lia

theorem mul_sq_le_errorRatio : 100 * (Fintype.card (WittIndex dep) * n ^ 2) ≤ X.errorRatio := by
  grw [← X.mul_le_errorRatio, mul_pow, ← Nat.le_self_pow two_ne_zero (Fintype.card _)]
  lia

theorem thousand_le_errorRatio : 1000 ≤ X.errorRatio := by
  linarith [X.card_le_errorRatio, @Fintype.card_pos _ _ X.nonempty_wittIndex]

theorem errorRatio_pow_le {j : ℕ} (hj : j ≤ 20 * Fintype.card (WittIndex dep)) :
    X.errorRatio ^ j ≤ X.Q :=
  (Nat.pow_le_pow_right (by linarith [X.thousand_le_errorRatio]) hj).trans X.pow_le

theorem errorRatio_le : X.errorRatio ≤ X.Q := by
  simpa using X.errorRatio_pow_le (j := 1) (by lia [@Fintype.card_pos _ _ X.nonempty_wittIndex])

abbrev baseError : ℕ := X.errorRatio ^ (3 * Fintype.card (WittIndex dep))

theorem one_le_Q : (1 : ℝ≥0) ≤ X.Q :=
  mod_cast by linarith [X.errorRatio_le, X.thousand_le_errorRatio]

instance {m} [X.scales.IsBoundedBy X.W m] : X.scales.IsBoundedBy X.Q m :=
  X.scales.boundedBy_of_nonneg_of_le (x := X.W) (mod_cast X.Q_le)

instance {m} [X.scales.IsBoundedBy X.Q m] : X.scales.IsBoundedBy X.errorRatio m :=
  X.scales.boundedBy_of_nonneg_of_le (x := X.Q) (mod_cast X.errorRatio_le)

instance {m} [X.scales.IsBoundedBy X.errorRatio m] :
    X.scales.IsBoundedBy (Fintype.card (WittIndex dep)) m :=
  X.scales.boundedBy_of_nonneg_of_le (x := X.errorRatio)
    (mod_cast by linarith [X.card_le_errorRatio])

include X in
theorem depth_le (β : WittIndex dep) : blockDepth dep β ≤ n :=
  (blockDepth_le β).trans (X.depth_mem β.1).2

theorem three_le_u : 3 ≤ X.u :=
  mod_cast (X.scales.le_monomial : (3 : ℝ) ≤ X.J).trans
    (X.log_eq.ge.trans (Real.log_le_self X.u.cast_nonneg))

theorem u_ne_zero : X.u ≠ 0 := by linarith [X.three_le_u]

abbrev firstWittCoord (c : C) : WittIndex dep := ⟨c, 0, (X.depth_mem c).1⟩

abbrev blockDigitWeight (_ : JetScales R n dep) := ofBlocks n (blockDepth dep)

variable [DecidableEq C] (k : Stage F)

def randomBoundedIntegerTupleNoise := (X.exists_independent_mem_ball (FractionHeight.LowExponent X.smallInterpolants₂.Variable
  (X.W ^ 3) n ⊕ WittIndex dep ⊕ WittIndex dep) (.const ())).choose

def smallIntegers := X.randomBoundedIntegerTupleNoise.restrict .inr

theorem noise_entry_mem_logHouseBall_bot (ω α) : X.randomBoundedIntegerTupleNoise ω α ∈ Subring.logHouseBall ⊥ (X.U / 2) :=
  (X.exists_independent_mem_ball _ (.const ())).choose_spec.2.1 ω α

theorem smallIntegers_mem (ω α) : X.smallIntegers ω α ∈ Subring.logHouseBall ⊥ (X.U / 2) :=
  X.noise_entry_mem_logHouseBall_bot ω _

theorem independent_smallIntegers : Independent (X.randomBoundedIntegerTupleNoise.restrict .inl) X.smallIntegers := by
  obtain ⟨-, -, -, parts⟩ : _ ∧ _ ∧ _ ∧ ∀ P : _ → Prop,
      Independent (fun ω (b : {b // P b}) => X.randomBoundedIntegerTupleNoise ω b.1) fun ω
        (b : {b // ¬P b}) => X.randomBoundedIntegerTupleNoise ω b.1 :=
    (X.exists_independent_mem_ball _ (.const ())).choose_spec
  exact (parts (·.isLeft)).comp (fun x e => x ⟨.inl e, rfl⟩) fun x α => x ⟨.inr α, by simp⟩

def linePoint (β : WittIndex dep) (c N : 𝓞 F) : X.Cone :=
  X.digitPoint (fun _ : Unit => low n (blockDepth dep β))
    fun ω _ => c * X.smallIntegers ω (.inl β) + N * X.smallIntegers ω (.inr β)

def weightPoint (b : WittIndex dep → ℝ≥0) : X.Cone :=
  X.smallIntegers.point (X.blockDigitWeight 0 b)

abbrev modelDigits (z : C → ℤ_[k.2.p]) (a b : WittIndex dep → ℝ≥0) :=
  X.digitFiltrationModP k (X.blockDigitWeight a b ·)
    (shear (PadicInt.toZModPow k.1 <| z ·.1) ∘ X.smallIntegers.uniformModel k)

end JetScales

end WittVanishing
