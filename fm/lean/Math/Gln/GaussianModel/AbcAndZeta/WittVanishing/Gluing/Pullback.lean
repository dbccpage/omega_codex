import Gln.GaussianModel.AbcAndZeta.WittVanishing.Gluing.GluedSystem
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial NumberField WittJet WittVector Valuation Real Size

noncomputable section

namespace WittVanishing

variable {F : Type} [Field F] [NumberField F] {ι δ : Type} [Fintype ι] [Fintype δ]
  {𝒜 : Atlas (𝓞 F) ι δ} {R : OrderWithModulus F} {a s n Y : ℕ} {Λ H : ℝ} {x : ι ⊕ δ → F}

namespace Gluing

open Coord FractionVar

variable {𝒢 : Gluing 𝒜 R a s n Y Λ H x} (𝒯 : 𝒢.gluedSystem.atlas.VanishingChain n s (Y ^ 15))

local notation "q" => (Atlas.VanishingChain.p 𝒯 : ℝ) ^ (n - 1)
local notation "z" => Atlas.VanishingChain.x 𝒯 ∘ Sum.inl

local notation "E" => (n * Y ^ 2 + 1 : ℕ)

abbrev constantHom : 𝓞 F →+* WittVector 𝒯.p 𝒯.S := baseChange 𝒯.S 𝒯.σ

def frac (i : FractionVar 𝒜) : WittVector 𝒯.p 𝒯.S :=
  eval₂ (constantHom 𝒯) z (num Y (some i)) * 𝒯.x (.inr ())

abbrev evalFrac :
    MvPolynomial (FractionVar 𝒜) (𝓞 F) → WittVector 𝒯.p 𝒯.S := eval₂ (constantHom 𝒯) (frac 𝒯)

abbrev atlasPoint : ι ⊕ δ → WittVector 𝒯.p 𝒯.S := frac 𝒯 ∘ .extended ∘ Sum.map .inl .inl

abbrev commonMultipleFrac (j : 𝒜.J) : WittVector 𝒯.p 𝒯.S := frac 𝒯 (.extended (.inl (.inr j)))

variable {𝒯} {j : 𝒜.J} {G : 𝒯.S} {g : BoundedValuation 𝒯.K n 𝒯.x}

theorem isIsobaricBelow_frac (i) :
    (frac 𝒯 i).IsIsobaricBelow (valuesWeightLE 𝒯.K n 𝒯.x) n (Y ^ 3) := by
  have num_mem := isIsobaricBelow_eval₂ (n := n) (x := 𝒯.x) 𝒯.σ .inl
    (totalDegree_le_of_mem_smallPolysOver (𝒢.num_mem_smallPolysOver (some i)))
  have degree_le : (2 * Y ^ 2 + 3 + 1 : ℝ) ≤ Y ^ 3 := 𝒢.magnitudes.le_monomial
  exact .mono valuesWeightLE_mono (num_mem.mul (isIsobaricBelow_valuesWeightLE _ _ _ _))
    (mod_cast degree_le)

theorem firstCoordPow_frac_mul_mem {i i'} :
    firstCoordPow n (frac 𝒯 i * frac 𝒯 i') ∈ valuesDegreeLE 𝒯.K n (Y ^ 3 + Y ^ 3) 𝒯.x :=
  coeff_pow_mem_valuesDegreeLE ((isIsobaricBelow_frac i).mul (isIsobaricBelow_frac i')) 𝒢.depth_pos

theorem mul_inverse : eval₂ (constantHom 𝒯) z (fractionDen 𝒜 Y) * 𝒯.x (.inr ()) = 1 := by
  simpa only [PolynomialSystem.den, sub_sub_cancel] using 𝒯.isPoint ()

@[simp] theorem frac_coord (l) : frac 𝒯 (coord l) = 𝒯.x (.inl l) := by
  rw [frac, num, eval₂_mul, mul_assoc, mul_inverse, mul_one, eval₂_X, Function.comp]

theorem scale_mul_denom : 𝒯.x (.inl invDenom) * frac 𝒯 denom = 1 := by
  simpa [frac, num, mul_assoc] using mul_inverse

theorem extendedDen_mul_frac (i) :
    eval₂ (constantHom 𝒯) (frac 𝒯 ∘ .extended ∘ .inl) (extendedDen 𝒜 i) * frac 𝒯
    (.extended (.inr i)) = 1 := by
  have point_eq (l) : (z) (clearedCoord (some l)) =
      (frac 𝒯 ∘ .extended ∘ .inl) l * (z) (clearedCoord none) := by
    have inverse := mul_inverse (𝒯 := 𝒯)
    simp only [frac, num, eval₂_mul, eval₂_X, Function.comp] at inverse ⊢
    linear_combination -𝒯.x (.inl (clearedCoord l)) * inverse
  rw [frac, ← mul_assoc, 𝒢.extendedDen_mul_num point_eq, mul_inverse]

theorem commonMultipleFrac_mul : commonMultipleFrac 𝒯 j *
    frac 𝒯 (.extended (.inr (.inr j))) = 1 := by
  simpa [extendedDen] using extendedDen_mul_frac (.inr j)

theorem wittSizeLE_relation (l)
    (tiny : g.v.WittSizeLE 𝒯.K n (-((Y ^ 15 : ℕ) * g.h))
    (eval₂ (constantHom 𝒯) 𝒯.x (rename .inl (𝒢.clearedRel l)))) :
    g.v.WittSizeLE 𝒯.K n (-((Y ^ 6 : ℕ) * g.h)) (evalFrac 𝒯 (𝒢.relation l)) := by
  have num_eq (i) : eval₂ (constantHom 𝒯) z (num Y (some i)) = frac 𝒯 i * eval₂ (constantHom 𝒯) z
    (fractionDen 𝒜 Y) := by
    rw [frac, mul_assoc, mul_comm (𝒯.x _), mul_inverse, mul_one]
  have rel_eq : evalFrac 𝒯 (𝒢.relation l) =
      eval₂ (constantHom 𝒯) 𝒯.x (rename .inl (𝒢.clearedRel l)) *
        𝒯.x (.inr ()) ^ (5 * partitionExponent Y) := by
    rw [eval₂_rename, 𝒢.eval₂_clearedRel num_eq, mul_right_comm, ← mul_pow, mul_inverse, one_pow,
      one_mul]
  have product :
      g.v.WittSizeLE 𝒯.K n (-((Y ^ 15 : ℕ) * g.h) + (5 * partitionExponent Y) • g.h)
        (evalFrac 𝒯 (𝒢.relation l)) :=
    rel_eq ▸ tiny.mul ((g.le _).pow _)
  have degree_le : ((Y ^ 6 : ℕ) + (5 * partitionExponent Y : ℕ) : ℝ) ≤ (Y ^ 15 : ℕ) := by
    push_cast [partitionExponent]
    exact 𝒢.magnitudes.le_monomial
  exact product.mono (by rw [nsmul_eq_mul]; nlinarith [g.nonneg])

variable (rel_le : ∀ l, g.v.WittSizeLE 𝒯.K n (-((Y ^ 15 : ℕ) * g.h))
  (eval₂ (constantHom 𝒯) 𝒯.x (rename .inl (𝒢.gluedSystem.relation l))))
include rel_le

local notation "N(" f ")" => evalFrac 𝒯 (chartProduct 𝒢 (j := j) f (some none))
local notation "T" => Atlas.VanishingChain.x 𝒯 (Sum.inl invDenom)

theorem firstCoordPow_total_pow_mul_mem_ball (hG : G ∈ valuesDegreeLE 𝒯.K n (Y ^ 6) 𝒯.x)
    {r : ℝ} (hr : 0 ≤ r) (summand_mem :
      ∀ f, firstCoordPow n (T ^ partitionExponent Y * N(f)) ^ E * G ∈ g.v.ball 𝒯.K r) :
    firstCoordPow n (𝒯.x (.inl total)) ^ E * G ∈ g.v.ball 𝒯.K r := by
  let l : Coord 𝒜 := clearedCoord (some (.inr j))
  let error := firstCoordPow n (evalFrac 𝒯 (𝒢.relation l))
  let m (f) := firstCoordPow n (T ^ partitionExponent Y * N(f))
  have total_eq : firstCoordPow n (𝒯.x (.inl total)) = error + ∑ f, m f := by
    simp [error, l, m, relation, Finset.mul_sum]
  have error_mem : error ^ E * G ∈ g.v.ball 𝒯.K r := by
    have small : error ∈ g.decayGE (Y ^ 6) :=
      (wittSizeLE_relation l (rel_le l)).firstCoordPow_mem_ball 𝒢.depth_pos
    refine ball_mono ?_ (mul_mem_ball (pow_mem_ball small E) (g.mem_ball hG))
    have nonneg : 0 ≤ (n * Y ^ 2) * (Y ^ 6 * g.h * q) := by positivity [g.nonneg]
    push_cast
    linarith
  have sum_mem : (∑ f, m f) ^ E * G ∈ g.v.ball 𝒯.K r :=
    Finset.sum_induction m (· ^ E * G ∈ g.v.ball 𝒯.K r) (fun _ _ ↦ add_pow_mul_mem_ball) (by simp)
      fun f _ ↦ summand_mem f
  rw [total_eq]
  exact add_pow_mul_mem_ball error_mem sum_mem

variable (cleared : (𝒜.chartFamily j).ClearsPoles (Y ^ 2) 𝒯.σ
    (g.comap (y := atlasPoint 𝒯) fun _ ↦ isIsobaricBelow_frac _) G)
include cleared

omit rel_le in
theorem firstCoordPow_summand_pow_mul_mem_ball {e : ℕ} (he : E * partitionExponent Y = e + 1)
    {β : ℝ} (hβ : 0 ≤ β) {f : (𝒜.chartFamily j).ChartIndex} (integer_le : ∀ o, g.v.WittSizeLE 𝒯.K n
      ((𝒢.denomExponent (partitionTerm j f o) + n - 1) * β) (evalFrac 𝒯 (𝒢.chartProduct f o))) :
    firstCoordPow n (N(f) ^ E * commonMultipleFrac 𝒯 j) * G ∈ g.v.ball 𝒯.K (e * β * q) := by
  obtain ⟨α, hα, rfl⟩ : ∃ α ≥ 0, β = α * 𝒢.θ :=
    ⟨_, div_nonneg hβ 𝒢.θ_pos.le, (div_mul_cancel₀ β 𝒢.θ_pos.ne').symm⟩
  let K := evalFrac 𝒯 (𝒢.chartProduct f none)
  let y (i) := eval₂ (constantHom 𝒯) (atlasPoint 𝒯) ((𝒜.chartFamily j).coord f i)
  let μ := eval₂ (constantHom 𝒯) (atlasPoint 𝒯) ((𝒜.chartFamily j).multiplier f)
  let ν := (partitionExponent Y + 1 + n) * (α * 𝒢.θ)
  have product_le (o) : g.v.WittSizeLE 𝒯.K n (α * logQuotientBound Y H o + ν)
      (evalFrac 𝒯 (𝒢.chartProduct f o)) := by
    refine (integer_le o).mono ?_
    grw [𝒢.denomExponent_partitionTerm_le]
    exact le_of_eq (by unfold ν; field [𝒢.θ_pos.ne'])
  have K_le : g.v.WittSizeLE 𝒯.K n (α * -((𝒜.chartFamily j).γ + H / Y ^ 2) + ν) K := product_le none
  have N_le : g.v.WittSizeLE 𝒯.K n ν N(f) := by
    simpa [logQuotientBound] using product_le (some none)
  have mul_le (i) :
      g.v.WittSizeLE 𝒯.K n (α * (𝒜.chartFamily j).coordWeight i + (1 : ℕ) * ν)
        (N(f) ^ 1 * y i) := by
    simpa [logQuotientBound, y, chartProduct, eval₂_rename, mul_assoc] using!
      product_le (some (some i))
  have cleared_mem : firstCoordPow n N(f) ^ (n * Y ^ 2) * (firstCoordPow n μ * G) ∈
      g.v.ball 𝒯.K ((α * (𝒜.chartFamily j).γ + (n * Y ^ 2 : ℕ) * ν) * q) :=
    N_le.mem_ball_of_clear_denominator 𝒢.depth_pos
      (by positivity [𝒢.one_lt_size.pos, 𝒢.depth_pos]) mul_le
      fun r hr y_le ↦ ball_mono (le_of_eq (by push_cast; ring))
        (cleared f α hα (n * r) (by positivity) (by simpa using! y_le))
  have N_eq : N(f) = K * (frac 𝒯 (.extended (.inr (.inr j))) * μ) := by
    simp [K, μ, chartProduct, eval₂_rename]
  have product_eq : N(f) ^ E * commonMultipleFrac 𝒯 j = K * (N(f) ^ (n * Y ^ 2) * μ) := by
    linear_combination N(f) ^ (n * Y ^ 2) *
      (commonMultipleFrac 𝒯 j * N_eq + K * μ * commonMultipleFrac_mul (j := j))
  have budget : α * -((𝒜.chartFamily j).γ + H / Y ^ 2) + ν +
      (α * (𝒜.chartFamily j).γ + (n * Y ^ 2 : ℕ) * ν) ≤ e * (α * 𝒢.θ) := by
    have surplus : ((n + 1) * E + 1 : ℕ) * 𝒢.θ ≤ H / Y ^ 2 := 𝒢.mul_θ_le_surplus
    have e_eq : (E * partitionExponent Y : ℝ) = e + 1 := mod_cast he
    push_cast [ν] at surplus e_eq ⊢
    linear_combination α * surplus + α * 𝒢.θ * e_eq
  rw [product_eq, map_mul, map_mul, map_pow, mul_assoc _ _ G,
    mul_assoc _ _ G]
  exact ball_mono (by grw [← add_mul, budget])
    (mul_mem_ball (K_le.firstCoordPow_mem_ball 𝒢.depth_pos) cleared_mem)

theorem firstCoordPow_scaledSummand_pow_mul_mem_ball {e : ℕ} (he : E * partitionExponent Y = e + 1)
    {β : ℝ} (hβ : 0 ≤ β)
    (coord_le : ∀ l, g.v.WittSizeLE 𝒯.K n (𝒢.denomExponent l * β) (𝒯.x (.inl l)))
    (f : (𝒜.chartFamily j).ChartIndex) :
    firstCoordPow n (T ^ partitionExponent Y * N(f)) ^ E *
        (firstCoordPow n (frac 𝒯 denom * commonMultipleFrac 𝒯 j) * G) ∈
      g.v.ball 𝒯.K (e * β * q) := by
  have T_le : g.v.WittSizeLE 𝒯.K n β T := by simpa [denomExponent] using coord_le invDenom
  let c (o) := 𝒢.denomExponent (partitionTerm j f o)
  have numerator_le (o) :
      g.v.WittSizeLE 𝒯.K n (0 + c o * β) (T ^ c o * evalFrac 𝒯 (𝒢.chartProduct f o)) := by
    let l := partitionTerm j f o
    have error_le : g.v.WittSizeLE 𝒯.K n (c o * β) (evalFrac 𝒯 (𝒢.relation l)) :=
      (wittSizeLE_relation l (rel_le l)).mono
        ((neg_nonpos.2 (by positivity [g.nonneg])).trans (by positivity))
    simpa [l, relation] using (coord_le l).sub error_le
  let b := firstCoordPow n (N(f) ^ E * commonMultipleFrac 𝒯 j) * G
  have product_mem : firstCoordPow n T ^ e * b ∈ g.v.ball 𝒯.K ((0 + e * β) * q) :=
    T_le.mem_ball_of_clear_denominator 𝒢.depth_pos (by lia [𝒢.le_partitionExponent]) numerator_le
      (by simpa only [zero_add] using
        fun _ hs ↦ firstCoordPow_summand_pow_mul_mem_ball cleared he hs)
  have cancel : (T ^ partitionExponent Y * N(f)) ^ E * (frac 𝒯 denom * commonMultipleFrac 𝒯 j) =
      T ^ e * (N(f) ^ E * commonMultipleFrac 𝒯 j) := by
    rw [mul_pow, ← pow_mul', he]
    linear_combination T ^ e * N(f) ^ E * commonMultipleFrac 𝒯 j * scale_mul_denom (𝒯 := 𝒯)
  rw [← mul_assoc, ← map_pow, ← map_mul, cancel]
  simpa [b, mul_assoc] using product_mem

theorem clearsPoles_gluedSystem_of_clearsPoles
    (hG : G ∈ valuesDegreeLE 𝒯.K n (Y ^ 2 * Y ^ 3) 𝒯.x) :
    (𝒢.gluedSystem.atlas.chartFamily ()).ClearsPoles
    (Y ^ 15) 𝒯.σ g (firstCoordPow n (frac 𝒯 denom * commonMultipleFrac 𝒯 j) * G) := by
  intro _ α _ r hr hz
  have coord_le (l) : g.v.WittSizeLE 𝒯.K n (𝒢.denomExponent l * (α + r)) (𝒯.x (.inl l)) := by
    have le : r ≤ 𝒢.denomExponent l * r :=
      le_mul_of_one_le_left hr (mod_cast (𝒢.denomExponent_mem l).1)
    have size_le : g.v.WittSizeLE 𝒯.K n (α * 𝒢.denomExponent l + r) (𝒯.x (.inl l)) := by
      simpa using hz l
    exact size_le.mono (by linarith)
  have le : (Y ^ 3 + Y ^ 3 + Y ^ 2 * Y ^ 3 : ℝ) ≤ Y ^ 6 := 𝒢.magnitudes.le_monomial
  have degree_le : firstCoordPow n (frac 𝒯 denom * commonMultipleFrac 𝒯 j) * G ∈
      valuesDegreeLE 𝒯.K n (Y ^ 6) 𝒯.x :=
    valuesDegreeLE_mono (mod_cast le) (mul_mem_valuesDegreeLE firstCoordPow_frac_mul_mem hG)
  obtain ⟨e, he⟩ : ∃ e, E * partitionExponent Y = e + 1 :=
    Nat.exists_eq_succ_of_ne_zero (mul_ne_zero (by omega) (Nat.succ_ne_zero _))
  have total_mem : firstCoordPow n (𝒯.x (.inl total)) ^ E *
      (firstCoordPow n (frac 𝒯 denom * commonMultipleFrac 𝒯 j) * G) ∈
        g.v.ball 𝒯.K (e * (α + r) * q) :=
    firstCoordPow_total_pow_mul_mem_ball rel_le degree_le (by positivity)
      (firstCoordPow_scaledSummand_pow_mul_mem_ball rel_le cleared he (by positivity) coord_le)
  have size_le : e * (α + r) ≤ α * (E * partitionExponent Y - 1) + (Y ^ 15 : ℕ) * r := by
    have lt : E * partitionExponent Y < Y ^ 15 := 𝒢.gluedSystem.mul_lt
    grw [← Nat.cast_mul, he, ← show e ≤ Y ^ 15 by omega]
    push_cast
    linarith
  rw [eval₂_pow, eval₂_X, map_pow]
  exact ball_mono (mul_le_mul_of_nonneg_right size_le (by positivity)) total_mem

end Gluing

open Gluing in
theorem InVanishingRange.exists_vanishingChain {g : ℝ} (range : InVanishingRange R a s n Y Λ H)
    (size : 𝒜.SizeLE Y (R.logHouseBall Λ) a) (gains : 𝒜.HasLargeMultipliers R H g x)
    (le_gain : R.minkowskiThreshold + H / Y ^ 2 ≤ g)
    (N : ℕ) : ∃ 𝒯 : 𝒜.VanishingChain n s (Y ^ 2), N < 𝒯.p := by
  have 𝒢 : Gluing 𝒜 R a s n Y Λ H x := ⟨range, size, gains.mono le_rfl le_gain⟩
  obtain ⟨𝒯, N_lt, rel_tiny⟩ := 𝒢.hasVanishingChain N
  have isPoint : 𝒜.IsPoint (constantHom 𝒯) (atlasPoint 𝒯) := fun i ↦ by
    simpa [Gluing.extendedDen, eval₂_rename] using! extendedDen_mul_frac (.inl i)
  have inverse (j) :
      firstCoordPow n (frac 𝒯 (.coord .invDenom) * frac 𝒯 (.extended (.inr (.inr j)))) *
        firstCoordPow n (frac 𝒯 .denom * commonMultipleFrac 𝒯 j) = 1 := by
    rw [← map_mul, mul_mul_mul_comm, frac_coord, scale_mul_denom, one_mul, mul_comm,
      commonMultipleFrac_mul, map_one]
  have le : (Y ^ 3 + Y ^ 3 + Y ^ 2 * Y ^ 3 : ℝ) ≤ Y ^ 15 := 𝒢.magnitudes.le_monomial
  refine ⟨𝒯.pullback isPoint (fun _ ↦ isIsobaricBelow_frac _) (mod_cast le) fun j ↦ ?_, N_lt⟩
  exact ⟨(), _, firstCoordPow_frac_mul_mem, ⟨_, firstCoordPow_frac_mul_mem, inverse j⟩,
    fun i w hw G hG clears ↦ clearsPoles_gluedSystem_of_clearsPoles (rel_tiny · i w hw) clears hG⟩

end WittVanishing
