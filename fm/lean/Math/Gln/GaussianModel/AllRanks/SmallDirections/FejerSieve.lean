import Gln.GaussianModel.AllRanks.SmallDirections.Defs

noncomputable section

namespace Grand.Scalar

open NumberField Real Finset Weil
open ZMod (stdAddChar)
open scoped BigOperators

theorem hit_eq_sum_re_stdAddChar_div {p : ℕ} [NeZero p] (a : ZMod p) : hit a = (∑ j ∈ {0}ᶜ, (stdAddChar (j * a)).re) / p := by
  have := congrArg Complex.re (AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar p))
  rw [Fintype.sum_eq_add_sum_compl 0, Complex.add_re, Complex.re_sum] at this
  have z : (p : ℝ) ≠ 0 := NeZero.ne _
  rw [eq_sub_of_add_eq' this, hit]; split_ifs <;> simp <;> field

theorem abs_hit_le_one {p : ℕ} (a : ZMod p) : |hit a| ≤ 1 := by
  have := Nat.cast_inv_le_one (α := ℝ) p
  have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  rw [hit, abs_le]; split_ifs <;> constructor <;> linarith

theorem neg_hit_le_inv {p : ℕ} (a : ZMod p) : -hit a ≤ (p : ℝ)⁻¹ := by rw [hit]; split_ifs <;> simp

variable {K : Type} [Field K] [NumberField K] {C r H : ℝ} {β : Type*} {x y b : K}

theorem deg_expect (s : Finset β) (D : β → Divisor K) : deg (𝔼 i ∈ s, D i) = 𝔼 i ∈ s, deg (D i) := map_expect (deg.restrictScalars ℚ≥0) D s

theorem expect_at (s : Finset β) (D : β → Divisor K) (v) : (𝔼 i ∈ s, D i) v = 𝔼 i ∈ s, D i v := map_expect (Finsupp.lapply (R := ℚ≥0) v) D s

variable (K) in
abbrev Mode := Σ v : Place K, ZMod (char v)

namespace FewResiduesSubgroup

variable (G : FewResiduesSubgroup K C r)

include G in
theorem const_nonneg : 0 ≤ C := (deg_nonneg G.cap_nonneg).trans G.deg_cap

@[simp] theorem depth_inl (σ) : G.depth (.inl σ) = 0 := le_antisymm (by simpa [primes] using G.depth_le (.inl σ)) (G.depth_nonneg _)

theorem deg_depth (h : 0 ≤ r) : deg G.depth ≤ 3 * r := (deg_mono G.depth_le).trans (deg_primes_le h)

def resHom (v : Place K) : G.members →+ ZMod (char v) := .ofMapSub (G.res v ·) fun x y => G.res_sub v x.2 y.2

@[simp] theorem res_zero (v) : G.res v 0 = 0 := (G.resHom v).map_zero

theorem res_add (v) (a : x ∈ G.members) (b : y ∈ G.members) : G.res v (x + y) = G.res v x + G.res v y := (G.resHom v).map_add ⟨x, a⟩ ⟨y, b⟩

def modeCharacter (a : Mode K) (x : K) : ℂ := stdAddChar (a.2 * G.res a.1 x)

@[simp] theorem norm_modeCharacter (a x) : ‖G.modeCharacter a x‖ = 1 := by simp [modeCharacter]

@[simp] theorem modeCharacter_zero (a) : G.modeCharacter a 0 = 1 := by simp [modeCharacter]

theorem modeCharacter_add (a) (h : x ∈ G.members) (k : y ∈ G.members) : G.modeCharacter a (x + y) = G.modeCharacter a x * G.modeCharacter a y := by
  simp [modeCharacter, G.res_add _ h k, mul_add, AddChar.map_add_eq_mul]

theorem modeCharacter_sub (a) (h : x ∈ G.members) (k : y ∈ G.members) : G.modeCharacter a (x - y) = G.modeCharacter a x * starRingEnd ℂ (G.modeCharacter a y) := by
  rw [modeCharacter, G.res_sub _ h k, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]; rfl

def bias (x : K) : Divisor K := G.depth.times fun v => hit (G.res v x)

def rest (x : K) : Divisor K := logs x + G.bias x

theorem abs_bias_le (x) : |G.bias x| ≤ G.depth := fun v => by
  simpa [bias, abs_of_nonneg (G.depth_nonneg v)] using mul_le_of_le_one_right (G.depth_nonneg v) (abs_hit_le_one (G.res v x))

theorem rest_le (m : x ∈ G.members) (n : x ≠ 0) : G.rest x ≤ G.cap + log⁺ (house x) • infty K
  | .inl σ => by
    simpa [rest, bias, logs_apply] using! le_add_of_nonneg_of_le (G.cap_nonneg (.inl σ))
      (le_max_of_le_right (b := 0) (log_le_log (by simpa) (norm_embedding_le_house x σ)))
  | .inr 𝔭 => by simpa [rest, bias, le_sub_iff_add_le] using abv_le_exp.1 (G.abv_le 𝔭 m) n

theorem deg_rest_le (m : x ∈ G.members) [Decidable (x = 0)] :
    deg |G.rest x| + deg (G.bias x) ≤ 2 * (C + log⁺ (house x)) + if x = 0 then 2 * deg G.depth else 0 := by
  split_ifs with z
  · rw [rest, z, logs_zero, zero_add]
    linarith [deg_mono (G.abs_bias_le 0), deg_mono (le_abs_self (G.bias 0)), G.const_nonneg, posLog_nonneg (x := house (0 : K))]
  have := deg_abs_le (G.rest_le m z) (add_nonneg G.cap_nonneg (smul_nonneg posLog_nonneg infty_nonneg))
  simp only [rest, map_add, map_smul, deg_infty, deg_logs, smul_eq_mul] at this ⊢
  linarith [G.deg_cap]

def dual : (Mode K → ℝ) →ₗ[ℝ] Divisor K where
  toFun f := G.depth.times fun v => (∑ j ∈ {0}ᶜ, f ⟨v, j⟩) / char v
  map_add' _ _ := by ext; simp [sum_add_distrib]; ring
  map_smul' _ _ := by ext; simp [← mul_sum]; ring

theorem dual_apply (f v) : G.dual f v = G.depth v * ((∑ j ∈ {0}ᶜ, f ⟨v, j⟩) / char v) := rfl

theorem dual_mono {f g : Mode K → ℝ} (h : ∀ a, f a ≤ g a) : G.dual f ≤ G.dual g := fun v => by
  have : 0 ≤ G.depth v := G.depth_nonneg v
  rw [dual_apply, dual_apply]; gcongr; exact h _

theorem dual_nonneg {f : Mode K → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ G.dual f := G.dual.map_zero.ge.trans (G.dual_mono h)

theorem abs_dual_le {f g : Mode K → ℝ} (h : ∀ a, |f a| ≤ g a) : |G.dual f| ≤ G.dual g :=
  abs_le'.2 ⟨G.dual_mono fun a => (abs_le'.1 (h a)).1, (G.dual.map_neg f).ge.trans (G.dual_mono fun a => (abs_le'.1 (h a)).2)⟩

theorem exists_masses : ∃ (s : Finset (Mode K)) (m : Mode K → ℝ), (∀ a, 0 ≤ m a) ∧ ∀ f, deg (G.dual f) = ∑ a ∈ s, m a * f a :=
  ⟨G.depth.support.sigma fun _ => {0}ᶜ, fun a => G.depth a.1 / Module.finrank ℚ K / char a.1,
    fun a => by have : 0 ≤ G.depth a.1 := G.depth_nonneg _; positivity,
    fun f => (deg_times ..).trans (by rw [sum_sigma]; exact sum_congr rfl fun v _ => by dsimp only; rw [← mul_sum]; ring)⟩

theorem bias_eq (x) : G.bias x = G.dual fun a => (G.modeCharacter a x).re := by ext v; simp [bias, dual_apply, hit_eq_sum_re_stdAddChar_div, modeCharacter]

theorem sum_bias (s : Finset β) (w : β → ℝ) (x : β → K) : ∑ i ∈ s, w i • G.bias (x i) = G.dual fun a => (∑ i ∈ s, w i * G.modeCharacter a (x i)).re := by
  simp only [bias_eq, ← map_smul, ← map_sum]; congr 1; ext; simp

theorem expect_bias (s : Finset β) (x : β → K) : 𝔼 i ∈ s, G.bias (x i) = G.dual fun a => (𝔼 i ∈ s, G.modeCharacter a (x i)).re := by
  simp only [bias_eq]
  exact (map_expect (G.dual.restrictScalars ℚ≥0) _ s).symm.trans (congrArg G.dual (by ext; simp))

def energy (s : Finset β) (x : β → K) : Divisor K := G.dual fun a => ‖𝔼 i ∈ s, G.modeCharacter a (x i)‖ ^ 2

variable {s : Finset β} {x : β → K} (m : ∀ i, x i ∈ G.members)
include m

theorem expect_pairs (h : b ∈ G.members) :
    𝔼 i ∈ s, 𝔼 j ∈ s, G.bias (b + (x j - x i)) = G.dual fun a => (G.modeCharacter a b).re * ‖𝔼 i ∈ s, G.modeCharacter a (x i)‖ ^ 2 := by
  rw [← expect_product', expect_bias]; congr 1; ext a
  rw [← Complex.re_mul_ofReal, Complex.ofReal_pow, ← Complex.mul_conj', expect_product]
  simp only [G.modeCharacter_add a h (sub_mem (m _) (m _)), G.modeCharacter_sub a (m _) (m _), ← mul_expect, ← expect_mul]
  simp only [expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]

theorem energy_eq : G.energy s x = 𝔼 i ∈ s, 𝔼 j ∈ s, G.bias (x j - x i) := by simpa [energy] using (G.expect_pairs m (s := s) (zero_mem _)).symm

variable (ne : s.Nonempty) (inj : G.depth ≠ 0 → Function.Injective x)
include ne inj

theorem fejer (h : b ∈ G.members) (l : ∀ i ∈ s, ∀ j ∈ s, log⁺ (house (b + (x j - x i))) ≤ H) :
    𝔼 i ∈ s, 𝔼 j ∈ s, deg |G.rest (b + (x j - x i))| + deg (𝔼 i ∈ s, 𝔼 j ∈ s, G.bias (b + (x j - x i))) ≤ 2 * (C + H) + 2 * deg G.depth / #s := by
  classical
  simp only [deg_expect, ← expect_add_distrib]
  refine expect_le ne fun i a => (expect_le_expect (g := fun j => 2 * (C + H) + if b + (x j - x i) = 0 then 2 * deg G.depth else 0) fun j c => by
    grw [G.deg_rest_le (add_mem h (sub_mem (m j) (m i))), l i a j c]).trans ?_
  rw [expect_add_distrib, expect_const ne, expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul]
  obtain z | z := eq_or_ne G.depth 0
  · simp [z]
  have p := deg_nonneg G.depth_nonneg
  have : #{j ∈ s | b + (x j - x i) = 0} ≤ 1 := card_le_one.2 fun j u k w => inj z (by linear_combination (mem_filter.1 u).2 - (mem_filter.1 w).2)
  grw [this]; simp

theorem deg_energy_le (l : ∀ i ∈ s, ∀ j ∈ s, log⁺ (house (x j - x i)) ≤ H) : deg (G.energy s x) ≤ 2 * (C + H) + 2 * deg G.depth / #s := by
  have := G.fejer m ne inj (H := H) (zero_mem _) (by simpa)
  simp only [zero_add, ← G.energy_eq m] at this
  exact le_of_add_le_of_nonneg_right this (expect_nonneg fun _ _ => expect_nonneg fun _ _ => deg_abs_nonneg _)

theorem expect_rest_le (h : b ∈ G.members) (l : ∀ i ∈ s, ∀ j ∈ s, log⁺ (house (b + (x j - x i))) ≤ H) :
    𝔼 i ∈ s, 𝔼 j ∈ s, deg |G.rest (b + (x j - x i))| ≤ 2 * (C + H) + 2 * deg G.depth / #s + deg (G.energy s x) := by
  have a := G.fejer m ne inj h l
  have : |𝔼 i ∈ s, 𝔼 j ∈ s, G.bias (b + (x j - x i))| ≤ G.energy s x := by
    rw [G.expect_pairs m h]; exact G.abs_dual_le fun a => by grw [abs_mul, Complex.abs_re_le_norm]; simp
  have := deg_mono (abs_le'.1 this).2
  rw [map_neg] at this; linarith

end FewResiduesSubgroup

end Grand.Scalar
