import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclotomicCharacterModPSquared
open ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def intg : Subring (PadicAlgCl p) where
  carrier := {y | ‖y‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' {y} hy := by simpa using hy
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  mul_mem' {a b} ha hb := by
    show ‖a * b‖ ≤ 1
    rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb

variable (p) in
def mx : Ideal (intg p) where
  carrier := {y | ‖(y : PadicAlgCl p)‖ < 1}
  zero_mem' := by simp
  add_mem' {a b} ha hb := lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max (a : PadicAlgCl p) b) (max_lt ha hb)
  smul_mem' c {y} hy := by
    show ‖(c : PadicAlgCl p) * y‖ < 1
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) c.2) hy

instance residueIdeal_isMaximal : (mx p).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J y _ hy hyJ => ?_⟩
  · have h' : ‖((1 : intg p) : PadicAlgCl p)‖ < 1 := h
    simp at h'
  · have hy1 : ‖(y : PadicAlgCl p)‖ = 1 := le_antisymm y.2 (not_lt.1 hy)
    have hy0 : (y : PadicAlgCl p) ≠ 0 := by
      intro h; rw [h, norm_zero] at hy1; exact zero_ne_one hy1
    let z : intg p := ⟨(y : PadicAlgCl p)⁻¹, by show ‖_‖ ≤ 1; rw [norm_inv, hy1, inv_one]⟩
    have hz : z * y = 1 := Subtype.ext (inv_mul_cancel₀ hy0)
    rw [← hz]; exact J.mul_mem_left z hyJ

variable (p) in
abbrev Res : Type := intg p ⧸ mx p

instance : Field (Res p) := Ideal.Quotient.field _

def red (y : PadicAlgCl p) : Res p :=
  if h : ‖y‖ ≤ 1 then Ideal.Quotient.mk (mx p) ⟨y, h⟩ else 0

theorem red_of (y : PadicAlgCl p) (h : ‖y‖ ≤ 1) : red y = Ideal.Quotient.mk (mx p) ⟨y, h⟩ := dif_pos h

theorem red_add {y z : PadicAlgCl p} (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) : red (y + z) = red y + red z := by
  rw [red_of y hy, red_of z hz, red_of (y + z) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy hz)),
    ← map_add]
  rfl

theorem red_mul {y z : PadicAlgCl p} (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) : red (y * z) = red y * red z := by
  rw [red_of y hy, red_of z hz, red_of (y * z) (by rw [norm_mul]; exact mul_le_one₀ hy (norm_nonneg _) hz),
    ← map_mul]
  rfl

theorem red_one : red (1 : PadicAlgCl p) = 1 := by
  rw [red_of 1 (by simp), ← map_one (Ideal.Quotient.mk (mx p))]
  rfl

theorem norm_pow_le_one {y : PadicAlgCl p} (hy : ‖y‖ ≤ 1) (n : ℕ) : ‖y ^ n‖ ≤ 1 := by
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy

theorem red_pow {y : PadicAlgCl p} (hy : ‖y‖ ≤ 1) (n : ℕ) : red (y ^ n) = red y ^ n := by
  induction n with
  | zero => simp [red_one]
  | succ n ih => rw [pow_succ, red_mul (norm_pow_le_one hy n) hy, ih, pow_succ]

theorem red_eq_iff {y z : PadicAlgCl p} (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) : red y = red z ↔ ‖y - z‖ < 1 := by
  rw [red_of y hy, red_of z hz, Ideal.Quotient.eq]
  rfl

theorem red_eq_zero_iff {y : PadicAlgCl p} (hy : ‖y‖ ≤ 1) : red y = 0 ↔ ‖y‖ < 1 := by
  have h0 : red (0 : PadicAlgCl p) = 0 := by
    rw [red_of 0 (by simp), ← map_zero (Ideal.Quotient.mk (mx p))]; rfl
  rw [← h0, red_eq_iff hy (by simp), sub_zero]

theorem red_inertia {g : PadicAbsoluteGaloisGroup₂ p} (hg : HasDeg g 0) {y : PadicAlgCl p} (hy : ‖y‖ ≤ 1) : red (g y) = red y := by
  rw [red_eq_iff (by rw [PadicHodge.norm_gal]; exact hy) hy]
  simpa using hg y hy

theorem norm_natCast_lt_one_iff (m : ℕ) : ‖(m : PadicAlgCl p)‖ < 1 ↔ p ∣ m := by
  have e : (m : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (m : ℚ_[p]) := by simp
  rw [e, PadicAlgCl.norm_extends]
  exact Padic.norm_natCast_lt_one_iff

theorem norm_eq_one_of_pow {m : ℕ} (hm : m ≠ 0) {ζ : PadicAlgCl p} (hζ : ζ ^ m = 1) : ‖ζ‖ = 1 := by
  have : ‖ζ‖ ^ m = 1 := by rw [← norm_pow, hζ, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm).1 this

theorem red_ne_one {m : ℕ} (hm : ¬ p ∣ m) {ζ : PadicAlgCl p} (hζ : ζ ^ m = 1) (hne : ζ ≠ 1) : red ζ ≠ 1 := by
  intro h
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  have hζ1 : ‖ζ‖ = 1 := norm_eq_one_of_pow hm0 hζ
  have hsum : ∑ i ∈ Finset.range m, ζ ^ i = 0 := by
    have := geom_sum_mul ζ m
    rw [hζ, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)
  have hterm : ∀ i, ‖ζ ^ i - 1‖ < 1 := by
    intro i
    rw [← red_eq_iff (norm_pow_le_one hζ1.le i) (by simp), red_pow hζ1.le, h, red_one, one_pow]
  have hpart : ∀ n, ‖∑ i ∈ Finset.range n, (ζ ^ i - 1)‖ < 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ih (hterm n))
  have := hpart m
  rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, zero_sub, norm_neg, nsmul_eq_mul,
    mul_one] at this
  exact hm ((norm_natCast_lt_one_iff m).1 this)

theorem rootOfUnity_eq_of_red_eq {m : ℕ} (hm : ¬ p ∣ m) {ζ ζ' : PadicAlgCl p} (hζ : ζ ^ m = 1) (hζ' : ζ' ^ m = 1)
    (h : red ζ = red ζ') : ζ = ζ' := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  have h1 := norm_eq_one_of_pow hm0 hζ
  have h1' := norm_eq_one_of_pow hm0 hζ'
  have h0' : ζ' ≠ 0 := by intro e; rw [e, norm_zero] at h1'; exact zero_ne_one h1'
  by_contra hne
  have hq : (ζ / ζ') ^ m = 1 := by rw [div_pow, hζ, hζ', div_one]
  have hq1 : ζ / ζ' ≠ 1 := fun e => hne ((div_eq_one_iff_eq h0').1 e)
  have hqn : ‖ζ / ζ'‖ ≤ 1 := by rw [norm_div, h1, h1', div_one]
  apply red_ne_one hm hq hq1
  have e : red ζ = red (ζ / ζ') * red ζ' := by rw [← red_mul hqn h1'.le, div_mul_cancel₀ _ h0']
  have hr0 : red ζ' ≠ 0 := by rw [Ne, red_eq_zero_iff h1'.le, h1']; exact lt_irrefl 1
  rw [h] at e
  exact (mul_eq_right₀ hr0).1 e.symm

end ArtinAllFieldsProofs.CyclotomicCharacterModPSquared
