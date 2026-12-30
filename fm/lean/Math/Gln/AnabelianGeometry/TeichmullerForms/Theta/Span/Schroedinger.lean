import Gln.AnabelianGeometry.TeichmullerForms.Theta.Span.Vinogradov
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.SymplecticForm

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Span
open Finset Matrix Siegel Siegel.Theta ComplexConjugate
open ZMod (stdAddChar)
open scoped ENNReal NNReal

variable {n : Type} [Fintype n] [DecidableEq n] {q L N : ℕ} [NeZero N]

theorem sum_stdAddChar_pairing (z : n ⊕ n → ZMod N) :
    ∑ b, stdAddChar (pairing z b) = if z = 0 then (N : ℂ) ^ Fintype.card (n ⊕ n) else 0 := by
  split_ifs with h
  · simp [h, pairing]
  refine (AddChar.sum_eq_zero_iff_ne_zero (ψ := stdAddChar.compAddMonoidHom (.mk' _ (pairing_add_right z)))).2
    fun e => h (pairing_injective fun b => ZMod.injective_stdAddChar ((DFunLike.congr_fun e b).trans ?_))
  simp [pairing]

def frequency (q : ℕ) (c : n ⊕ n → ZMod N) (m : n ⊕ n → ℤ) (i : n ⊕ n) : ℤ := 2 * (q * m i + 2 * (c i).val)

def HasAmbiguity (q : ℕ) (f : (n ⊕ n → ZMod N) → ℂ) (a : (n ⊕ n → ZMod N) → (n ⊕ n → ℤ) → ℂ) : Prop :=
  ∀ c b, HasSum (fun m => a c m * stdAddChar (pairing (Int.cast ∘ frequency q c m - (c + c)) b))
    (f (b + c) * conj (f b))

variable {f f' : (n ⊕ n → ZMod N) → ℂ} {a a' : (n ⊕ n → ZMod N) → (n ⊕ n → ℤ) → ℂ}

theorem HasAmbiguity.hasSum_norm_sq (h : HasAmbiguity q f a) :
    HasSum (fun m => if ∀ i, (N : ℤ) ∣ 2 * (q * m i) then (a 0 m).re else 0)
      ((∑ b, ‖f b‖ ^ 2) / N ^ Fintype.card (n ⊕ n)) := by
  have := Complex.hasSum_re (hasSum_sum fun b (_ : b ∈ univ) => h 0 b)
  simp only [← Finset.mul_sum, sum_stdAddChar_pairing, add_zero, sub_zero, Complex.mul_conj', ← Complex.ofReal_pow,
    ← Complex.ofReal_sum, Complex.ofReal_re, funext_iff, Function.comp_apply, Pi.zero_apply,
    ZMod.intCast_zmod_eq_zero_iff_dvd, frequency, ZMod.val_zero, Nat.cast_zero, mul_zero] at this
  refine (this.div_const _).congr_fun fun m => ?_
  split_ifs
  · rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.re_mul_ofReal,
      mul_div_cancel_right₀ _ (by simp [NeZero.ne N])]
  · simp

theorem HasAmbiguity.norm_sum_sq_le (h : HasAmbiguity q f a) (h' : HasAmbiguity q f' a') (hN : N = q * q)
    {u : (n ⊕ n → ℤ) → ℝ≥0} {U B : ℝ≥0} (hu : HasSum u U) (ha : ∀ c m, ‖a c m‖ ≤ u (frequency q c m · / L))
    (ha' : ∀ c m, ‖a' c m‖ ≤ u (frequency q c m · / L)) {γ : Matrix (n ⊕ n) (n ⊕ n) (ZMod N)}
    (hγ : IsSimilitude 1 γ) (hB : ∀ S, IsBoxedGraph L γ S → #S ≤ B) :
    ‖∑ b, f (γ *ᵥ b) * conj (f' b)‖ ^ 2 ≤
      N ^ Fintype.card (n ⊕ n) * ((2 * q) ^ Fintype.card (n ⊕ n) * (B * U ^ 2)) := by
  have hq : q ≠ 0 := left_ne_zero_of_mul (hN ▸ NeZero.ne N)
  let P (b) := f (γ *ᵥ b) * conj (f' b)
  let w (x : (n ⊕ n → ℤ) × (n ⊕ n → ℤ)) : ℝ≥0∞ :=
    if Int.cast ∘ x.1 = γ *ᵥ Int.cast ∘ x.2 then u (x.1 · / L) * u (x.2 · / L) else 0
  have shift (c) : ‖∑ b, P (b + c) * conj (P b)‖ₑ ≤
      N ^ Fintype.card (n ⊕ n) * ∑' m : _ × _, w (frequency q (γ *ᵥ c) m.1, frequency q c m.2) := by
    have (b : n ⊕ n → ZMod N) : HasSum (fun m : _ × _ => a (γ *ᵥ c) m.1 * conj (a' c m.2) * stdAddChar (pairing
        (Int.cast ∘ frequency q (γ *ᵥ c) m.1 - γ *ᵥ Int.cast ∘ frequency q c m.2) (γ *ᵥ b)))
        (P (b + c) * conj (P b)) := by
      have h₁ := h (γ *ᵥ c) (γ *ᵥ b)
      have h₂ := Complex.hasSum_conj'.2 (h' c b)
      have h₃ := summable_mul_of_summable_norm h₁.summable.norm h₂.summable.norm
      convert h₁.mul h₂ h₃ using 1
      · ext m
        rw [map_mul, mul_mul_mul_comm, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
        congr 2
        simp only [pairing_sub_left, pairing_add_left, hγ.pairing_eq, Units.val_one]; ring
      · simp only [P, map_mul, Complex.conj_conj, mulVec_add]; ring
    rw [← (hasSum_sum fun b (_ : b ∈ univ) => this b).tsum_eq, ← ENNReal.tsum_mul_left]
    refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun m => ?_)
    rw [← Finset.mul_sum, (mulVec_injective_of_isUnit (.of_mul_eq_one_right _ (adjoint_mul_self hγ))).bijective_of_finite.sum_comp
      fun b => stdAddChar (pairing _ b), sum_stdAddChar_pairing]
    simp only [sub_eq_zero, w]
    split_ifs
    · rw [mul_comm, enorm_mul, enorm_mul, RCLike.enorm_conj]
      exact mul_le_mul' (by simp [enorm]) (mul_le_mul' (enorm_le_coe.2 (ha _ _)) (enorm_le_coe.2 (ha' _ _)))
    · simp
  let T (x : (n ⊕ n → ZMod N) × (n ⊕ n → ℤ) × (n ⊕ n → ℤ)) : (n ⊕ n → Fin (2 * q)) × _ × _ :=
    (fun i => ⟨2 * (x.1 i).val / q, Nat.div_lt_of_lt_mul (by linarith [(x.1 i).val_lt])⟩,
      frequency q (γ *ᵥ x.1) x.2.1, frequency q x.1 x.2.2)
  have hT : T.Injective := by
    rintro ⟨c, m, k⟩ ⟨c', m', k'⟩ e
    simp only [T, Prod.mk.injEq, funext_iff, Fin.mk.injEq, frequency, mul_right_inj' (two_ne_zero' ℤ)] at e
    obtain rfl : c = c' := funext fun i => ZMod.val_injective _ <| Nat.mul_left_cancel two_pos <|
      Nat.ext_div_mod (e.1 i) <| by
        have := congrArg (· % (q : ℤ)) (e.2.2 i)
        simp only [Int.mul_add_emod_self_left] at this
        exact_mod_cast this
    simpa [funext_iff, hq] using e
  have count := ENNReal.tsum_comp_le_tsum_of_injective hT fun x => w x.2
  rw [ENNReal.tsum_prod', ENNReal.tsum_prod' (f := fun x => w x.2), tsum_fintype,
    tsum_fintype (β := n ⊕ n → Fin (2 * q))] at count
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, T] at count
  have hw : ∑' x, w x ≤ B * U ^ 2 := ENNReal.tsum_coe_eq hu ▸ tsum_graph_le hB fun k => u k
  have e : ‖∑ b, P b‖ₑ ^ 2 = ‖∑ c, ∑ b, P (b + c) * conj (P b)‖ₑ := by
    have (b : n ⊕ n → ZMod N) : ∑ c, P (b + c) = ∑ c, P c := Equiv.sum_comp (.addLeft b) P
    rw [sum_comm]
    simp only [← Finset.sum_mul, this, ← Finset.mul_sum, ← map_sum, enorm_mul, RCLike.enorm_conj, sq]
  have := e.trans_le ((enorm_sum_le _ _).trans (sum_le_sum fun c _ => shift c))
  grw [← Finset.mul_sum, count, hw] at this
  simpa using ENNReal.toReal_mono (by finiteness) this

end MainClauses.AnabelianReciprocity.Forms.Theta.Span
