import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.Statement
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.CommonPrime
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.GeometricSums
section

namespace CellEstimates.HeckeCongruences
open scoped ComplexConjugate
open Finset

section Adj
variable {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → ℕ)

noncomputable def adj (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun b a => (w b : ℂ) * conj (X a b) / w a

variable {w} (hw : ∀ a, 0 < w a)
include hw

lemma weight_coe_ne_zero (a : ι) : (w a : ℂ) ≠ 0 := by exact_mod_cast (hw a).ne'

lemma adj_mul (X Y : Matrix ι ι ℂ) : adj w (X * Y) = adj w Y * adj w X := by
  ext b a
  simp only [adj, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, mul_sum, sum_div]
  refine sum_congr rfl fun c _ => ?_
  have := weight_coe_ne_zero hw c
  field_simp

lemma adj_adj (X : Matrix ι ι ℂ) : adj w (adj w X) = X := by
  ext b a
  have := weight_coe_ne_zero hw a
  have := weight_coe_ne_zero hw b
  simp only [adj, Matrix.of_apply, map_div₀, map_mul, map_natCast, Complex.conj_conj]
  field_simp

lemma adj_one : adj w (1 : Matrix ι ι ℂ) = 1 := by
  ext b a
  have := weight_coe_ne_zero hw a
  simp only [adj, Matrix.of_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp [this]
  · simp [h, Ne.symm h]

omit hw in
lemma adj_sub (X Y : Matrix ι ι ℂ) : adj w (X - Y) = adj w X - adj w Y := by
  ext b a; simp only [adj, Matrix.of_apply, Matrix.sub_apply, map_sub]; ring

omit hw in
lemma adj_add (X Y : Matrix ι ι ℂ) : adj w (X + Y) = adj w X + adj w Y := by
  ext b a; simp only [adj, Matrix.of_apply, Matrix.add_apply, map_add]; ring

omit hw in
lemma adj_smul (c : ℂ) (X : Matrix ι ι ℂ) : adj w (c • X) = conj c • adj w X := by
  ext b a; simp only [adj, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, map_mul]; ring

omit hw in
lemma mul_adj_diag (X : Matrix ι ι ℂ) (a : ι) :
    (X * adj w X) a a = ((∑ b, ‖X a b‖ ^ 2 * w b / w a : ℝ) : ℂ) := by
  simp only [adj, Matrix.of_apply, Matrix.mul_apply]
  push_cast
  refine sum_congr rfl fun b _ => ?_
  rw [← Complex.mul_conj']; ring

lemma eq_zero_of_mul_adj (X : Matrix ι ι ℂ) (h : X * adj w X = 0) : X = 0 := by
  ext a b
  have h1 := mul_adj_diag (w := w) X a
  rw [h, Matrix.zero_apply, eq_comm, Complex.ofReal_eq_zero,
    sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at h1
  have h2 := h1 b (mem_univ _)
  simpa [(hw a).ne', (hw b).ne'] using h2

lemma adj_eq_self_of_idempotent_of_commute (e : Matrix ι ι ℂ) (he : e * e = e) (hc : Commute e (adj w e)) :
    adj w e = e := by
  set f := adj w e with hf
  have hff : f * f = f := by rw [hf, ← adj_mul hw, he]
  have hfe : adj w f = e := adj_adj hw e
  have h1 : e - e * f = 0 := by
    apply eq_zero_of_mul_adj hw
    rw [adj_sub, adj_mul hw, hfe, ← hf, sub_mul, mul_sub, mul_sub, ← mul_assoc e e, he,
      mul_assoc e f f, hff, mul_assoc e f, ← mul_assoc f, ← hc.eq, mul_assoc e f f, hff,
      ← mul_assoc, he]
    simp
  have h2 : e = e * f := sub_eq_zero.mp h1
  have h3 := congrArg (adj w) h2
  rw [adj_mul hw, hfe, ← hf] at h3
  rw [h3, ← h2]

lemma nil_zero (x : Matrix ι ι ℂ) (hc : Commute x (adj w x)) (hx : x * x = 0) : x = 0 := by
  apply eq_zero_of_mul_adj hw
  apply eq_zero_of_mul_adj hw
  rw [adj_mul hw, adj_adj hw, mul_assoc, ← mul_assoc (adj w x), ← hc.eq, mul_assoc,
    ← mul_assoc x x, hx, zero_mul]

lemma proj_diag (e : Matrix ι ι ℂ) (he : e * e = e) (hs : adj w e = e) (a : ι) :
    ‖e a a * (1 - e a a)‖ < 1 ∧ (e a a * (1 - e a a) = 0 → ∀ b, b ≠ a → e a b = 0) := by
  have h1 := mul_adj_diag (w := w) e a
  rw [hs, he] at h1
  set r : ℝ := ∑ b, ‖e a b‖ ^ 2 * w b / w a with hr
  have hwa : (w a : ℝ) ≠ 0 := by exact_mod_cast (hw a).ne'
  have h2 : r = r ^ 2 + ∑ b ∈ univ.erase a, ‖e a b‖ ^ 2 * w b / w a := by
    conv_lhs => rw [hr, ← add_sum_erase _ _ (mem_univ a), h1]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_div_cancel_right₀ _ hwa]
  have h3 : 0 ≤ ∑ b ∈ univ.erase a, ‖e a b‖ ^ 2 * w b / w a := by positivity
  have h4 : e a a * (1 - e a a) = ((r * (1 - r) : ℝ) : ℂ) := by rw [h1]; push_cast; ring
  rw [h4, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_eq_zero, abs_lt]
  refine ⟨⟨by nlinarith, by nlinarith [sq_nonneg (2 * r - 1)]⟩, fun h b hb => ?_⟩
  have h5 : ∑ b ∈ univ.erase a, ‖e a b‖ ^ 2 * w b / w a = 0 := by nlinarith
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at h5
  have h6 := h5 b (mem_erase.mpr ⟨hb, mem_univ _⟩)
  simpa [(hw a).ne', (hw b).ne'] using h6

end Adj

end CellEstimates.HeckeCongruences
end
section

namespace CellEstimates.HeckeCongruences
open scoped ComplexConjugate
open Finset

lemma adjoin_comm {R A : Type} [CommSemiring R] [Semiring A] [Algebra R A] {S : Set A}
    (hS : ∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X) {x y : A} (hx : x ∈ Algebra.adjoin R S)
    (hy : y ∈ Algebra.adjoin R S) : Commute x y :=
  Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy fun b hb =>
    (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hx fun a ha => hS b hb a ha).symm

theorem thm62Matrix : HeckeAlgebraConnectedMatrixForm := by
  intro t₁ t₂ h1 h2 hne ζ hζ ι _ _ w hw S hcomm hadj W T n hT hn hconn
  have hN : t₁ * t₂ ≠ 0 := mul_ne_zero h1.ne_zero h2.ne_zero
  let v : cyc ζ →+* ℂ := (cyc ζ).val.toRingHom
  let M : Matrix ι ι (cyc ζ) →+* Matrix ι ι ℂ := v.mapMatrix
  have hM : Function.Injective M := fun X Y h => by
    ext a b; exact congrFun (congrFun h a) b
  have star : ∀ X ∈ Algebra.adjoin (cyc ζ) S, ∃ Y ∈ Algebra.adjoin (cyc ζ) S,
      M Y = adj w (M X) := by
    intro X hX
    induction hX using Algebra.adjoin_induction with
    | mem X hX =>
      obtain ⟨Y, hY, h⟩ := hadj X hX
      refine ⟨Y, hY, ?_⟩
      ext b a
      exact eq_div_of_mul_eq (weight_coe_ne_zero hw a) ((mul_comm _ _).trans (h a b))
    | algebraMap r =>
      obtain ⟨r', hr⟩ := exists_conj hN hζ.pow_eq_one r
      have key : ∀ r : cyc ζ, M (algebraMap _ _ r) = v r • (1 : Matrix ι ι ℂ) := by
        intro r; ext a b
        simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply,
          Matrix.smul_apply, Matrix.one_apply]
        split_ifs <;> simp
      exact ⟨_, Subalgebra.algebraMap_mem _ r', by rw [key, key, adj_smul, adj_one hw, hr]⟩
    | add x y hx hy ihx ihy =>
      obtain ⟨a, ha, ha'⟩ := ihx
      obtain ⟨b, hb, hb'⟩ := ihy
      exact ⟨a + b, add_mem ha hb, by rw [map_add, map_add, adj_add, ha', hb']⟩
    | mul x y hx hy ihx ihy =>
      obtain ⟨a, ha, ha'⟩ := ihx
      obtain ⟨b, hb, hb'⟩ := ihy
      exact ⟨b * a, mul_mem hb ha, by rw [map_mul, map_mul, adj_mul hw, ha', hb']⟩
  have normal : ∀ X ∈ Algebra.adjoin (cyc ζ) S, Commute (M X) (adj w (M X)) := by
    intro X hX
    obtain ⟨Y, hY, h⟩ := star X hX
    rw [← h]; exact (adjoin_comm hcomm hX hY).map M
  constructor
  · intro e he hee
    have hs : adj w (M e) = M e := adj_eq_self_of_idempotent_of_commute hw _ (by rw [← map_mul, hee]) (normal e he)
    have hs' : ∀ s : cyc ζ →+* ℂ, adj w (s.mapMatrix e) = s.mapMatrix e := by
      intro s; ext b a
      obtain ⟨y, hy⟩ := exists_conj hN hζ.pow_eq_one (e a b)
      have h3 : (w b : ℂ) * conj (v (e a b)) / w a = v (e b a) := congrFun (congrFun hs b) a
      rw [← hy v, div_eq_iff (weight_coe_ne_zero hw a)] at h3
      have h4 : (w b : cyc ζ) * y = e b a * w a := Subtype.ext (by push_cast; exact h3)
      have h5 := congrArg s h4
      rw [map_mul, map_mul, map_natCast, map_natCast, hy s] at h5
      exact (div_eq_iff (weight_coe_ne_zero hw a)).mpr h5
    have hy : ∀ a, e a a * (1 - e a a) = 0 := fun a =>
      eq_zero_of_small hN hζ.pow_eq_one _ fun s => by
        have := (proj_diag hw (s.mapMatrix e) (by rw [← map_mul, hee]) (hs' s) a).1
        simpa using this
    have hdiag : ∀ a b, b ≠ a → e a b = 0 := fun a b hb => by
      have := (proj_diag hw (M e) (by rw [← map_mul, hee]) hs a).2
        (by have := congrArg v (hy a); rw [map_mul, map_sub, map_one, map_zero] at this; exact this) b hb
      exact Subtype.ext this
    have hedge : ∀ a b, (∃ k, 0 < n k a b) → e a a = e b b := by
      rintro a b ⟨k, hk⟩
      obtain ⟨hlt, ξ, hξ, hsum⟩ := hn k a b
      have hT0 : T k a b ≠ 0 := by
        intro h0
        refine shortSum t₁ t₂ h1 h2 hne _ univ ξ (fun j _ => hξ j) (by simpa using hk)
          (by simpa using hlt) ?_
        rw [← hsum, h0]; rfl
      have hc := congrFun (congrFun (adjoin_comm hcomm he (Algebra.subset_adjoin (hT k))).eq a) b
      rw [Matrix.mul_apply, Matrix.mul_apply,
        sum_eq_single a (fun c _ hc => by rw [hdiag a c hc, zero_mul]) (by simp),
        sum_eq_single b (fun c _ hc => by rw [hdiag c b hc.symm, mul_zero]) (by simp),
        mul_comm] at hc
      exact mul_left_cancel₀ hT0 hc
    have hall : ∀ a b, e a a = e b b := by
      intro a b
      induction hconn a b with
      | rel a b h => exact hedge a b h
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨a₀⟩⟩
    · left; exact Subsingleton.elim _ _
    rcases mul_eq_zero.mp (hy a₀) with h | h
    · left; ext1 a b
      by_cases hab : b = a
      · rw [hab, hall a a₀, h]; rfl
      · exact hdiag a b hab
    · right; ext1 a b
      by_cases hab : b = a
      · rw [hab, hall a a₀, Matrix.one_apply_eq]; exact (sub_eq_zero.mp h).symm
      · rw [hdiag a b hab, Matrix.one_apply_ne' hab]
  · have sq : ∀ x ∈ Algebra.adjoin (cyc ζ) S, x * x = 0 → x = 0 := fun x hx h =>
      hM ((nil_zero hw _ (normal x hx) (by rw [← map_mul, h, map_zero])).trans M.map_zero.symm)
    rintro x hx ⟨k, hk⟩
    have : ∀ k : ℕ, x ^ (k + 1) = 0 → x = 0 := by
      intro k
      induction k with
      | zero => intro h; simpa using h
      | succ k ih =>
        intro h
        refine ih (sq _ (pow_mem hx _) ?_)
        rw [← pow_add, show k + 1 + (k + 1) = k + 1 + 1 + k by ring, pow_add, h, zero_mul]
    exact this k (by rw [pow_succ, hk, zero_mul])

end CellEstimates.HeckeCongruences
end
