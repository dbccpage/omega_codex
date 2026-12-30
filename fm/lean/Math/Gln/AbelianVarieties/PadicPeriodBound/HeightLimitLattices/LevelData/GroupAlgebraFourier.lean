import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.TorsionCongruence.FourierOperatorStatements

open Matrix Fintype
noncomputable section
namespace HeightLimitLattices
namespace Four
open Classical
variable {n N : ℕ} [NeZero N] {G : Type} [Group G] [Fintype G] {R : Type} [Field R] {ζ : R}
  {s : (Fin n → ZMod N) → G}

theorem rightTranslationMatrix_mul (R : Type) [CommRing R] (k k' : G) : rightTranslationMatrix₂ R (k * k') = rightTranslationMatrix₂ R k * rightTranslationMatrix₂ R k' := by
  ext a b
  simp only [rightTranslationMatrix₂, Matrix.mul_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_assoc]
omit [Fintype G] in
theorem rightTranslationMatrix_one (R : Type) [CommRing R] : rightTranslationMatrix₂ R (1 : G) = 1 := by
  ext a b
  simp [rightTranslationMatrix₂, Matrix.one_apply]
theorem rightTranslationMatrix_mulVec (k : G) (v : G → R) (g : G) : (rightTranslationMatrix₂ R k *ᵥ v) g = v (g * k) := by
  simp [rightTranslationMatrix₂, Matrix.mulVec, dotProduct]
theorem pow_val_add (h : IsPrimitiveRoot ζ N) (x y : ZMod N) : ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [← pow_add, ZMod.val_add]
  exact (pow_eq_pow_mod _ h.pow_eq_one).symm
omit [NeZero N] in
theorem chr_comm (a P : Fin n → ZMod N) : chr ζ a P = chr ζ P a := by rw [chr, chr, dotProduct_comm]
theorem chr_add (h : IsPrimitiveRoot ζ N) (a b P : Fin n → ZMod N) : chr ζ (a + b) P = chr ζ a P * chr ζ b P := by
  rw [chr, add_dotProduct, pow_val_add h]; rfl
omit [NeZero N] in
theorem chr_zero (P : Fin n → ZMod N) : chr ζ 0 P = 1 := by simp [chr]
theorem sum_chr (h : IsPrimitiveRoot ζ N) (a : Fin n → ZMod N) :
    ∑ P, chr ζ a P = if a = 0 then (N : R) ^ n else 0 := by
  split_ifs with ha
  · simp [ha, chr_zero]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  have h1 : chr ζ a (Pi.single i 1) ≠ 1 := by
    rw [chr, dotProduct_single, mul_one]
    exact h.pow_ne_one_of_pos_of_lt (by simpa using hi) (ZMod.val_lt _)
  have h2 : ∑ P, chr ζ a P = chr ζ a (Pi.single i 1) * ∑ P, chr ζ a P := by
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addLeft (Pi.single i 1 : Fin n → ZMod N))]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Equiv.coe_addLeft, chr_comm, chr_add h, chr_comm a, chr_comm a]
  by_contra h0
  exact h1 ((mul_eq_right₀ h0).1 h2.symm)
theorem N_ne (h : IsPrimitiveRoot ζ N) : (N : R) ^ n ≠ 0 := pow_ne_zero _ h.neZero'.out

def hat (ζ : R) (f : (Fin n → ZMod N) → R) (a : Fin n → ZMod N) : R := (∑ P, f P * chr ζ (-a) P) / (N : R) ^ n
omit [Fintype G] in
theorem fourierOperator_eq_sum (f) : fourierOperator₂ ζ s f = ∑ a, hat ζ f a • rightTranslationMatrix₂ R (s a) := rfl
theorem inversion (h : IsPrimitiveRoot ζ N) (f : (Fin n → ZMod N) → R) (P) : ∑ a, hat ζ f a * chr ζ a P = f P := by
  have : ∀ a, hat ζ f a * chr ζ a P = (∑ Q, f Q * chr ζ (P - Q) a) / (N : R) ^ n := fun a => by
    rw [hat, div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun Q _ => ?_
    have : chr ζ (-a) Q = chr ζ (-Q) a := by rw [chr, chr, neg_dotProduct, neg_dotProduct, dotProduct_comm]
    rw [sub_eq_add_neg, chr_add h, this, chr_comm a P]; ring
  simp only [this]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_chr h, sub_eq_zero]
  simp [N_ne h]
omit [Fintype G] in
theorem fourierOperator_sum {J : Type} [Fintype J] (c : J → R) (f : J → (Fin n → ZMod N) → R) :
    fourierOperator₂ ζ s (fun P => ∑ j, c j * f j P) = ∑ j, c j • fourierOperator₂ ζ s (f j) := by
  simp only [fourierOperator₂, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [Finset.sum_mul, ← mul_div_assoc, Finset.mul_sum, mul_assoc]
  rw [← Finset.sum_div, Finset.sum_comm]
omit [Fintype G] in
theorem fourierOperator_sub (f f' : (Fin n → ZMod N) → R) : fourierOperator₂ ζ s (f - f') = fourierOperator₂ ζ s f - fourierOperator₂ ζ s f' := by
  simp only [fourierOperator₂, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sub_div, sub_smul]
omit [Fintype G] in
theorem fourierOperator_character (h : IsPrimitiveRoot ζ N) (a) : fourierOperator₂ ζ s (chr ζ a) = rightTranslationMatrix₂ R (s a) := by
  simp only [fourierOperator₂, ← chr_add h, sum_chr h, add_neg_eq_zero]
  rw [Finset.sum_eq_single a] <;> simp +contextual [N_ne h, eq_comm]
theorem translationMatrix_mul_fourierOperator (hs : ∀ a b, s (a + b) = s a * s b) (h : IsPrimitiveRoot ζ N) (a f) :
    rightTranslationMatrix₂ R (s a) * fourierOperator₂ ζ s f = fourierOperator₂ ζ s (chr ζ a * f) := by
  rw [fourierOperator_eq_sum, fourierOperator_eq_sum, Finset.mul_sum, ← Equiv.sum_comp (Equiv.addLeft a) (fun b => hat ζ (chr ζ a * f) b • _)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Equiv.coe_addLeft, Matrix.mul_smul, ← rightTranslationMatrix_mul, ← hs]
  congr 1
  simp only [hat, Pi.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [mul_right_comm, ← chr_add h, mul_comm]
  congr 2
  abel
theorem fourierOperator_mul (hs : ∀ a b, s (a + b) = s a * s b) (h : IsPrimitiveRoot ζ N) (f f') :
    fourierOperator₂ ζ s (f * f') = fourierOperator₂ ζ s f * fourierOperator₂ ζ s f' := by
  rw [fourierOperator_eq_sum f, Finset.sum_mul]
  simp only [Matrix.smul_mul, translationMatrix_mul_fourierOperator hs h]
  rw [← fourierOperator_sum]
  congr 1
  ext P
  simp only [Pi.mul_apply, ← mul_assoc, ← Finset.sum_mul, inversion h]
omit [NeZero N] [Fintype G] in
theorem s_zero (hs : ∀ a b, s (a + b) = s a * s b) : s 0 = 1 := by simpa using hs 0 0
omit [Fintype G] in
theorem fourierOperator_apply (f) (g g' : G) : fourierOperator₂ ζ s f g g' = ∑ a, if g * s a = g' then hat ζ f a else 0 := by
  simp [fourierOperator_eq_sum, Matrix.sum_apply, rightTranslationMatrix₂]
theorem norm_sum_le {ζ : ℂ} (h : IsPrimitiveRoot ζ N) {f : (Fin n → ZMod N) → ℂ} {c : ℝ} (hf : ∀ P, ‖f P‖ ≤ c) (a) :
    ‖∑ P, f P * chr ζ a P‖ ≤ N ^ n * c := by
  refine (norm_sum_le_of_le _ (n := fun _ => c) fun P _ => ?_).trans (by simp)
  rw [norm_mul, chr, norm_pow, h.norm'_eq_one (NeZero.ne N), one_pow, mul_one]
  exact hf P
theorem fourierOperator_mulVec_normSq_le {ζ : ℂ} (h : IsPrimitiveRoot ζ N) (f : (Fin n → ZMod N) → ℂ) (c : ℝ) (hf : ∀ P, ‖f P‖ ≤ Real.exp c)
    (v : G → ℂ) : ∑ g, ‖(fourierOperator₂ ζ s f *ᵥ v) g‖ ^ 2 ≤ Real.exp (2 * (c + n * Real.log N)) * ∑ g, ‖v g‖ ^ 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hh : ∀ a, ‖hat ζ f a‖ ≤ Real.exp c := fun a => by
    rw [hat, norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity), mul_comm]
    exact norm_sum_le h hf _
  have h1 : ∀ g, ‖(fourierOperator₂ ζ s f *ᵥ v) g‖ ^ 2 ≤ Real.exp c ^ 2 * ((N : ℝ) ^ n * ∑ a, ‖v (g * s a)‖ ^ 2) := fun g => by
    have e : (fourierOperator₂ ζ s f *ᵥ v) g = ∑ a, hat ζ f a * v (g * s a) := by
      rw [fourierOperator_eq_sum, Matrix.sum_mulVec, Finset.sum_apply]
      simp only [Matrix.smul_mulVec, Pi.smul_apply, rightTranslationMatrix_mulVec, smul_eq_mul]
    have l : ‖(fourierOperator₂ ζ s f *ᵥ v) g‖ ≤ Real.exp c * ∑ a, ‖v (g * s a)‖ := by
      rw [e, Finset.mul_sum]
      exact norm_sum_le_of_le _ fun a _ => by rw [norm_mul]; gcongr; exact hh a
    refine (pow_le_pow_left₀ (norm_nonneg _) l 2).trans ?_
    rw [mul_pow]
    gcongr
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => ‖v (g * s a)‖)
  refine (Finset.sum_le_sum fun g _ => h1 g).trans (le_of_eq ?_)
  have h2 : ∀ a, ∑ g, ‖v (g * s a)‖ ^ 2 = ∑ g, ‖v g‖ ^ 2 := fun a =>
    Equiv.sum_comp (Equiv.mulRight (s a)) fun g => ‖v g‖ ^ 2
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  simp only [h2]
  rw [two_mul, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log hN]
  simp
  ring
theorem trace_idem {b : Matrix G G ℂ} (h : b * b = b) : b.trace = b.rank := by
  have hi : IsIdempotentElem (Matrix.toLin' b) := by
    change Matrix.toLin' b ∘ₗ Matrix.toLin' b = _
    rw [← Matrix.toLin'_mul, h]
  have := (LinearMap.IsIdempotentElem.isProj_range _ hi).trace
  rw [Matrix.trace_toLin'_eq] at this
  exact this
end Four

open Four Classical in
theorem fourierOperatorStatement_holds : FourierOperatorStatement := by
  intro n N _ G _ _ s hs hi
  refine ⟨fun R _ k k' => ⟨rightTranslationMatrix_mul R k k', rightTranslationMatrix_one R⟩, fun k v _ => ?_, fun h => fourierOperator_mul hs h, fun h => fourierOperator_character h,
    fun {R} _ ζ h => ?_, fun _ => fourierOperator_sub, fun _ => fourierOperator_sum, fun σ ζ f => ?_, fun {L} _ _ ζ h f c hf g g' => ?_,
    fun h f c hf v _ => fourierOperator_mulVec_normSq_le h f c hf v, fun {ζ} h Bad => ?_⟩
  · simp only [rightTranslationMatrix_mulVec, mul_zero, Real.exp_zero, one_mul]
    exact (Equiv.sum_comp (Equiv.mulRight k) fun g => ‖v g‖ ^ 2).le
  · have : (1 : (Fin n → ZMod N) → R) = chr ζ 0 := funext fun P => (chr_zero P).symm
    rw [this, fourierOperator_character h, s_zero hs, rightTranslationMatrix_one]
  · ext g g'
    simp [fourierOperator_apply, hat, chr, apply_ite σ]
  · have e : ∀ a, (N : L) ^ n * hat ζ f a = ∑ P, f P * chr ζ (-a) P := fun a => mul_div_cancel₀ _ (N_ne h)
    rw [Matrix.smul_apply, fourierOperator_apply, smul_eq_mul]
    by_cases hx : ∃ a, g * s a = g'
    · obtain ⟨a, rfl⟩ := hx
      simp only [mul_right_inj, hi.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true, e]
      refine ⟨IsIntegral.sum _ fun P _ => (hf P).1.mul ((h.isIntegral (NeZero.pos N)).pow _), fun σ => ?_⟩
      simpa [chr] using Four.norm_sum_le (h.map_of_injective σ.injective) (f := fun P => σ (f P))
        (fun P => (hf P).2 σ) (-a)
    · simp only [not_exists.1 hx, if_false, Finset.sum_const_zero, mul_zero, map_zero, norm_zero]
      exact ⟨isIntegral_zero, fun σ => mul_nonneg (by positivity) ((norm_nonneg _).trans ((hf 0).2 σ))⟩
  · let i : (Fin n → ZMod N) → ℂ := fun P => if P ∈ Bad then 1 else 0
    have hii : i * i = i := by ext P; simp only [i, Pi.mul_apply]; split_ifs <;> simp
    refine ⟨fourierOperator₂ ζ s i, le_of_eq ?_, fun f c hf v hv => ?_⟩
    · have t := trace_idem ((fourierOperator_mul hs h i i).symm.trans (by rw [hii]))
      have d : ∀ g, fourierOperator₂ ζ s i g g = (Bad.card : ℂ) / (N : ℂ) ^ n := fun g => by
        have : ∀ a, g * s a = g ↔ a = 0 := fun a => by rw [mul_eq_left, ← s_zero hs, hi.eq_iff]
        simp [fourierOperator_apply, this, hat, chr_zero, i]
      have : ((fourierOperator₂ ζ s i).rank : ℂ) * (N : ℂ) ^ n = Bad.card * card G := by
        rw [← t, Matrix.trace]
        simp only [Matrix.diag, d, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have := N_ne (n := n) h
        field_simp
      exact_mod_cast this
    · have e : fourierOperator₂ ζ s f *ᵥ v = fourierOperator₂ ζ s (f - f * i) *ᵥ v := by
        rw [fourierOperator_sub, fourierOperator_mul hs h, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, sub_zero]
      rw [e]
      refine fourierOperator_mulVec_normSq_le h _ c (fun P => ?_) v
      by_cases hP : P ∈ Bad
      · simp [i, hP, Real.exp_nonneg]
      · simpa [i, hP] using hf P hP

end HeightLimitLattices
