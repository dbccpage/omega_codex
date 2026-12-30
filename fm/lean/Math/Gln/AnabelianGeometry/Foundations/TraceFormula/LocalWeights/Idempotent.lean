import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.NormAndCharacters
noncomputable section
open Classical Polynomial Matrix Pointwise TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE

variable {ka D : Type} [Field ka] [Fintype ka] [CommRing D]

def AgreementIdempotent (l r : ka →+* D) : D := -∑ c : kaˣ, l c * r ((c⁻¹ : kaˣ) : ka)

theorem agreementIdempotent_mul_left_eq_mul_right (l r : ka →+* D) (d : ka) : AgreementIdempotent l r * l d = AgreementIdempotent l r * r d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  lift d to kaˣ using hd.isUnit
  simp only [AgreementIdempotent, neg_mul, Finset.sum_mul, neg_inj]
  refine Fintype.sum_equiv (Equiv.mulRight d) _ _ fun c => ?_
  rw [Equiv.coe_mulRight, mul_assoc (l _) (r _) (r _), ← map_mul r, ← Units.val_mul, mul_inv, inv_mul_cancel_right, Units.val_mul, map_mul]
  ring

theorem sum_units_pow_prime_pow_mul_inv {p f i : ℕ} (hp : p.Prime) (hq : Fintype.card ka = p ^ f) (hi : i < f) :
    ∑ c : kaˣ, (c : ka) ^ p ^ i * ((c⁻¹ : kaˣ) : ka) = if i = 0 then -1 else 0 := by
  have h1 : 1 ≤ p ^ i := Nat.one_le_pow _ _ hp.pos
  have h2 : p ^ i < p ^ f := Nat.pow_lt_pow_right hp.one_lt hi
  have h3 : ∀ c : kaˣ, (c : ka) ^ p ^ i * ((c⁻¹ : kaˣ) : ka) = c ^ (p ^ i - 1) := fun c => by
    conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ, mul_assoc, Units.mul_inv, mul_one]
  simp only [h3]
  rw [FiniteField.sum_pow_units, hq]
  refine if_congr ⟨fun h => ?_, fun h => by simp [h]⟩ rfl rfl
  by_contra h0
  have := Nat.one_lt_pow h0 hp.one_lt
  have := Nat.le_of_dvd (by omega) h
  omega

theorem iterate_agreementIdempotent {p : ℕ} (l r : ka →+* D) (Fr : D →+* D) (hl : ∀ c, Fr (l c) = l (c ^ p)) (hr : ∀ c, Fr (r c) = r c) (i : ℕ) :
    Fr^[i] (AgreementIdempotent l r) = -∑ c : kaˣ, l (c ^ p ^ i) * r ((c⁻¹ : kaˣ) : ka) := by
  induction i with
  | zero => simp [AgreementIdempotent]
  | succ i ih => simp only [Function.iterate_succ_apply', ih, map_neg, map_sum, map_mul, hl, hr, ← pow_mul, ← pow_succ]

theorem iterate_frobenius_agreementIdempotent {p f : ℕ} (hq : Fintype.card ka = p ^ f) (l r : ka →+* D) (Fr : D →+* D) (hl : ∀ c, Fr (l c) = l (c ^ p)) (hr : ∀ c, Fr (r c) = r c) (i : ℕ) :
    Fr^[f * i] (AgreementIdempotent l r) = AgreementIdempotent l r := by
  simp only [iterate_agreementIdempotent l r Fr hl hr, pow_mul, ← hq, FiniteField.pow_card_pow]; rfl

theorem prod_range_mul_eq_prod_prod_add_mul₂ (G : ℕ → D) (f n : ℕ) : ∏ i ∈ Finset.range (f * n), G i = ∏ j ∈ Finset.range f, ∏ i ∈ Finset.range n, G (j + f * i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, Finset.prod_range_add, ih]; simp only [Finset.prod_range_succ, Finset.prod_mul_distrib, add_comm]

theorem prod_iterate_one_add_agreementIdempotent_mul_eq {p f : ℕ} [Fact p.Prime] [CharP ka p] (hq : Fintype.card ka = p ^ f) (hf : 1 ≤ f) (l r : ka →+* D) (Fr : D →+* D)
    (hl : ∀ c, Fr (l c) = l (c ^ p)) (hr : ∀ c, Fr (r c) = r c) (n : ℕ) (w g : D) (hg : Fr g = g)
    (h : AgreementIdempotent l r * ∏ i ∈ Finset.range n, (1 + Fr^[f * i] w) = AgreementIdempotent l r * g) :
    ∏ i ∈ Finset.range (f * n), Fr^[i] (1 + AgreementIdempotent l r * w) = g := by
  have hp : p.Prime := Fact.out
  have hit := iterate_agreementIdempotent l r Fr hl hr
  have hfix := iterate_frobenius_agreementIdempotent hq l r Fr hl hr
  have hlr := agreementIdempotent_mul_left_eq_mul_right l r
  have h1 : ∑ i ∈ Finset.range f, Fr^[i] (AgreementIdempotent l r) = 1 := by
    have htr : ∀ c : ka, l (∑ i ∈ Finset.range f, c ^ p ^ i) = r (∑ i ∈ Finset.range f, c ^ p ^ i) := fun c => by
      have h2 := Finset.sum_range_succ' (fun i => c ^ p ^ i) f
      rw [Finset.sum_range_succ, ← hq, FiniteField.pow_card, pow_zero, pow_one, add_left_inj] at h2
      obtain ⟨m, hm⟩ := (mem_bot_iff_intCast p ka).1 ((Subfield.mem_bot_iff_pow_eq_self ka p (x := ∑ i ∈ Finset.range f, c ^ p ^ i)).2 (by
        rw [sum_pow_char]; simp only [← pow_mul, ← pow_succ]; exact h2.symm))
      rw [← hm, map_intCast, map_intCast]
    simp only [hit]
    rw [Finset.sum_neg_distrib, Finset.sum_comm]
    simp only [← Finset.sum_mul, ← map_sum, htr, ← map_mul]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun i hi => sum_units_pow_prime_pow_mul_inv hp hq (Finset.mem_range.1 hi)]
    simp [show 0 < f from hf]
  generalize AgreementIdempotent l r = e at *
  have h2 : ∀ i < f, e * Fr^[i] e = if i = 0 then e else 0 := fun i hi => by
    rw [hit, mul_neg, Finset.mul_sum]
    simp only [← mul_assoc, hlr]
    simp only [mul_assoc, ← map_mul, ← Finset.mul_sum, ← map_sum, sum_units_pow_prime_pow_mul_inv hp hq hi]
    split_ifs <;> simp
  have h3 : e * e = e := h2 0 hf
  have h4 : ∀ m, ∏ i ∈ Finset.range m, (1 + e * Fr^[f * i] w) = 1 + e * (∏ i ∈ Finset.range m, (1 + Fr^[f * i] w) - 1) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ih]
      linear_combination ((∏ i ∈ Finset.range m, (1 + Fr^[f * i] w) - 1) * Fr^[f * m] w) * h3
  have h5 : ∀ m ≤ f, ∏ j ∈ Finset.range m, (1 + Fr^[j] e * (g - 1)) = 1 + (∑ j ∈ Finset.range m, Fr^[j] e) * (g - 1) := fun m hm => by
    induction m with
    | zero => simp
    | succ m ih =>
      have : (∑ j ∈ Finset.range m, Fr^[j] e) * Fr^[m] e = 0 := by
        rw [Finset.sum_mul]
        refine Finset.sum_eq_zero fun j hj => ?_
        have := Finset.mem_range.1 hj
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le this.le
        rw [Function.iterate_add_apply, ← iterate_map_mul, h2 d (by omega), if_neg (by omega), iterate_map_zero]
      rw [Finset.prod_range_succ, Finset.sum_range_succ, ih (by omega)]
      linear_combination (g - 1) ^ 2 * this
  have h6 : ∀ j, ∏ i ∈ Finset.range n, Fr^[j + f * i] (1 + e * w) = 1 + Fr^[j] e * (g - 1) := fun j => by
    have : ∏ i ∈ Finset.range n, Fr^[f * i] (1 + e * w) = 1 + e * (g - 1) := by
      simp only [iterate_map_add, iterate_map_one, iterate_map_mul, hfix]
      rw [h4, mul_sub, h, mul_sub]
    simp only [Function.iterate_add_apply]
    rw [← RingHom.coe_pow Fr j, ← map_prod, this, map_add, map_mul, map_sub, map_one, RingHom.coe_pow, Function.iterate_fixed hg]
  rw [prod_range_mul_eq_prod_prod_add_mul₂]
  simp only [h6]
  rw [h5 f le_rfl, h1]; ring
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
