import Gln.AnabelianGeometry.ReciprocityLaw.Prym.OrbitInertia

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Orbit.Twist
open Finset

variable {F : Type} [Field F] {U : ValuationSubring F} {a b c z : F} {δ τ : RingAut F} {f : ℕ}

theorem pow_apply_of_fixed (h : δ a = a) (j : ℕ) : (δ ^ j) a = a :=
  pow_mem (show δ ∈ MulAction.stabilizer _ a from h) j

theorem pow_apply_of_eigenvector (ha : δ a = a) (h : δ z = a * z) (j : ℕ) :
    (δ ^ j) z = a ^ j * z := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', RingAut.mul_apply, ih, map_mul, map_pow, ha, h, pow_succ, mul_assoc]

theorem inv_mem_of_one_le (h : 1 ≤ U.valuation a) : a⁻¹ ∈ U :=
  U.mem_of_valuation_le_one _ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)

theorem valuation_lt_one_iff : U.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ U := by
  rw [← U.mem_nonunits_iff, U.mem_nonunits_iff_or]

def Near (U : ValuationSubring F) (a b : F) : Prop := U.valuation (a - b) < 1

namespace Near

theorem refl (a : F) : Near U a a := by simp [Near]

theorem symm (h : Near U a b) : Near U b a := by rwa [Near, Valuation.map_sub_swap]

theorem trans (h : Near U a b) (h' : Near U b c) : Near U a c := by
  simpa [Near] using U.valuation.map_add_lt h h'

theorem mem (h : Near U a b) (hb : b ∈ U) : a ∈ U := by
  simpa using add_mem (U.mem_of_valuation_le_one _ (le_of_lt h)) hb

theorem valuation_eq_one (h : Near U a b) (hb : U.valuation b = 1) : U.valuation a = 1 :=
  (U.valuation.map_eq_of_sub_lt (lt_of_lt_of_eq h hb.symm)).trans hb

theorem add_right (h : Near U a b) (c : F) : Near U (a + c) (b + c) := by
  rwa [Near, add_sub_add_right_eq_sub]

theorem mul_left (h : Near U a b) (hc : c ∈ U) : Near U (c * a) (c * b) := by
  rw [Near, ← mul_sub, map_mul]
  exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 hc)).trans_lt h

theorem inv (h : Near U a b) (hb : U.valuation b = 1) : Near U a⁻¹ b⁻¹ := by
  have ha := h.valuation_eq_one hb
  rw [Near, inv_sub_inv (by rintro rfl; simp at ha) (by rintro rfl; simp at hb), map_div₀, map_mul,
    ha, hb, mul_one, div_one]
  exact h.symm

theorem pow (h : Near U z 1) (n : ℕ) : Near U (z ^ n) 1 := by
  induction n with
  | zero => simpa using refl 1
  | succ n ih => exact .trans (by simpa [pow_succ] using h.mul_left (ih.mem U.one_mem)) ih

theorem sum (h : Near U z 1) {a : ℕ → F} (ha : ∀ i, a i ∈ U) (s : Finset ℕ) :
    Near U (∑ i ∈ s, a i * z ^ i) (∑ i ∈ s, a i) := by
  rw [Near, ← sum_sub_distrib]
  exact U.valuation.map_sum_lt one_ne_zero fun i _ => by
    simpa [Near] using (h.pow i).mul_left (ha i)

theorem exists_root (h : Near U (z ^ f) 1) (hf : f ≠ 0) (ha : IsPrimitiveRoot a f) :
    ∃ j : ℕ, Near U (a ^ j * z) 1 := by
  have : NeZero f := ⟨hf⟩
  by_contra! hfar
  refine not_le_of_gt h.symm ?_
  rw [← one_pow (M := F) f, ha.pow_sub_pow_eq_prod_sub_mul _ _ hf.bot_lt, map_prod]
  refine one_le_prod' fun ξ hξ => ?_
  obtain ⟨j, -, rfl⟩ := ha.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset hf.bot_lt 1).1 hξ)
  exact not_lt.1 fun h => hfar j (symm h)

end Near

theorem sum_resolvents (hf : f ≠ 0) (ha : IsPrimitiveRoot a f) (hδ : δ a = a) (hz : δ z = a * z)
    (hz₀ : z ≠ 0) (x : F) :
    ∑ i ∈ range f, (∑ j ∈ range f, (δ ^ j) (x * z⁻¹ ^ i)) * z ^ i = f * x := by
  have hterm (i j : ℕ) : (δ ^ j) (x * z⁻¹ ^ i) * z ^ i = (a⁻¹ ^ j) ^ i * (δ ^ j) x := by
    rw [map_mul, map_pow, map_inv₀, pow_apply_of_eigenvector hδ hz, mul_assoc, ← mul_pow, mul_inv,
      inv_mul_cancel_right₀ hz₀, mul_comm, inv_pow a]
  simp only [sum_mul, hterm]
  rw [sum_comm, sum_eq_single_of_mem 0 (mem_range.2 hf.bot_lt)]
  · simp
  · intro j hj hj₀
    rw [← sum_mul, geom_sum_eq (ha.inv.pow_ne_one_of_pos_of_lt hj₀ (mem_range.1 hj)),
      pow_right_comm, ha.inv.pow_eq_one]
    simp

variable {p : ℕ} [Fact p.Prime] [Algebra (PadicAlgCl p) F] {ω : PadicAlgCl p}
  {C C' : IntermediateField (PadicAlgCl p) F}

def Keeps (U : ValuationSubring F) (C : IntermediateField (PadicAlgCl p) F) (τ : RingAut F) : Prop :=
  ∀ x ∈ C, x ∈ U → τ x ∈ U

def IsInertial (U : ValuationSubring F) (C : IntermediateField (PadicAlgCl p) F) (τ : RingAut F) :
    Prop :=
  ∀ x ∈ C, x ∈ U → Near U (τ x) x

theorem IsInertial.keeps (h : IsInertial U C τ) : Keeps U C τ := fun x hC hU => (h x hC hU).mem hU

theorem IsInertial.mem (h : IsInertial U C τ) (ha : a ∈ C) (hτ : τ a ∈ U) : a ∈ U := by
  by_contra hU
  have hsmall : Near U a⁻¹ 0 := by rw [Near, sub_zero, valuation_lt_one_iff, inv_inv]; exact .inr hU
  have := (h _ (inv_mem ha) (hsmall.mem U.zero_mem)).trans hsmall
  rw [Near, sub_zero, valuation_lt_one_iff] at this
  obtain rfl : a = 0 := by simpa [hτ] using this
  exact hU U.zero_mem

theorem Keeps.valuation_eq_one (h : Keeps U C τ) (hC : a ∈ C) (ha : U.valuation a = 1) :
    U.valuation (τ a) = 1 := by
  refine ((U.valuation_le_one_iff _).2 (h a hC (U.mem_of_valuation_le_one _ ha.le))).eq_of_not_lt ?_
  rw [valuation_lt_one_iff, ← map_inv₀, map_eq_zero, not_or, not_not]
  exact ⟨by rintro rfl; simp at ha, h _ (inv_mem hC) (inv_mem_of_one_le ha.ge)⟩

variable (hU : ∀ c : PadicAlgCl p, algebraMap _ F c ∈ U ↔ ‖c‖ ≤ 1)
include hU

theorem valuation_constant_lt_one (c : PadicAlgCl p) :
    U.valuation (algebraMap _ F c) < 1 ↔ ‖c‖ < 1 := by
  obtain rfl | hc := eq_or_ne c 0
  · simp
  · rw [valuation_lt_one_iff, ← map_inv₀, hU]
    simp [hc, one_lt_inv_iff₀]

theorem rootOfUnity_mem (hf : f ≠ 0) (h : ω ^ f = 1) : algebraMap _ F ω ∈ U :=
  (hU ω).2 (norm_eq_one_of_pow_eq_one hf h).le

theorem eq_of_near_rootOfUnity (hf : ¬ p ∣ f) {ξ : PadicAlgCl p} (hω : ω ^ f = 1) (hξ : ξ ^ f = 1)
    (h : Near U (algebraMap _ F ω) (algebraMap _ F ξ)) : ω = ξ := by
  have hnorm := norm_eq_one_of_pow_eq_one (ne_zero_of_not_dvd hf) hξ
  have hne : ξ ≠ 0 := norm_ne_zero_iff.1 (hnorm ▸ one_ne_zero)
  rw [Near, ← map_sub, valuation_constant_lt_one hU] at h
  exact (div_eq_one_iff_eq hne).1 (eq_one_of_norm_sub_one_lt hf (by rw [div_pow, hω, hξ, div_one])
    (by rwa [div_sub_one hne, norm_div, hnorm, div_one]))

theorem exists_constant_not_near (x : ℕ → F) (n : ℕ) :
    ∃ c : PadicAlgCl p, algebraMap _ F c ∈ U ∧ ∀ j < n, ¬ Near U (x j) (algebraMap _ F c) := by
  have hp : p.Prime := Fact.out
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p * n + 1)
  have hpow (k : ℕ) : (ξ ^ k) ^ (p * n + 1) = 1 := by rw [pow_right_comm, hξ.pow_eq_one, one_pow]
  by_contra! h
  choose j hj hnear using fun k => h _ (rootOfUnity_mem hU (Nat.succ_ne_zero _) (hpow k))
  obtain ⟨k, hk, l, hl, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := range (p * n + 1))
    (t := range n) (by simpa using Nat.le_mul_of_pos_left n hp.pos) fun k _ => mem_range.2 (hj k)
  exact hne (hξ.pow_inj (mem_range.1 hk) (mem_range.1 hl) (eq_of_near_rootOfUnity hU
    (by simpa [Nat.dvd_add_right] using hp.ne_one) (hpow k) (hpow l)
    ((hnear k).symm.trans (he ▸ hnear l))))

theorem exists_near_of_split (hf : ¬ p ∣ f) (hω : IsPrimitiveRoot ω f)
    (hδ : ∀ c : PadicAlgCl p, δ (algebraMap _ F c) = algebraMap _ F c)
    (htrace : ∀ x ∈ C', ∑ j ∈ range f, (δ ^ j) x ∈ C) (hzC : z ∈ C')
    (hδz : δ z = algebraMap _ F ω * z) (hz : Near U z 1) (hτ : Keeps U C τ) (hτz : Near U (τ z) 1)
    {x : F} (hxC : x ∈ C') (hxU : x ∈ U) : ∃ b ∈ C, b ∈ U ∧ Near U x b ∧ Near U (τ x) (τ b) := by
  have hf₀ := ne_zero_of_not_dvd hf
  have := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) F).injective
  have hzunit := hz.valuation_eq_one (map_one _)
  obtain ⟨c, hc, hfar⟩ := exists_constant_not_near hU (fun j => (δ ^ j) x) f
  obtain ⟨y, hy⟩ : ∃ y, y = (x - algebraMap _ F c)⁻¹ := ⟨_, rfl⟩
  have hyunit : U.valuation y = 1 := by
    rw [hy, map_inv₀, inv_eq_one]
    exact ((U.valuation_le_one_iff _).2 (sub_mem hxU hc)).eq_of_not_lt (hfar 0 hf₀.bot_lt)
  let a (i : ℕ) : F := (f : F)⁻¹ * ∑ j ∈ range f, (δ ^ j) (y * z⁻¹ ^ i)
  have haC (i) : a i ∈ C := mul_mem (inv_mem (natCast_mem C f)) (htrace _
    (mul_mem (hy ▸ inv_mem (sub_mem hxC (C'.algebraMap_mem c))) (pow_mem (inv_mem hzC) i)))
  have haU (i) : a i ∈ U := by
    refine mul_mem ?_ (sum_mem fun j hj => ?_)
    · simpa using (hU (f : PadicAlgCl p)⁻¹).2 (by rw [norm_inv, norm_natCast_eq_one hf, inv_one])
    rw [map_mul, map_pow, hy, map_inv₀, map_inv₀, map_sub, pow_apply_of_fixed (hδ c),
      pow_apply_of_eigenvector (hδ ω) hδz, mul_inv, ← inv_pow, ← map_inv₀]
    exact mul_mem (inv_mem_of_one_le (not_lt.1 (hfar j (mem_range.1 hj)))) (pow_mem (mul_mem
      (pow_mem (rootOfUnity_mem hU hf₀ hω.inv.pow_eq_one) j) (inv_mem_of_one_le hzunit.ge)) i)
  have hsum : ∑ i ∈ range f, a i * z ^ i = y := by
    simp only [a, mul_assoc, ← mul_sum]
    rw [sum_resolvents hf₀ (hω.map_of_injective (algebraMap _ F).injective) (hδ ω) hδz
      (by rintro rfl; simp at hzunit), inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hf₀)]
  have hnear := hsum ▸ hz.sum haU (range f)
  have hτnear : Near U (τ y) (τ (∑ i ∈ range f, a i)) := by
    simpa only [← hsum, map_sum, map_mul, map_pow] using
      hτz.sum (fun i => hτ _ (haC i) (haU i)) (range f)
  have hbC : ∑ i ∈ range f, a i ∈ C := sum_mem fun i _ => haC i
  have hb := hnear.symm.valuation_eq_one hyunit
  obtain rfl : x = y⁻¹ + algebraMap _ F c := by simp [hy]
  refine ⟨_, add_mem (inv_mem hbC) (C.algebraMap_mem c), add_mem (inv_mem_of_one_le hb.ge) hc,
    (hnear.inv hb).add_right _, ?_⟩
  simp only [map_add, map_inv₀]
  exact (hτnear.inv (hτ.valuation_eq_one hbC hb)).add_right _

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Orbit.Twist
