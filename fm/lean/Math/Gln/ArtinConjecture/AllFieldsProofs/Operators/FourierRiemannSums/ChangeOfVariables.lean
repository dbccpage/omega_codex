import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.Operators.FourierRiemannSums.GridSums
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
noncomputable section
open Matrix
namespace ArtinAllFieldsProofs.AdelicMatrixGridSums

section one
variable {𝕜 : Type} [Field 𝕜]

theorem sum_range_periodic (g : ℕ → 𝕜) (N : ℕ) (h : ∀ a, g (a + N) = g a) (t : ℕ) :
    ∑ a ∈ Finset.range (t * N), g a = t * ∑ a ∈ Finset.range N, g a := by
  have hp : ∀ s a, g (a + N * s) = g a := fun s => by
    induction s with
    | zero => simp
    | succ s ih => intro a; rw [Nat.mul_succ, ← add_assoc, h, ih]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have : ∑ x ∈ Finset.range N, g (t * N + x) = ∑ x ∈ Finset.range N, g x :=
      Finset.sum_congr rfl fun x _ => by rw [add_comm, mul_comm, hp]
    rw [this]; push_cast; ring

theorem sum_range_dvd (g : ℕ → 𝕜) (j : ℕ) (hj : 0 < j) (h : ∀ a, ¬ j ∣ a → g a = 0) (N : ℕ) :
    ∑ a ∈ Finset.range (j * N), g a = ∑ a ∈ Finset.range N, g (j * a) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Finset.sum_range_succ', add_zero]
    rw [Finset.sum_eq_zero fun x hx => h _ ?_, zero_add]
    rw [Finset.mem_range] at hx
    intro hd
    have h2 : (i + 1) ∣ (i + 1) * N + (x + 1) - (i + 1) * N := Nat.dvd_sub hd (dvd_mul_right _ _)
    rw [Nat.add_sub_cancel_left] at h2
    exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)

theorem sum_range_mul_mod (g : ℕ → 𝕜) (j : ℕ) (hj : 0 < j) (h : ∀ a, ¬ j ∣ a → g a = 0) (N : ℕ) :
    ∑ a ∈ Finset.range (j * N), g ((j * a) % (j * N)) = j * ∑ a ∈ Finset.range (j * N), g a := by
  have hper : ∀ a, g ((j * (a + N)) % (j * N)) = g ((j * a) % (j * N)) := fun a => by rw [mul_add, Nat.add_mod_right]
  rw [sum_range_periodic (fun a => g ((j * a) % (j * N))) N hper j, sum_range_dvd g j hj h N]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  rw [Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left ha hj)]

end one

theorem JInt.of_pow_mul {j m t : ℕ} (hj : j.Prime) {x : ℚ} (h : JInt j m ((j : ℚ) ^ t * x)) (ht : t ≤ m) : JInt j (m - t) x := by
  obtain ⟨a, b, hb, e⟩ := h
  refine ⟨a, b, hb, ?_⟩
  have hj0 : (j : ℚ) ^ t ≠ 0 := pow_ne_zero _ (by exact_mod_cast hj.ne_zero)
  have : (j : ℚ) ^ m = (j : ℚ) ^ t * (j : ℚ) ^ (m - t) := by rw [← pow_add, Nat.add_sub_cancel' ht]
  rw [this, mul_assoc, mul_assoc] at e
  exact mul_left_cancel₀ hj0 e

theorem JInt.pow_mul_mono {j t t' : ℕ} {x : ℚ} (h : JInt j 0 ((j : ℚ) ^ t * x)) (ht : t ≤ t') : JInt j 0 ((j : ℚ) ^ t' * x) := by
  have := h.mul_int ((j : ℤ) ^ (t' - t))
  convert this using 1
  push_cast
  rw [mul_right_comm, ← pow_add, Nat.add_sub_cancel' ht]

theorem jInt_pow_den {j : ℕ} (hj : j.Prime) (x : ℚ) : JInt j 0 ((j : ℚ) ^ padicValNat j x.den * x) := by
  have := jInt_mul_den hj x le_rfl (jInt_pow_mul_int j (padicValNat j x.den) hj 1)
  simpa using this

theorem JInt.int_dvd {j m : ℕ} (hj : j.Prime) {x : ℤ} (h : JInt j m (x : ℚ)) : (j : ℤ) ^ m ∣ x := by
  obtain ⟨a, b, hb, e⟩ := h
  have e' : x * (b : ℤ) = (j : ℤ) ^ m * a := by exact_mod_cast e
  have hc : IsCoprime ((j : ℤ) ^ m) (b : ℤ) := by
    apply IsCoprime.pow_left
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact_mod_cast (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hj).2 hb)).symm
  exact hc.dvd_of_dvd_mul_right ⟨a, by rw [e']⟩

theorem JInt.approx {j : ℕ} (hj : j.Prime) {x : ℚ} (h : JInt j 0 x) (n : ℕ) : ∃ C : ℕ, JInt j n (x - C) := by
  obtain ⟨a, b, hb, e⟩ := h
  haveI : NeZero (j ^ n) := ⟨pow_ne_zero _ hj.ne_zero⟩
  have hcop : Nat.Coprime b (j ^ n) := Nat.Coprime.pow_right _ (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hj).2 hb))
  set C := ((a : ZMod (j ^ n)) * (b : ZMod (j ^ n))⁻¹).val
  have hz : ((C : ℤ) * b : ZMod (j ^ n)) = (a : ZMod (j ^ n)) := by
    have h1 : ((C : ℤ) : ZMod (j ^ n)) = (a : ZMod (j ^ n)) * (b : ZMod (j ^ n))⁻¹ := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    push_cast
    rw [Int.cast_natCast] at h1
    rw [h1, mul_assoc, mul_comm ((b : ZMod (j ^ n))⁻¹), ZMod.coe_mul_inv_eq_one b hcop, mul_one]
  have hdiv : ((j ^ n : ℕ) : ℤ) ∣ (C : ℤ) * b - a := by
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub a ((C : ℤ) * b) (j ^ n)).1 ?_
    rw [← hz]; push_cast; ring
  obtain ⟨s, hs⟩ := hdiv
  refine ⟨C, -s, b, hb, ?_⟩
  have hs' : ((C : ℚ) * b - a) = (j : ℚ) ^ n * s := by exact_mod_cast hs
  rw [pow_zero, one_mul] at e
  push_cast
  linear_combination e - hs'

variable {D : Type} [Fintype D] [DecidableEq D] {𝕜 : Type} [Field 𝕜]

def Good (j : ℕ) (f : (D → ℚ) → 𝕜) (m₀ : ℕ) : Prop :=
  (∀ q, f q ≠ 0 → ∀ d, JInt j 0 ((j : ℚ) ^ m₀ * q d)) ∧ ∀ m, m₀ ≤ m → ∀ q q', (∀ d, JInt j m (q d - q' d)) → f q = f q'

theorem Good.mono {j : ℕ} {f : (D → ℚ) → 𝕜} {m₀ m₁ : ℕ} (h : Good j f m₀) (hle : m₀ ≤ m₁) : Good j f m₁ :=
  ⟨fun q hq d => (h.1 q hq d).pow_mul_mono hle, fun m hm => h.2 m (hle.trans hm)⟩

def HasIntegralScaledEntries (j : ℕ) (B : Matrix D D ℚ) (t : ℕ) : Prop := ∀ a b, JInt j 0 ((j : ℚ) ^ t * B a b)

theorem exists_bnd_matrix {j : ℕ} (hj : j.Prime) (B : Matrix D D ℚ) : ∃ t, HasIntegralScaledEntries j B t :=
  ⟨Finset.univ.sup fun x : D × D => padicValNat j (B x.1 x.2).den, fun a b =>
    (jInt_pow_den hj (B a b)).pow_mul_mono (Finset.le_sup (f := fun x : D × D => padicValNat j (B x.1 x.2).den) (Finset.mem_univ (a, b)))⟩

theorem HasIntegralScaledEntries.mono {j : ℕ} {B : Matrix D D ℚ} {t t' : ℕ} (h : HasIntegralScaledEntries j B t) (ht : t ≤ t') : HasIntegralScaledEntries j B t' :=
  fun a b => (h a b).pow_mul_mono ht

theorem HasIntegralScaledEntries.mulVec {j : ℕ} (hj : j.Prime) {B : Matrix D D ℚ} {t m : ℕ} (h : HasIntegralScaledEntries j B t) {x : D → ℚ} (hx : ∀ d, JInt j m (x d))
    (a : D) : JInt j m ((j : ℚ) ^ t * (B *ᵥ x) a) := by
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_induction _ (JInt j m) (fun x y hx hy => hx.add hj hy) (jInt_zero j m hj) fun b _ => ?_
  rw [← mul_assoc]
  simpa using (h a b).mul hj (hx b)

theorem good_comp {j : ℕ} (hj : j.Prime) {f : (D → ℚ) → 𝕜} {m₀ : ℕ} (hf : Good j f m₀) (B C : Matrix D D ℚ) (hCB : C * B = 1)
    {t : ℕ} (hB : HasIntegralScaledEntries j B t) (hC : HasIntegralScaledEntries j C t) : Good j (fun q => f (B *ᵥ q)) (m₀ + t) := by
  refine ⟨fun q hq a => ?_, fun m hm q q' hd => ?_⟩
  · have h1 := hf.1 _ hq
    have h2 := hC.mulVec hj (x := fun d => (j : ℚ) ^ m₀ * (B *ᵥ q) d) h1 a
    have e : (j : ℚ) ^ t * (C *ᵥ fun d => (j : ℚ) ^ m₀ * (B *ᵥ q) d) a = (j : ℚ) ^ (m₀ + t) * q a := by
      have : (fun d => (j : ℚ) ^ m₀ * (B *ᵥ q) d) = (j : ℚ) ^ m₀ • (B *ᵥ q) := rfl
      rw [this, mulVec_smul, mulVec_mulVec, hCB, one_mulVec, Pi.smul_apply, smul_eq_mul, pow_add]; ring
    rwa [e] at h2
  · apply hf.2 (m - t) (by omega)
    intro a
    have h1 := hB.mulVec hj (x := q - q') (fun d => hd d) a
    rw [mulVec_sub] at h1
    exact h1.of_pow_mul hj (by omega)

end ArtinAllFieldsProofs.AdelicMatrixGridSums
