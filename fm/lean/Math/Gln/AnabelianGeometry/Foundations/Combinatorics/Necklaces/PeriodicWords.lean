import Mathlib
noncomputable section
open Classical
namespace PadicSections.G.NecklaceSums
open Function
theorem orb {X A : Type} [AddCommGroup A] (W : AddSubgroup A) (f : X → X) (φ : X → A) (n : ℕ) (hn : 0 < n) (Y : Finset X) :
    (∀ x ∈ Y, f x ∈ Y ∧ φ (f x) = φ x ∧ φ x ∈ W ∧ minimalPeriod f x = n) → ∃ a ∈ W, ∑ x ∈ Y, φ x = n • a := by
  induction Y using Finset.strongInduction with
  | H Y ih =>
  intro hY
  rcases Y.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨0, zero_mem _, by simp⟩
  have h1 : ∀ i, f^[i] x ∈ Y ∧ φ (f^[i] x) = φ x := by
    intro i
    induction i with
    | zero => exact ⟨hx, rfl⟩
    | succ i h => rw [iterate_succ_apply']; exact ⟨(hY _ h.1).1, (hY _ h.1).2.1.trans h.2⟩
  let Z := (Finset.range n).image (f^[·] x)
  have hZ : Z ⊆ Y := fun y hy => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy; exact (h1 i).1
  have hm := (hY x hx).2.2.2
  have h2 : ∀ i, f^[i] x ∈ Z := fun i => Finset.mem_image.2 ⟨i % n, Finset.mem_range.2 (Nat.mod_lt _ hn), by
    rw [← hm]; exact iterate_mod_minimalPeriod_eq⟩
  obtain ⟨a, ha, e⟩ := ih (Y \ Z) (Finset.sdiff_ssubset hZ ⟨_, h2 0⟩) fun y hy => by
    obtain ⟨hy, hy'⟩ := Finset.mem_sdiff.1 hy
    refine ⟨Finset.mem_sdiff.2 ⟨(hY y hy).1, fun h => hy' ?_⟩, (hY y hy).2⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    have h3 : f^[n - 1 + 1] y = y := by
      rw [Nat.sub_add_cancel hn, ← (hY y hy).2.2.2]; exact iterate_minimalPeriod
    rw [iterate_succ_apply, ← hi, ← iterate_add_apply] at h3
    exact h3 ▸ h2 _
  refine ⟨a + φ x, add_mem ha (hY x hx).2.2.1, ?_⟩
  rw [← Finset.sum_sdiff hZ, e, Finset.sum_image (by rw [Finset.coe_range, ← hm]; exact iterate_injOn_Iio_minimalPeriod)]
  simp [h1]
variable {ι M : Type} [Fintype ι] [Monoid M]
variable (ι) in
def P (n : ℕ) [NeZero n] : Finset (ℕ → ι) := Finset.univ.image fun (v : Fin n → ι) k => v (Fin.ofNat n k)
theorem mem_P {n : ℕ} [NeZero n] {w : ℕ → ι} : w ∈ P ι n ↔ Periodic w n := by
  simp only [P, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, rfl⟩ k; exact congrArg v (by ext; simp)
  · intro h; exact ⟨fun i => w i, funext fun k => by simpa using h.map_mod_nat k⟩
def pr (x : ι → M) (n : ℕ) (w : ℕ → ι) : M := ((List.range n).map fun k => x (w k)).prod
theorem expand' {R : Type} [Semiring R] (y : ι → R) (n : ℕ) : (∑ i, y i) ^ n = ∑ v : Fin n → ι, (List.ofFn fun k => y (v k)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, Finset.sum_mul_sum, ← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
    simp [Fin.consEquiv]
theorem expand {R : Type} [Semiring R] (ψ : M →* R) (x : ι → M) (n : ℕ) [NeZero n] : (∑ i, ψ (x i)) ^ n = ∑ w ∈ P ι n, ψ (pr x n w) := by
  rw [expand', P, Finset.sum_image]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [pr, map_list_prod]; congr 1
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.length_ofFn] at h1
    simp [Fin.ofNat, Nat.mod_eq_of_lt h1]
  · intro v _ v' _ h; ext i; simpa using congrFun h i
omit [Fintype ι] in
theorem wordProd_mul_of_periodic (x : ι → M) {q : ℕ} {w : ℕ → ι} (h : Periodic w q) (p : ℕ) : pr x (q * p) w = pr x q w ^ p := by
  induction p with
  | zero => simp [pr]
  | succ p ih =>
    rw [pow_succ, ← ih, Nat.mul_succ]
    simp only [pr, List.range_add, List.map_append, List.prod_append, List.map_map]
    congr 3; ext k
    have := h.nat_mul p k
    simp only [comp, Nat.cast_id] at this ⊢
    rw [add_comm, mul_comm, this]
def sequenceShift (w : ℕ → ι) : ℕ → ι := fun k => w (k + 1)
omit [Fintype ι] in
theorem isPeriodicPt_shift_iff {w : ℕ → ι} {n : ℕ} : IsPeriodicPt sequenceShift n w ↔ Periodic w n := by
  have : ∀ w : ℕ → ι, sequenceShift^[n] w = fun k => w (k + n) := by
    induction n with
    | zero => intro w; rfl
    | succ n ih => intro w; rw [iterate_succ_apply, ih]; rfl
  rw [IsPeriodicPt, IsFixedPt, this, funext_iff]; rfl
variable {A : Type} [AddCommGroup A] (p : ℕ) [hp : Fact p.Prime]
theorem necklace_sum_congr_pow (W : AddSubgroup A) (x : ι → M) (h : M → A) (hc : ∀ a b, h (a * b) = h (b * a)) (hW : ∀ a, h a ∈ W) (j : ℕ) :
    ∃ a ∈ W, ∑ w ∈ P ι (p ^ (j + 1)), h (pr x (p ^ (j + 1)) w) = ∑ w ∈ P ι (p ^ j), h (pr x (p ^ j) w ^ p) + p ^ (j + 1) • a := by
  have hs : P ι (p ^ j) ⊆ P ι (p ^ (j + 1)) := fun w hw => by
    rw [mem_P] at *; simpa [pow_succ'] using hw.nat_mul p
  obtain ⟨a, ha, e⟩ := orb W sequenceShift (fun w => h (pr x (p ^ (j + 1)) w)) (p ^ (j + 1)) (NeZero.pos _) (P ι (p ^ (j + 1)) \ P ι (p ^ j)) fun w hw => by
    simp only [Finset.mem_sdiff, mem_P, ← isPeriodicPt_shift_iff] at hw ⊢
    refine ⟨⟨hw.1.apply_iterate 1, fun h => hw.2 ?_⟩, ?_, hW _, minimalPeriod_eq_prime_pow hw.2 hw.1⟩
    · have := h.apply_iterate (p ^ (j + 1) - 1)
      rwa [← iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel (NeZero.pos (p ^ (j + 1))), hw.1.eq] at this
    · have h1 := isPeriodicPt_shift_iff.1 hw.1 0
      obtain ⟨n, hn⟩ : ∃ n, p ^ (j + 1) = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne _)
      rw [hn] at h1 ⊢
      rw [pr, pr, List.prod_range_succ, List.prod_range_succ', hc]
      simp only [sequenceShift]; rw [← h1, zero_add]
  refine ⟨a, ha, ?_⟩
  rw [← Finset.sum_sdiff hs, e, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun w hw => by rw [pow_succ, wordProd_mul_of_periodic x (mem_P.1 hw)]
omit hp [AddCommGroup A] in
theorem tr_pow (h : M → A) (hc : ∀ a b, h (a * b) = h (b * a)) (a b : M) : h ((a * b) ^ p) = h ((b * a) ^ p) := by
  cases p with
  | zero => simp
  | succ n => rw [pow_succ, ← mul_assoc, hc, ← mul_assoc, ← mul_pow_mul, pow_succ, mul_assoc]
theorem necklace_sum_pow_smul (x : ι → M) (j : ℕ) : ∀ (h : M → A) (s : ℕ), (∀ a b, h (a * b) = h (b * a)) → (∀ i y, ∃ a, h (y ^ p ^ i) = p ^ (i + s) • a) →
    ∃ a, ∑ w ∈ P ι (p ^ j), h (pr x (p ^ j) w) = p ^ (j + s) • a := by
  induction j with
  | zero =>
    intro h s _ hd
    choose a ha using hd 0
    exact ⟨∑ w ∈ P ι (p ^ 0), a (pr x (p ^ 0) w), by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun w _ => by simpa using ha _⟩
  | succ j ih =>
    intro h s hc hd
    obtain ⟨_, ⟨a, rfl⟩, e⟩ := necklace_sum_congr_pow p (nsmulAddMonoidHom (p ^ s) : A →+ A).range x h hc (fun y => by
      obtain ⟨a, ha⟩ := hd 0 y; exact ⟨a, by simpa using ha.symm⟩) j
    obtain ⟨b, hb⟩ := ih (fun y => h (y ^ p)) (s + 1) (tr_pow p h hc) fun i y => by
      obtain ⟨a, ha⟩ := hd (i + 1) y
      exact ⟨a, by rw [← pow_mul, ← pow_succ, ha]; congr 2; ring⟩
    refine ⟨b + a, ?_⟩
    rw [e, hb, smul_add, nsmulAddMonoidHom_apply, smul_smul, ← pow_add]; congr 3; ring
end PadicSections.G.NecklaceSums
