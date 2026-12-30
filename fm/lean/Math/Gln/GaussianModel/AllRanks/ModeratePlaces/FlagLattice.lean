import Gln.GaussianModel.QuaternionForms.ValuedField.Main

noncomputable section

namespace Grand.Place

open GaussianFoundations.Laurent QuaternionForms Finset
open scoped ENNReal

variable {K E : Type} [OpField K] [VField E] {e : ℕ → K} {t : ℕ}

theorem exists_sum_image {e : K} (i : e * e = e) (b : K) : ∃ p, p ∣ e ∧ p ∣ b ∧ (∃ x y, p = e * x + b * y) ∧ ‖p‖ = ‖e‖ + ‖(1 - e) * b‖ := by
  obtain ⟨y, h⟩ := OpField.regular ((1 - e) * b)
  have j : (1 - e) * e = 0 := by simp [sub_mul, i]
  have j' : e * (1 - e) = 0 := by simp [mul_sub, i]
  refine ⟨e + (1 - e) * b * y * (1 - e), ⟨e, by simp [add_mul, mul_assoc, i, j]⟩, ⟨b, ?_⟩, ⟨1 - b * y * (1 - e), y * (1 - e), by noncomm_ring⟩, ?_⟩
  · linear_combination (norm := noncomm_ring) -h
  rw [rank_add_of_blocks i (by simp [← mul_assoc, j']) i (by simp [mul_assoc, j])]
  refine congrArg _ (le_antisymm ((rank_mul_le_left ..).trans (rank_mul_le_left ..)) ?_)
  nth_rw 1 [← h, ← mul_assoc]
  exact rank_mul_le_left ..

structure IsChain (t : ℕ) (e : ℕ → K) : Prop where
  step (s) : e (s + 1) ∣ e s
  top : IsUnit (e t)

theorem IsChain.dvd (h : IsChain t e) {r s} (l : r ≤ s) : e s ∣ e r := by
  induction l with
  | refl => exact dvd_rfl
  | step _ k => exact (h.step _).trans k

theorem IsChain.dvd_all (h : IsChain t e) {s} (l : t ≤ s) (x : K) : e s ∣ x := (h.dvd l).trans h.top.dvd

variable (K E) in
structure Series where
  const : K →ᵣ E
  int (a) : 0 ≤ v (const a)
  var : E
  central (a) : Commute var a
  within : Within 1 1 var

namespace Series

variable (P : Series K E)

structure IsBasis (t : ℕ) (e : ℕ → K) (w : E) : Prop where
  int : 0 ≤ v w
  len : len w = .ofReal (∑ s ∈ range t, (1 - ‖e s‖))
  divides (s) : w ∣ᵥ P.var ^ s * P.const (e s)
  least {d m : E} : (∀ s, d ∣ᵥ m * (P.var ^ s * P.const (e s))) → d ∣ᵥ m * w

theorem var_int (s : ℕ) : 0 ≤ v (P.var ^ s) := le_v_of_le (P.within.pow s).le (by simp)

theorem exists_basis (h : IsChain t e) : ∃ w, P.IsBasis t e w ∧ ∀ x, e 0 ∣ x → w * P.const x = P.const x := by
  induction t generalizing e with
  | zero =>
    refine ⟨1, ⟨by simp, by simp, fun s => ⟨_, v_mul_nonneg (P.var_int s) (P.int _), (one_mul _).symm⟩, fun k => ?_⟩, by simp⟩
    obtain ⟨y, i⟩ := h.top.exists_right_inv
    simpa [mul_assoc, ← map_mul, i] using (k 0).mul_right (P.int y)
  | succ t ih =>
    obtain ⟨w, b, f⟩ := ih (e := fun s => e (s + 1)) ⟨fun _ => h.step _, h.top⟩
    obtain ⟨y, q⟩ := OpField.regular (e 0)
    obtain ⟨p, hp⟩ : ∃ p, p = P.const (e 0 * y) := ⟨_, rfl⟩
    have px {x} (d : e 0 ∣ x) : p * P.const x = P.const x := by obtain ⟨x, rfl⟩ := d; rw [hp, ← map_mul, ← mul_assoc, q]
    have i : p * p = p := by simpa only [← hp] using px (dvd_mul_right _ y)
    have wp : w * p = p := hp ▸ f _ ((h.step 0).mul_right y)
    have vp : 0 ≤ v p := hp ▸ P.int _
    have vq : 0 ≤ v (1 - p) := le_v_sub (by simp) vp
    have vv : 0 ≤ v P.var := by simpa using P.var_int 1
    have vu : 0 ≤ v (p + P.var * (1 - p)) := le_v_add vp (v_mul_nonneg vv vq)
    have fix (x) (d : e 0 ∣ x) : w * (p + P.var * (1 - p)) * P.const x = P.const x := by
      simp [mul_assoc, add_mul, sub_mul, px d, f x ((h.step 0).trans d)]
    refine ⟨_, ⟨v_mul_nonneg b.int vu, ?_, ?_, fun {d m} k => ?_⟩, fix⟩
    · have a : p ⫫ P.var := .symm (.of_fixed fun g => by
        obtain ⟨θ, u, -, k⟩ := OpField.swaps g ∅ (fun _ => P.var) Set.countable_empty (by simp)
        exact u.mul_right_cancel ((k 0).symm.trans (P.central θ).symm))
      have l := len_mix i vp (one_apart (A := E)).symm a
      have r : ‖p‖ = ‖e 0‖ := by rw [hp, NHom.rank_map, rank_mul_quasi q]
      rw [mul_one, ← (P.central _).eq, P.within.len_le.antisymm (le_len P.within.le), r] at l
      rw [len_mul b.int vu, b.len, l, sum_range_succ', ENNReal.ofReal_add (sum_nonneg (by simp [GaussianFoundations.Laurent.rank_le_one])) (by simp [GaussianFoundations.Laurent.rank_le_one])]
      simp
    · rintro (_ | s)
      · exact ⟨_, P.int (e 0), by simp [fix]⟩
      refine .trans ?_ (pow_succ' P.var s ▸ mul_assoc P.var .. ▸ (b.divides s).mul_left P.var)
      refine ⟨p * P.var + (1 - p), le_v_add (v_mul_nonneg vp vv) vq, ?_⟩
      rw [(P.central w).eq, mul_assoc]
      congr 1
      linear_combination (norm := noncomm_ring) (P.central p).eq - (1 - P.var) * i * (P.var - 1)
    · have k₀ := (k 0).mul_right (P.int y)
      have k₁ := (b.least (d := d) (m := m * P.var) fun s => by simpa [pow_succ', mul_assoc] using k (s + 1)).mul_right vq
      convert k₀.add k₁ using 1
      rw [mul_add, wp, ← mul_assoc w, ← (P.central w).eq]
      simp [hp, mul_add, mul_assoc]

namespace IsBasis

variable {P} {w : E} (b : P.IsBasis t e w) {m : K}
include b

theorem isUnit : IsUnit w := isUnit_of_len (by simp [b.len])

theorem le_v {a : ℕ} (k : ∀ s, e (s + a) ∣ m * e s) : (-a : ℝ) ≤ v (Ring.inverse w * P.const m * w) := by
  have d : w ∣ᵥ P.var ^ a * P.const m * w := b.least fun s => by
    obtain ⟨y, q⟩ := k s
    convert (b.divides (s + a)).mul_right (P.int y) using 1
    rw [mul_assoc _ _ (P.const y), ← map_mul, ← q, map_mul, add_comm, pow_add, ((P.central _).pow_left s).symm.mul_mul_mul_comm]
  rw [divides_iff_inverse b.isUnit, mul_assoc, ← ((P.central _).pow_left a).left_comm] at d
  have u := P.within.pow a
  simpa [← mul_assoc, Ring.inverse_mul_cancel _ u.unit] using u.inv.trans (v_le_mul_right d _)

theorem len_eq (u : IsUnit m) : QuaternionForms.len (Ring.inverse w * P.const m * w) = pole (Ring.inverse w * P.const m * w) := by
  obtain ⟨y, i⟩ := u.exists_right_inv
  have c : Within 0 0 (P.const m) := within_of_mul_eq_one (map_mul_eq_one P.const i) (P.int _) (by simpa using P.int y)
  have k : HasMean w := ⟨by simp [b.len], by simp [pole_eq_zero.2 b.int]⟩
  have l := (k.inverse.mul c.hasMean).mul k
  rw [← ENNReal.toReal_eq_toReal_iff' l.len l.pole, ← sub_eq_zero, ← mean, mean_mul (k.inverse.mul c.hasMean) k, mean_mul k.inverse c.hasMean,
    mean_inverse b.isUnit]
  linarith [c.mean_mem.1, c.mean_mem.2]

theorem pole_eq (h : IsChain t e) (i : ∀ s, e s * e s = e s) (m : K) :
    pole (Ring.inverse w * P.const m * w) = .ofReal (∑ s ∈ range t, ‖(1 - e s) * (m * e s)‖) := by
  choose p pe pm span r using fun s => exists_sum_image (i s) (m * e s)
  have c : IsChain t p := ⟨fun s => by
    obtain ⟨x, y, q⟩ := span s
    exact q ▸ dvd_add (((pe _).trans (h.step s)).mul_right x) (((pm _).trans (mul_dvd_mul_left m (h.step s))).mul_right y),
    let ⟨y, q⟩ := pe t; isUnit_of_mul_isUnit_left (q ▸ h.top)⟩
  obtain ⟨w', b', -⟩ := P.exists_basis c
  have d {s x} (k : p s ∣ x) : w' ∣ᵥ P.var ^ s * P.const x := by
    obtain ⟨y, rfl⟩ := k; simpa [mul_assoc] using (b'.divides s).mul_right (P.int y)
  have comm (s) : P.const m * (P.var ^ s * P.const (e s)) = P.var ^ s * P.const (m * e s) := by
    rw [map_mul, ((P.central _).pow_left s).left_comm]
  obtain ⟨u, row⟩ := exists_isRow w (P.const m * w)
  have d₁ : w' ∣ᵥ u := row.divides (by simpa using b.least (m := 1) fun s => by simpa using d (pe s)) (b.least fun s => comm s ▸ d (pm s))
  have d₂ : u ∣ᵥ w' := one_mul w' ▸ b'.least fun s => by
    obtain ⟨x, y, q⟩ := span s
    convert ((row.left.trans (b.divides s)).mul_right (P.int x)).add ((row.right.trans ((b.divides s).mul_left _)).mul_right (P.int y)) using 1
    rw [comm, q]; simp [mul_add, mul_assoc]
  have vu := b'.int.trans d₁.v_le
  have lu := (d₂.len_le.antisymm d₁.len_le).trans b'.len
  have row' := row.mul_left (Ring.inverse w)
  rw [Ring.inverse_mul_cancel _ b.isUnit, ← mul_assoc] at row'
  obtain ⟨un, int, -, l⟩ := row'.of_one
  have q : u * Ring.inverse (Ring.inverse w * u) = w :=
    (isUnit_ringInverse.2 b.isUnit).mul_left_cancel (by rw [← mul_assoc, Ring.mul_inverse_cancel _ un, Ring.inverse_mul_cancel _ b.isUnit])
  have k := len_mul vu int
  rw [q, l, lu, b.len, add_comm] at k
  rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top k.symm, ← ENNReal.ofReal_sub _ (sum_nonneg (by simp [GaussianFoundations.Laurent.rank_le_one])), ← sum_sub_distrib]
  simp [r]

end IsBasis

end Series

end Grand.Place
