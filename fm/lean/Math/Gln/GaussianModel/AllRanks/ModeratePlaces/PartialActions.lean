import Gln.GaussianModel.AllRanks.ModeratePlaces.FlagLattice
import Gln.GaussianModel.QuaternionForms.Specialisation.Place.Basis

noncomputable section

namespace Grand.Place

open GaussianFoundations.Laurent QuaternionForms

variable {L : Type} [CField L] {b b' : L} {g : 𝔖} {a a' t : ℕ}

variable (L) in
structure Stage where
  K : Type
  [field : OpField K]
  frame : Frame
  Rel : L → K → K → Prop
  one : Rel 1 1 1
  zero {b : L} : b ⫫ frame → Rel b 0 0
  sub {b b' : L} {x y y' : K} : Rel b x y → Rel b' x y' → Rel (b - b') x (y - y')
  mul {b b' : L} {x y z : K} : Rel b y z → Rel b' x y → Rel (b * b') x z
  right {b : L} {x y : K} : Rel b x y → ∀ c, Rel b (x * c) (y * c)
  unique {x y : K} : Rel 0 x y → y = 0
  const {c : L} : c ∈ consts L → c ⫫ frame → ∃ m, m ⫫ frame ∧ ‖m‖ ≤ ‖c‖ ∧ Rel c 1 m
  smul {g : 𝔖} {b : L} {x y : K} : g • frame = frame → Rel b x y → Rel (g • b) (g • x) (g • y)

attribute [instance] Stage.field

namespace Stage

variable (S : Stage L) {x y y' : S.K}

theorem eq (h : S.Rel b x y) (k : S.Rel b x y') : y = y' := sub_eq_zero.1 (S.unique (sub_self b ▸ S.sub h k))

theorem rank_le (p : b ⫫ S.frame) (h : S.Rel b x y) : ‖y‖ ≤ ‖b‖ := by
  obtain ⟨⟨e, q⟩, ⟨r, k⟩, o⟩ := p.exists_fresh (P := fun z : Const L × L => ‖z.1‖ = ‖b‖ ∧ z.2 * (z.1 * b) = b) (by
    obtain ⟨e, q, -, r, ⟨c, rfl⟩, i, j⟩ := Special.Place.exists_complement b
    obtain ⟨d, k⟩ := mul_dvd_of_rank (a := b) (b := c) (by rw [← r, ← Const.rank_coe, ← i]; exact rank_mul_le_right ..)
    exact ⟨(e, b * c), r, by dsimp only; nth_rw 2 [k]; rw [← mul_assoc (e : L), i, ← mul_assoc, j, ← k]⟩)
    fun g f z ⟨r, k⟩ => ⟨by simpa, by simpa [f] using congrArg (g • ·) k⟩
  obtain ⟨m, -, l, w⟩ := S.const e.mem (by apart!)
  obtain ⟨z, i⟩ := OpField.regular (m * y)
  have n := S.right (S.mul (one_mul y ▸ S.right w y) h) (1 - z * (m * y))
  rw [mul_sub (m * y), mul_one, ← mul_assoc (m * y), i, sub_self] at n
  have := S.eq (S.right h _) (k ▸ S.mul (S.zero (prod_apart.1 o).2) n)
  rw [mul_sub, mul_one, sub_eq_zero] at this
  rw [this, ← r]
  exact (rank_mul_le_right ..).trans ((rank_mul_le_right ..).trans ((rank_mul_le_left ..).trans l))

theorem eq_zero (p : b ⫫ S.frame) (u : IsUnit b) (h : S.Rel b x 0) : x = 0 :=
  S.eq (by simpa using S.right S.one x) (Ring.inverse_mul_cancel b u ▸ S.mul (S.zero (inverse_apart p)) h)

theorem exists_left (p : b ⫫ S.frame) (u : IsUnit b) (h : S.Rel b x y) : ∃ z, z * y = x := by
  obtain ⟨z, i⟩ := OpField.regular y
  have n := S.right h (1 - z * y)
  rw [mul_sub y, mul_one, ← mul_assoc, i, sub_self] at n
  exact ⟨x * z, by linear_combination (norm := noncomm_ring) -S.eq_zero p u n⟩

end Stage

variable (L) in
structure Level (t : ℕ) extends Stage L where
  e : ℕ → K
  idem (s) : e s * e s = e s
  chain : IsChain t e
  stable {g : 𝔖} : g • frame = frame → ∀ s, e s ∣ g • e s

namespace Level

variable (S : Level L t)

structure Rep (a : ℕ) (b : L) (m : S.K) : Prop where
  shift (s) : S.e (s + a) ∣ m * S.e s
  rel {s} : s + a ≤ t → S.Rel b (S.e s) (m * S.e s)

theorem exists_const {c : L} (h : c ∈ consts L) (p : c ⫫ S.frame) : ∃ m, S.Rep 0 c m := by
  obtain ⟨m, q, -, r⟩ := S.const h p
  refine ⟨m, fun s => ?_, fun _ => by simpa using S.right r _⟩
  obtain ⟨g, f, o⟩ := q.symm.exists_copy (S.e s)
  obtain ⟨y, k⟩ := S.stable (inv_smul_eq_iff.2 f.symm) s
  rw [inv_smul_eq_iff, smul_mul'] at k
  conv_rhs => rw [k, ← o.commute.left_comm]
  exact (S.stable f s).mul_right _

theorem exists_rep (h : ∀ s, s + a ≤ t → ∃ y, S.Rel b (S.e s) (S.e (s + a) * y)) : ∃ m, S.Rep a b m := by
  by_cases l : a ≤ t
  swap; · exact ⟨0, by simp, fun _ => by omega⟩
  obtain ⟨y, r⟩ := h (t - a) (by omega)
  generalize S.e (t - a + a) * y = m at r
  have k {s} (l : s + a ≤ t) : S.Rel b (S.e s) (m * S.e s) := by
    obtain ⟨x, e⟩ := S.chain.dvd (r := s) (s := t - a) (by omega)
    have := S.right r (S.e s)
    rwa [show S.e (t - a) * S.e s = S.e s by rw [e, ← mul_assoc, S.idem]] at this
  exact ⟨m, fun s => (le_total (s + a) t).elim (fun l => (h s l).imp fun _ => S.eq (k l)) (S.chain.dvd_all · _), k⟩

open Finset in
theorem sum_excess_le (m : S.K) (a : ℕ) :
    ∑ s ∈ range t, ‖(1 - S.e s) * (m * S.e s)‖ ≤ ∑ s ∈ Ico 0 (t - a), ‖(1 - S.e s) * (m * S.e s)‖ + a * (1 - ‖S.e (t - a)‖) := by
  rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le _) (t.sub_le a), add_le_add_iff_left]
  refine (sum_le_card_nsmul _ _ (1 - ‖S.e (t - a)‖) fun s l => ?_).trans ?_
  · grw [rank_mul_le_left, rank_one_sub (S.idem s), Special.Place.rank_le_of_dvd (S.chain.dvd (mem_Ico.1 l).1)]
  · rw [nsmul_eq_mul, Nat.card_Ico]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (sub_nonneg.2 (GaussianFoundations.Laurent.rank_le_one _))

namespace Rep

variable {S} {m m' x : S.K} {s : ℕ}

theorem shift' (h : S.Rep a b m) (d : S.e s ∣ x) : S.e (s + a) ∣ m * x := (h.shift s).trans (mul_dvd_mul_left m d)

theorem rel' (h : S.Rep a b m) (l : s + a ≤ t) : S.e s ∣ x → S.Rel b x (m * x) := fun ⟨y, e⟩ => e ▸ mul_assoc m _ y ▸ S.right (h.rel l) y

theorem mono (h : S.Rep a b m) (l : a ≤ a') : S.Rep a' b m := ⟨fun s => (S.chain.dvd (by omega)).trans (h.shift s), fun _ => h.rel (by omega)⟩

protected theorem one : S.Rep 0 1 1 := ⟨by simp, fun _ => by simpa using S.right S.one _⟩

protected theorem sub (h : S.Rep a b m) (k : S.Rep a' b' m') : S.Rep (a + a') (b - b') (m - m') :=
  have h := h.mono (a.le_add_right a'); have k := k.mono (a'.le_add_left a)
  ⟨fun s => sub_mul m m' _ ▸ dvd_sub (h.shift s) (k.shift s), fun l => sub_mul m m' _ ▸ S.sub (h.rel l) (k.rel l)⟩

protected theorem add (h : S.Rep a b m) (k : S.Rep a' b' m') : S.Rep (a + a') (b + b') (m + m') := by
  simpa using h.sub ((Rep.one.sub .one).sub k)

protected theorem mul (h : S.Rep a b m) (k : S.Rep a' b' m') : S.Rep (a' + a) (b * b') (m * m') :=
  ⟨fun s => by simpa only [add_assoc, mul_assoc] using h.shift' (k.shift s),
    fun {s} l => mul_assoc m m' _ ▸ S.mul (h.rel' (by omega) (k.shift s)) (k.rel (by omega))⟩

protected theorem smul (h : S.Rep a b m) (f : g • S.frame = S.frame) : S.Rep a (g • b) (g • m) := by
  have d := S.stable (inv_smul_eq_iff.2 f.symm)
  refine ⟨fun s => (S.stable f _).trans ?_, fun l => by simpa using S.smul f (h.rel' l (d _))⟩
  simpa using map_dvd (MulSemiringAction.toRingHom 𝔖 S.K g) (h.shift' (d s))

theorem rank_le (h : S.Rep a b m) (p : b ⫫ S.frame) (l : a ≤ t) : ‖m‖ ≤ ‖b‖ + (1 - ‖S.e (t - a)‖) := calc
  _ = ‖m * S.e (t - a) + m * (1 - S.e (t - a))‖ := by simp [mul_sub]
  _ ≤ _ := norm_add_le_of_le (S.rank_le p (h.rel (by omega))) ((rank_mul_le_right ..).trans (rank_one_sub (S.idem _)).le)

theorem congr (h : S.Rep a b m) (e : a ≤ t → m' * S.e (t - a) = m * S.e (t - a)) : S.Rep a b m' := by
  have k {s} (l : s + a ≤ t) : m' * S.e s = m * S.e s := by
    obtain ⟨y, q⟩ := S.chain.dvd (r := s) (s := t - a) (by omega)
    rw [q, ← mul_assoc, e (by omega), mul_assoc]
  exact ⟨fun s => (le_total (s + a) t).elim (fun l => k l ▸ h.shift s) (S.chain.dvd_all · _), fun l => k l ▸ h.rel l⟩

theorem exists_unit (h : S.Rep a b m) (p : b ⫫ S.frame) (u : IsUnit b) : ∃ m', IsUnit m' ∧ S.Rep a b m' := by
  by_cases l : a ≤ t
  swap; · exact ⟨1, isUnit_one, h.congr (absurd · l)⟩
  obtain ⟨y, k⟩ := S.exists_left p u (h.rel (s := t - a) (by omega))
  suffices ∃ m', IsUnit m' ∧ m' * S.e (t - a) = m * S.e (t - a) from this.imp fun _ k => ⟨k.1, h.congr fun _ => k.2⟩
  have i := S.idem (t - a)
  generalize S.e (t - a) = e at *
  have q : m * e * y * (m * e) = m * e := by rw [mul_assoc, k, mul_assoc, i]
  have j : m * e * y * (m * e * y) = m * e * y := by rw [← mul_assoc, q]
  obtain ⟨c, d, cd, -, -, ce, ed, -⟩ := exists_equivalent (IsIdempotentElem.one_sub j) (IsIdempotentElem.one_sub i)
    (by rw [rank_one_sub i, rank_one_sub j, rank_mul_quasi q, ← rank_quasi_mul q, k])
  simp only [mul_sub, sub_mul, mul_one, one_mul, sub_eq_self] at ce ed
  exact ⟨m * e + c, .of_mul_eq_one (e * y + d) (by linear_combination (norm := noncomm_ring) m * i * y + m * ed + ce * y + cd),
    by simp [add_mul, mul_assoc, i, ce]⟩

theorem excess_le {p y : S.K} (h : S.Rep a b m) (l : s + a ≤ t) (r : S.Rel b (S.e s) (p * y)) (d : p ∣ S.e s) :
    ‖(1 - S.e s) * (m * S.e s)‖ ≤ ‖p‖ - ‖S.e s‖ := by
  obtain ⟨-, -, -, ⟨x, z, rfl⟩, e⟩ := exists_sum_image (S.idem s) (p * y)
  rw [S.eq (h.rel l) r]
  linarith [Special.Place.rank_le_of_dvd (dvd_add (d.mul_right x) ((dvd_mul_right p y).mul_right z))]

theorem le_excess {p z : S.K} (h : S.Rep a b m) (l : s + a ≤ t) (o : b ⫫ S.frame) (u : IsUnit b) (r : S.Rel b (S.e s) (p * z)) (n : ‖p‖ ≤ ‖S.e s‖) (x y) :
    ‖S.e s * x + p * y‖ - ‖S.e s‖ ≤ ‖(1 - S.e s) * (m * S.e s)‖ := by
  obtain ⟨q, d, d', -, e⟩ := exists_sum_image (S.idem s) (p * z)
  obtain ⟨w, i⟩ := S.exists_left o u r
  have k : p * z ∣ p := mul_dvd_of_rank (n.trans (i ▸ rank_mul_le_right ..))
  rw [S.eq (h.rel l) r]
  linarith [Special.Place.rank_le_of_dvd (dvd_add (d.mul_right x) ((d'.trans k).mul_right y))]

end Rep

end Level

end Grand.Place
