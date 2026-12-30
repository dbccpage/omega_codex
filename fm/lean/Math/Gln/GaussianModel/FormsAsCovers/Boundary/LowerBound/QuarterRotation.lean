import Gln.GaussianModel.FormsAsCovers.Boundary.LowerBound.PrimeTwo

noncomputable section
namespace FormsAsCovers.Boundary.Lower
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks MeasureTheory Finset Filter Topology
open Tube (Stays duration)
open scoped Matrix
variable {n : ℕ} {c c' : Chain n} {s a ρ : ℝ} {x : Fin n → 𝔸} {i : Fin n}

theorem stab_total (e : c'.val = c.val) (h : IsBall c.fwd.1 a) (h' : ∀ s, IsBall c'.fwd.1 s) (s) : c.fwd.stab a ≤ c'.fwd.stab s ∨ c'.fwd.stab s ≤ c.fwd.stab a := by
  simp only [SetLike.le_def]
  by_contra! ⟨⟨u, mu, nu⟩, w, mw, nw⟩
  obtain ⟨b, lt, nu⟩ := not_forall₂.1 (mt c'.mem_stab_of_forall_gt nu)
  have mb := c'.stab_mono lt.le mw
  obtain ⟨β, H⟩ := Bars.exists_isPositiveDefiniteBump (U := {x | x + w ∉ c.fwd.stab a ∧ x + (w + u) ∉ c'.fwd.stab b}) <| IsOpen.mem_nhds
    (((c.isClosed_stab a).isOpen_compl.preimage (continuous_add_const _)).inter ((c'.isClosed_stab b).isOpen_compl.preimage (continuous_add_const _)))
    (by simp [nw, nu, add_mem_cancel_left mb])
  have one {x} (m : x ∈ c.fwd.stab a) : Test.translate w β x = 0 := by_contra fun z => (H.mem z).1 (by simpa)
  have two {x} (m : x ∈ c'.fwd.stab b) : Test.translate u (Test.translate w β) x = 0 := by_contra fun z => (H.mem z).2 (by simpa [← add_assoc])
  have zero := one (zero_mem _)
  let φ : Exponent n := ⟨Test.translate w β - Test.translate u (Test.translate w β), by rw [Test.sub_apply, zero, two (zero_mem _), sub_self], integral_sub_translate ..⟩
  refine lt_irrefl (0 : ℝ) ?_
  calc 0 ≤ c'.upto s (Test.translate w β) := c'.upto_of_zero zero s ▸ integral_nonneg fun _ => H.nonneg _
    _ < c'.upto b (Test.translate w β) := by
      rw [← sub_pos, c'.upto_sub lt.le, integral_translate_of_map (mw s b le_rfl)]; exact Bars.integral_green_pos c' lt H.nonneg (by simp [H.zero])
    _ = c'.upto b φ := upto_eq (h' b) fun x m => (sub_eq_self.2 (two m)).symm
    _ ≤ c'.val φ := upto_le_G φ.3 fun d => by
      rw [green_sub, integral_translate_of_map (mb b d le_rfl), ← green_sub]
      simpa [sub_sub] using translate_le (c := c') (a := b) (b := d) H.even H.definite (u + w)
    _ = c.upto a φ := e ▸ G_eq_upto (φ := φ.1) φ.3 fun d => by rw [green_sub, integral_translate_of_map (mu a d le_rfl), sub_self]
    _ ≤ c.upto a 0 := upto_le h φ.2 fun x m => sub_nonpos.2 ((one m).trans_le (H.nonneg _))
    _ = 0 := map_zero _

theorem turn_mem {J : GL (Fin n) 𝔸} (e : ∀ φ, c.val (J • φ) = c.val φ) (sq : J.1 * J.1 = -1) (h : ∀ s, IsBall c.fwd.1 s) (m : x ∈ c.fwd.stab s) : J.1 *ᵥ x ∈ c.fwd.stab s :=
  (stab_total (c' := J⁻¹ • c) (AddMonoidHom.ext fun φ => by rw [smul_val, inv_inv, e]) (h s) (fun s => isBall_smul (h s) _) s).elim (mem_stab_moved.1 <| · m)
    (· (mem_stab_moved.2 (by simpa [sq, Matrix.neg_mulVec])))

structure Mates (n : ℕ) where
  σ : Fin n → Fin n
  inv (i : Fin n) : σ (σ i) = i
  near (i : Fin n) : (σ i).1 ≤ i + 1
  kind : (∀ i, σ i = i) ∨ ∀ i, σ i ≠ i

namespace Mates
variable (M : Mates n) {g : GL (Fin n) ℝ}

theorem near' (i : Fin n) : i.1 ≤ M.σ i + 1 := by simpa only [M.inv] using M.near (M.σ i)

def turn : Matrix (Fin n) (Fin n) 𝔸 := .of fun j => Pi.single (M.σ j) (j - M.σ j : ℤ)

theorem turn_mulVec (x j) : (M.turn *ᵥ x) j = (j - M.σ j : ℤ) * x (M.σ j) := single_dotProduct ..

theorem mul_turn (A : Matrix (Fin n) (Fin n) 𝔸) (j i) : (A * M.turn) j i = (M.σ i - i : ℤ) * A j (M.σ i) := by
  simp [Matrix.mul_apply, turn, Pi.single_apply, eq_comm (a := i), Function.Involutive.eq_iff M.inv, M.inv, mul_comm]

theorem turn_sq (h : ∀ i, M.σ i ≠ i) : M.turn * M.turn = -1 := Matrix.mulVec_injective <| funext₂ fun x j => by
  have : (j - M.σ j : ℤ) * (M.σ j - j) = -1 := by
    obtain e | e : (j : ℤ) = M.σ j + 1 ∨ (j : ℤ) = M.σ j - 1 := by have := h j; have := M.near j; have := M.near' j; omega
    all_goals simp [e]
  rw [← Matrix.mulVec_mulVec, turn_mulVec, turn_mulVec, M.inv, ← mul_assoc, ← Int.cast_mul, this]; simp [Matrix.neg_mulVec]

def conj (g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) 𝔸 := (up g⁻¹).1 * M.turn * (up g).1

theorem conj_snd (x j) : ((M.conj g *ᵥ x) j).2 = (j - M.σ j : ℤ) * (x (M.σ j)).2 := by
  simp only [conj, ← Matrix.mulVec_mulVec, up_mulVec, turn_mulVec]; rfl

theorem conj_int (h : Integral x) : Integral (M.conj g *ᵥ x) := fun j => M.conj_snd x j ▸ mul_mem (intCast_mem ..) (h _)

def Near (g : GL (Fin n) ℝ) : Prop := ∀ x : Fin n → 𝔸, (∀ j, |(x j).1| ≤ 1) → ∀ j, |((M.conj g *ᵥ x) j).1 - (j - M.σ j : ℤ) * (x (M.σ j)).1| < 4⁻¹

theorem eventually_near : ∀ᶠ g in 𝓝 1, M.Near g := by
  have z : (0 : ℝ) < 8⁻¹ := by simp
  filter_upwards [eventually_moves z 1, eventually_inv (eventually_moves z 2)] with g p q x l j
  have e (j : Fin n) : |((j - M.σ j : ℤ) : ℝ)| ≤ 1 := by
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_le, abs_le]; have := M.near j; have := M.near' j; omega
  replace q := q (M.turn *ᵥ (up g).1 *ᵥ x)
  simp only [turn_mulVec, Prod.fst_mul, Prod.fst_intCast] at q
  simp only [conj, ← Matrix.mulVec_mulVec]
  refine (abs_sub_le ..).trans_lt ((add_lt_add_of_lt_of_le (q (fun j => ?_) j) (?_ : _ ≤ (8⁻¹ : ℝ))).trans_eq (by norm_num))
  · grw [abs_mul, e, one_mul]; have := p x l (M.σ j); have := l (M.σ j); grind only [abs_le, abs_lt]
  · grw [← mul_sub, abs_mul, e, one_mul, p x l]

def Stable (c : Chain n) : Prop := ∀ ⦃s x⦄, x ∈ c.fwd.stab s → M.turn *ᵥ x ∈ c.fwd.stab s

theorem up_conj : (up g).1 * M.conj g = M.turn * (up g).1 := by rw [conj, map_inv, mul_assoc, Units.mul_inv_cancel_left]

variable {M}

theorem Stable.mem (S : M.Stable c) (m : x ∈ ((up g)⁻¹ • c).fwd.stab s) : M.conj g *ᵥ x ∈ ((up g)⁻¹ • c).fwd.stab s := by
  rw [mem_stab_moved, Matrix.mulVec_mulVec, up_conj, ← Matrix.mulVec_mulVec]; exact S (mem_stab_moved.1 m)

variable (S : M.Stable c) (N : M.Near g) (T : Tri c g)
include S N T

theorem Stable.born (B : Born ((up g)⁻¹ • c) (i + 1) s) : ∃ t ∈ ((up g)⁻¹ • c).fwd.stab s, IsVec i t ∧ (i < M.σ i → IsVec (M.σ i) (M.conj g *ᵥ t)) := by
  wlog A : HasIntegerLeadingCoords ((up g)⁻¹ • c) i s generalizing s
  · obtain ⟨r, a, b⟩ := T.bar i
    exact (this a b).imp fun _ => .imp_left (stab_mono _ (le_of_not_ge fun l => A (b.mono l)) ·)
  obtain ⟨t, m, v, lo⟩ := B.reduced
  refine ⟨t, m, v, fun l => (A.mono (l := M.σ i) le_rfl).isVec (S.mem m) (M.conj_int v.int) fun j a => lt_trans ?_ (by norm_num : (4⁻¹ : ℝ) < 1)⟩
  have := N t (fun j => (lt_or_ge j i).elim (by linarith [lo j ·]) fun l => by rw [v.real l]; split_ifs <;> simp) j
  obtain rfl | a := a.eq_or_lt
  · rw [M.inv, show (M.σ i - i : ℤ) = 1 by have := M.near i; omega, v.real le_rfl] at this; simpa
  · simpa [a.ne', (mem_null.1 (v.zero (M.σ j) (by have := M.near' j; omega))).1] using this

theorem Stable.paired {I J : Set (Fin n)} (hI : ∀ i, i ≤ M.σ i → i ∈ I) (hJ : ∀ j, M.σ j ≤ j → j ∈ J) : Paired ((up g)⁻¹ • c) I J where
  born {i s} no B := by
    have l := not_le.1 (mt (hI i) no)
    obtain ⟨t, m, -, v⟩ := S.born N T (i := M.σ i) (B.mono le_rfl)
    rw [M.inv] at v
    exact fun j a => (Nat.lt_succ_iff_lt_or_eq.1 a).elim (B j) (Fin.ext · ▸ ⟨_, S.mem m, v l⟩)
  alive {j s} no A := by
    have l := not_le.1 (mt (hJ j) no)
    have one : (M.σ j - j : ℤ) = 1 := by have := M.near j; omega
    obtain ⟨r, B, b⟩ := T.bar j
    obtain le | le := le_total s r
    · exact b.mono le
    have key {x} (m : x ∈ ((up g)⁻¹ • c).fwd.stab s) (int : Integral x) (hi : ∀ l > j, x l ∈ null) (half : |(x j).1| ≤ 2⁻¹) : |(x j).1| < 4⁻¹ ∧ (x j).2 ∈ multiples 2 := by
      obtain ⟨y, m, int, lo, same⟩ := (B.mono (l := j) le).reduce m int
      have e {i} (l : j ≤ i) : (y i).1 = (x i).1 := sub_eq_zero.1 (same i l).1
      have z {i} (l : j < i) : (y i).1 = 0 := (e l.le).trans (hi i l).1
      have near := N y fun i => (lt_trichotomy i j).elim3 (by linarith [lo i ·]) (by rintro rfl; rw [e le_rfl]; linarith) (by simp [z ·])
      have top := near (M.σ j)
      rw [M.inv, one, Int.cast_one, one_mul, e le_rfl] at top
      have := mem_null.1 (A.small (S.mem m) (M.conj_int int) (fun i a => by
        obtain rfl | ne := eq_or_ne i (M.σ j)
        · linarith [abs_sub_abs_le_abs_sub ((M.conj g *ᵥ y) (M.σ j)).1 (x j).1]
        have := near i
        rw [z (by have := M.near' i; omega), mul_zero, sub_zero] at this; linarith) (M.σ j) l)
      rw [conj_snd, M.inv, one] at this
      exact ⟨by simpa [this.1] using top, by simpa using sub_mem this.2 (mem_null.1 (same j le_rfl)).2⟩
    intro i ij x m int hi
    obtain e | ij := ij.eq_or_lt.symm
    · exact A i e x m int hi
    obtain rfl := Fin.ext ij
    obtain ⟨t, mt, v⟩ := B j (by simp)
    obtain ⟨k, half⟩ : ∃ k : ℤ, |((x - k • t) j).1| ≤ 2⁻¹ := ⟨round (x j).1, by simpa [v.real le_rfl] using abs_sub_round (x j).1⟩
    suffices (x - k • t) j ∈ null from ⟨k, by simpa [mul_sub] using add_mem this (zsmul_mem v.one k)⟩
    replace m := sub_mem m (zsmul_mem (stab_mono _ le mt) k)
    replace int := int.sub_zsmul v.int k
    replace hi (l) (a : l > j) : (x - k • t) l ∈ null := sub_mem (hi l a) (zsmul_mem (v.zero l a) k)
    generalize x - k • t = x at m int hi half
    obtain ⟨lt, even⟩ := key m int hi half
    refine mem_null.2 ⟨by_contra fun z => ?_, even⟩
    have p := abs_pos.2 z
    obtain ⟨k, a, b⟩ : ∃ k : ℕ, 4⁻¹ ≤ k * |(x j).1| ∧ (k - 1) * |(x j).1| < 4⁻¹ :=
      ⟨_, (div_le_iff₀ p).1 (Nat.le_ceil _), (lt_div_iff₀ p).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (by positivity)))⟩
    exact (key (nsmul_mem m k) (fun i => nsmul_mem (int i) k) (fun l a => nsmul_mem (hi l a) k) (by simp; linarith)).1.not_ge (by simpa)

theorem Stable.exists_tube (z : 0 < c.anomaly 2) (bar : Bar ((up g)⁻¹ • c) ρ) (big : 3 * c.anomaly 2 < ρ) :
    ∃ h : GL (Fin n) 𝔸, Commute h.1 M.turn ∧ absDet h = absDet (up g) ∧ Stays (h⁻¹ • c) ∧ ρ - 3 * c.anomaly 2 ≤ duration (h⁻¹ • c) := by
  choose y d _ B A le using bar
  let a (k) := (Ici (min k (M.σ k))).inf' nonempty_Ici y
  have same (k) : a (M.σ k) = a k := by simp only [a, M.inv, min_comm]
  have this (k) : ∃ t, k ≤ M.σ k → t ∈ ((up g)⁻¹ • c).fwd.stab (a k) ∧ IsVec k t ∧ (k < M.σ k → IsVec (M.σ k) (M.conj g *ᵥ t)) := by
    obtain ⟨l, m, e⟩ := exists_mem_eq_inf' (nonempty_Ici (a := min k (M.σ k))) y
    by_cases h : k ≤ M.σ k
    · exact (S.born N T ((B l).mono e.ge (by rw [mem_Ici, min_eq_left h] at m; omega))).imp fun _ a _ => a
    · exact ⟨0, (h · |>.elim)⟩
  choose u hu using this
  let t (i) := if i ≤ M.σ i then u i else M.conj g *ᵥ u (M.σ i)
  have ht (i) : IsVec i (t i) ∧ t i ∈ ((up g)⁻¹ • c).fwd.stab (a i) := by
    have := hu (M.σ i)
    simp only [t, M.inv, same] at this ⊢
    split_ifs with l
    exacts [⟨(hu i l).2.1, (hu i l).1⟩, ⟨(this (by omega)).2.2 (by omega), S.mem (this (by omega)).1⟩]
  obtain ⟨m, h, e, det, tube⟩ := T.exists_tube (a := a) (ρ := ρ) (by simpa) (fun i j l => inf'_mono _ (Ici_subset_Ici.2 (l.eq_or_lt.elim (· ▸ le_rfl) fun a =>
      (min_le_left ..).trans (le_min l (by have := M.near' j; omega)))) _) (ht · |>.1) (ht · |>.2)
    (fun k s l => (A k).mono (strictMono_cubeUpto.le_iff_le.1 (l.trans (by
      linarith [le k, (strictMono_cubeUpto (c := (up g)⁻¹ • c)).monotone (inf'_le y (by simp) : a k ≤ y k)])))) (by simpa)
  refine ⟨up g * h, ?_, by simp [det], by simpa only [mul_inv_rev, mul_smul, smul_anomaly] using tube⟩
  obtain k | k := M.kind
  · convert Commute.zero_right _ using 1; ext1; simp [turn, k]
  have one : SemiconjBy (Matrix.of t)ᵀ M.turn (M.conj g) := Matrix.ext fun j i => by
    have := M.near i; have := M.near' i
    rw [mul_turn]; change _ * t _ j = (M.conj g *ᵥ t i) j
    obtain l | l := (k i).lt_or_gt
    · have sq : M.conj g * M.conj g = -1 := (up g).mul_right_inj.1 (by rw [← mul_assoc, up_conj, mul_assoc, up_conj, ← mul_assoc, M.turn_sq k]; simp)
      rw [show (M.σ i - i : ℤ) = -1 by omega]; simp [t, M.inv, l.le, l.not_ge, sq, Matrix.neg_mulVec]
    · rw [show (M.σ i - i : ℤ) = 1 by omega]; simp [t, M.inv, l.le, l.not_ge]
  have two : (1 - idem) • M.turn = (1 - idem) • M.conj g := Matrix.mulVec_injective <| funext₂ fun x j => by
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    exact Prod.ext (by simp [idem]) (by simp [conj_snd, turn_mulVec])
  rw [Units.val_mul, e]
  refine SemiconjBy.mul_left M.up_conj (.mul_left (y := M.turn) ?_ (Matrix.mulVec_injective (funext₂ fun x j => ?_)))
  · simp only [SemiconjBy, frame, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one.eq, one_mul, mul_one, two]
  · simp only [← Matrix.mulVec_mulVec, diagonal_two_zpow_mulVec, turn_mulVec, Function.comp, same, mul_smul_comm]

end Mates
end FormsAsCovers.Boundary.Lower
