import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.PackingTheorem.DepthIndependence

noncomputable section
namespace FiniteCoverTheory.Pack
open GaussianFoundations GaussianFoundations.Flag Real Finset
variable {E T ι κ : Type*} [Lattice E] [BoundedOrder E] [RankLattice E] [CompleteSpace E] [Lattice T] [BoundedOrder T] [Fintype ι] [Fintype κ]

structure Fine (N : ℕ) (d η : ℝ) (n : ℕ) : Prop where
  mesh : Mesh η n
  mem : d ∈ Set.Icc η 1
  steps : ∃ k ∈ Set.Ioc (1 : ℝ) 2, ∃ I m : ℕ, 0 < m ∧ m ≤ n ∧ 10 ^ 4 * (N * n) ≤ η * k ^ I ∧
    7 * (I * (2 * η * m + 1000 / m) + (k - 1)) + 140 * η ≤ d * (d / 8)

theorem exists_fine {N : ℕ} {M : ℝ} (big : 10 ^ 4 ≤ M) (few : log N ≤ M) : ∃ η n, Fine N (M⁻¹ ^ 2 / 20) η n ∧ M⁻¹ ^ 30 ≤ η := by
  obtain ⟨K, lo, hi, large⟩ : ∃ K : ℕ, K ≤ M ∧ M ≤ 2 * K ∧ 10 ^ 4 ≤ K :=
    ⟨⌊M⌋₊, Nat.floor_le (by linarith), by linarith [Nat.lt_floor_add_one M], Nat.le_floor (mod_cast big)⟩
  have K4 : (10 ^ 4 : ℝ) ≤ K := mod_cast large
  have K1 : (1 : ℝ) ≤ K := by linarith
  have i0 : (0 : ℝ) < (K : ℝ)⁻¹ := by positivity
  have i1 := inv_le_one_of_one_le₀ K1
  have pw {a b : ℕ} (l : a + 2 ≤ b) : (K : ℝ)⁻¹ ^ b ≤ (K : ℝ)⁻¹ ^ a * (10 ^ 4)⁻¹ ^ 2 :=
    (pow_le_pow_of_le_one i0.le i1 l).trans (by rw [pow_add]; gcongr)
  have M0 : 0 < M := by linarith
  have half : (K : ℝ)⁻¹ / 2 ≤ M⁻¹ := le_of_eq_of_le (by ring) (inv_anti₀ M0 hi)
  refine ⟨(K : ℝ)⁻¹ ^ 30, 4 * K ^ 30, ⟨⟨by positivity, pow_le_one₀ i0.le i1, by push_cast; field_simp⟩, ⟨?_, ?_⟩, 1 + (K : ℝ)⁻¹ ^ 6,
    ⟨by linarith [pow_pos i0 6], by linarith [pow_le_one₀ i0.le i1 (n := 6)]⟩, K ^ 6 * (K * K), K ^ 15, by positivity,
    (Nat.pow_le_pow_right (by omega) (by simp)).trans (Nat.le_mul_of_pos_left _ four_pos), ?_, ?_⟩, by gcongr⟩
  · grw [← half]; linarith [@pw 2 30 (by simp), pow_pos i0 2]
  · grw [← big]; norm_num
  · have a : 2 ≤ (1 + (K : ℝ)⁻¹ ^ 6) ^ K ^ 6 :=
      le_of_eq_of_le (by push_cast; field_simp; norm_num) (one_add_mul_le_pow (by linarith [pow_pos i0 6]) _)
    have b : (N : ℝ) ≤ (2 ^ K) ^ 4 := (le_exp_log _).trans <| by
      rw [← le_log_iff_exp_le (by positivity), log_pow, log_pow]; push_cast; nlinarith [log_two_gt_d9]
    have c : (K : ℝ) ≤ 2 ^ K := mod_cast K.lt_two_pow_self.le
    rw [pow_mul, inv_pow _ 30, le_inv_mul_iff₀ (by positivity)]
    grw [← a]
    rw [pow_mul]
    refine le_trans ?_ (pow_le_pow_right₀ (K1.trans c) (by omega : 66 ≤ K))
    calc _ = 4 * 10 ^ 4 * N * (K : ℝ) ^ 60 := by push_cast; ring
      _ ≤ 2 ^ K * 2 ^ K * (2 ^ K) ^ 4 * (2 ^ K) ^ 60 := by gcongr ?_ * ?_ * ?_ * ?_ ^ 60 <;> linarith
      _ = _ := by generalize (2 : ℝ) ^ K = t; ring
  · refine le_trans (b := ((K : ℝ)⁻¹ / 2) ^ 2 / 20 * (((K : ℝ)⁻¹ / 2) ^ 2 / 20 / 8)) ?_ (by gcongr)
    rw [show ((K ^ 6 * (K * K) : ℕ) : ℝ) * (2 * (K : ℝ)⁻¹ ^ 30 * (K ^ 15 : ℕ) + 1000 / (K ^ 15 : ℕ)) = 1002 / K * (K : ℝ)⁻¹ ^ 6 by
      push_cast; field_simp; norm_num]
    grw [show 1002 / (K : ℝ) ≤ 1 from div_le_one_of_le₀ (by linarith) (by positivity)]
    linarith [@pw 4 6 le_rfl, @pw 4 30 (by simp), pow_pos i0 4]

theorem dist_le_of_steps {F G : Flag E} {d η : ℝ} {n : ℕ} (one : rk (⊤ : E) = 1) (mesh : Mesh η n) (hd : d ∈ Set.Icc η 1) (f : Within 2 F)
    (g : Within 2 G) (h : ∑ a ∈ range n, η * exc (F (η * (a + 1) + d)) (G (η * (a + 1) - d)) ≤ 2 * d) : dist G (F ⊔ G) ≤ 5 * d := by
  have d0 := mesh.pos.le.trans hd.1
  have u : Within (2 + d) (G.shift d) := by simpa using g.add (.const d0)
  have v : Within (2 + d) (F.shift (-d) ⊔ G.shift d) := ⟨u.pos, le_sup_of_le_right u.nonneg,
    sup_le (le_trans (by simpa using (F.shift (-d)).le_shift d0) (f.mono (by linarith)).le) u.le⟩
  have a := ((u.falls (by linarith [hd.2]) ⊤).riemann mesh).1
  have b := ((v.falls (by linarith [hd.2]) ⊤).riemann mesh).2.trans (mul_le_of_le_one_right mesh.pos.le (one ▸ rk_le_top _))
  have c := mean_mono (y := F ⊔ G) (z := (F.shift (-d) ⊔ G.shift d).shift d) fun t => by
    simpa using le_sup_of_le_right (G.antitone (by linarith))
  rw [← u.meanOn_eq] at a
  rw [← v.meanOn_eq] at b
  simp only [meanOn_top, top_inf_eq, Flag.sup_apply, shift_apply, sub_neg_eq_add, mean_shift, one, exc, mul_sub, sum_sub_distrib] at a b c h
  rw [Flag.dist_of_le le_sup_right]
  linarith [hd.1]

def skew (ν : ι → T → ℝ) (x : ι) (A : T) : ℝ := |ν x A - (ν x ⊤ / ∑ y, ν y ⊤) * ∑ y, ν y A|

theorem Setup.exists_few_endpoints_on_regular_pieces (P : Setup E T ι) {d : ℝ} (hd : d ∈ Set.Icc P.η 1) {τ ε : ℝ} {μ : κ → ι → T → ℝ}
    (mono : ∀ p x, Monotone (μ p x)) (super : ∀ p x, Super (μ p x)) (fresh : ∀ p x e, μ p x (P.j e) = μ p x ⊤ * rk e)
    (sum : ∀ x A, P.ν x A = ∑ p, μ p x A) {A : ℕ → T} (tight : ∀ a < P.n, P.q (A a) ≤ τ)
    (fit : ∑ a ∈ range P.n, P.η * ∑ x, stepDiscrepancy P.j (P.ν x) (P.G 1 x) (P.η * (a + 1)) (A a) ≤ d * (d / 8))
    (regular : ∀ x B, P.q B ≤ τ + 2 * P.σ → ∑ p, skew (μ p) x B ≤ ε) (small : Fintype.card ι * ε ≤ d / 128) :
    ∃ K : κ → Finset ι, (∀ p, ∀ x ∈ K p, ∀ y ∈ K p, d2 (P.G 1 x) (P.G 1 y) ^ 2 ≤ 20 * d) ∧ 3 / 4 - P.σ ≤ ∑ p, ∑ x ∈ K p, μ p x ⊤ := by
  classical
  have d0 := P.mesh.pos.trans_le hd.1
  have pos (p x) : 0 ≤ μ p x ⊤ := by simpa [fresh] using mono p x (le_top (a := P.j ⊥))
  have g (x) : Within 2 (P.G 1 x) := ((P.wF x).add (P.withinOne.smul zero_le_one)).mono (by norm_num)
  let ν (p A) := ∑ y, μ p y A
  let O (ν : T → ℝ) (x) (a : ℕ) := outside ν (P.j (P.G 1 x (P.η * (a + 1) + d))) (P.j (P.G 1 x (P.η * (a + 1) - d))) (A a)
  let D (p x) := ∑ a ∈ range P.n, P.η * O (ν p) x a
  have ν0 (p) : 0 ≤ ν p ⊤ := sum_nonneg fun x _ => pos p x
  refine ⟨fun p => {x | D p x < d * ν p ⊤}, fun p => ?_, ?_⟩
  · have le {x y} (hx : D p x < d * ν p ⊤) (hy : D p y < d * ν p ⊤) : dist (P.G 1 y) (P.G 1 x ⊔ P.G 1 y) ≤ 5 * d := by
      refine dist_le_of_steps P.term₀.one P.mesh hd (g x) (g y) (lt_of_mul_lt_mul_left (lt_of_le_of_lt (b := D p x + D p y) ?_ (by linarith)) (ν0 p)).le
      simp only [D, mul_sum, ← sum_add_distrib, ← mul_add, mul_left_comm _ P.η]
      refine P.mesh.sum_le fun a _ => ?_
      simp only [O, outside, ν, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
      generalize P.G 1 x (_ + d) = e, P.G 1 y (_ - d) = e', P.G 1 x (_ - d) = f, P.G 1 y (_ + d) = f'
      refine sum_le_sum fun z _ => ?_
      have := mono p z (inf_le_inf inf_le_right inf_le_right : A a ⊓ P.j e ⊓ (A a ⊓ P.j e') ≤ _)
      rw [← P.term₀.copy.inf, fresh] at this
      rw [excess_eq_rank_sub_rank_inf₂, fresh]
      linarith [super p z (A a ⊓ P.j e) (A a ⊓ P.j e'), mono p z (sup_le inf_le_left inf_le_left : A a ⊓ P.j e ⊔ A a ⊓ P.j e' ≤ _),
        mono p z (inf_le_left : A a ⊓ P.j f ≤ _), mono p z (inf_le_right : A a ⊓ P.j f' ≤ _)]
    simp only [mem_filter_univ]
    intro x hx y hy
    have := le hy hx
    rw [sup_comm] at this
    linarith [d2_sq_le_dist (g x).lawSupportedIn_Icc_zero (g y).lawSupportedIn_Icc_zero, dist_triangle_right (P.G 1 x) (P.G 1 y) (P.G 1 x ⊔ P.G 1 y), le hx hy]
  have each (x a) (l : a < P.n) : d * ∑ p, μ p x ⊤ / ν p ⊤ * O (ν p) x a ≤ stepDiscrepancy P.j (P.ν x) (P.G 1 x) (P.η * (a + 1)) (A a) + 4 * d * ε := by
    have r {B} (l : P.q B ≤ τ + 2 * P.σ) : |P.ν x B - ∑ p, μ p x ⊤ / ν p ⊤ * ν p B| ≤ ε := by
      rw [sum, ← sum_sub_distrib]; exact (abs_sum_le_sum_abs ..).trans (regular x B l)
    have t := tight a l
    have i (e) := abs_le.1 (r ((P.q_inf (A a) e).trans (by linarith)))
    have o := (P.terms x).outside_le (P.super_ν x) (P.wG (k := 1) (by simp) x) (P.mesh.mem l).1 d0.le (A a)
    simp only [O, outside, mul_add (_ / _), mul_sub, sum_add_distrib, sum_sub_distrib] at o ⊢
    generalize P.G 1 x (_ + d) = e, P.G 1 x (_ - d) = e' at o
    linear_combination o + d * ((i e).2 + (i e').2 + (abs_le.1 (r (B := A a) (by linarith [P.σ_nonneg]))).1 +
      (abs_le.1 (r ((P.q_fresh e).trans (by linarith [P.le_q (A a)])))).1)
  have a := P.mesh.sum_le fun a l => sum_le_sum fun x (_ : x ∈ univ) => each x a l
  have e : ∑ a ∈ range P.n, P.η * ∑ x, d * ∑ p, μ p x ⊤ / ν p ⊤ * O (ν p) x a = d * ∑ p, ∑ x, μ p x ⊤ / ν p ⊤ * D p x := by
    simp only [D, mul_sum]
    rw [sum_comm, sum_comm (s := (univ : Finset κ))]
    exact sum_congr rfl fun _ _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  rw [e] at a
  simp only [sum_add_distrib, mul_add P.η (∑ _, _), P.mesh.sum_const] at a
  rw [sum_const, card_univ, nsmul_eq_mul] at a
  have b := sum_le_sum fun p (_ : p ∈ univ) => sum_le_sum fun x (_ : x ∈ univ) =>
    show d * (μ p x ⊤ - if D p x < d * ν p ⊤ then μ p x ⊤ else 0) ≤ μ p x ⊤ / ν p ⊤ * D p x by
      have r := div_nonneg (pos p x) (ν0 p)
      split_ifs with l
      · have m : Monotone (ν p) := fun _ _ l => sum_le_sum fun y _ => mono p y l
        simpa using mul_nonneg r (sum_nonneg fun a _ => mul_nonneg P.mesh.pos.le
          (add_nonneg (sub_nonneg.2 (m inf_le_right)) (sub_nonneg.2 (m inf_le_left))) : 0 ≤ D p x)
      · grw [← not_lt.1 l]
        rw [mul_left_comm, div_mul_cancel_of_imp fun z => (sum_eq_zero_iff_of_nonneg fun x _ => pos p x).1 z x (mem_univ x), sub_zero]
  have c := P.full
  simp only [sum] at c
  rw [sum_comm] at c
  simp only [← mul_sum, sum_sub_distrib, sum_filter] at b ⊢
  exact le_of_mul_le_mul_left (by linear_combination a + fit + d * b + d ^ 2 * c + 16 * d * small) (pow_pos d0 2)

end FiniteCoverTheory.Pack
