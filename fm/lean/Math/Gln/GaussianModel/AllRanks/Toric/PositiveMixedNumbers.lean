import Gln.GaussianModel.AllRanks.Toric.McMullenValuation
import Gln.GaussianModel.MaassForms.Variety.IntersectionForm.ClassPolynomials

noncomputable section

namespace Grand.Toric

open Finset Filter Topology Maass.Cycles
open Chow (of)

variable {E : Type} [AddCommGroup E] {ι : Type*} {A B D P Q R : Val E → ℝ} {L : Chow E →ₗ[ℝ] ℝ} {k d : ℕ}

@[simp] theorem of_lin (φ : E) : of (lin φ) = 0 := Chow.of_unit φ

structure PosOn (L : Chow E →ₗ[ℝ] ℝ) (P A : Val E → ℝ) : Prop where
  toric : IsToric A
  nonneg : 0 ≤ A
  out {D : Val E → ℝ} : IsToric D → 0 ≤ D → D ≤ A → 0 ≤ L (of D * of P)

namespace PosOn

theorem zero : PosOn L P 0 := ⟨.zero, le_rfl, fun _ a b => by simp [b.antisymm a]⟩

theorem add (a : PosOn L P A) (b : PosOn L P B) : PosOn L P (A + B) := by
  refine ⟨a.1.add b.1, add_nonneg a.2 b.2, fun {D} t p l => ?_⟩
  have := b.out (t.sub (t.inf a.1)) (by simp) (by rw [sub_inf, sub_self]; exact sup_le b.2 (sub_le_iff_le_add'.2 l))
  rw [Chow.of_sub t (t.inf a.1), sub_mul, map_sub] at this
  linarith [a.out (t.inf a.1) (le_inf p a.2) inf_le_right]

theorem sum {s : Finset ι} {A : ι → Val E → ℝ} (a : ∀ i, PosOn L P (A i)) : PosOn L P (∑ i ∈ s, A i) :=
  sum_induction _ _ (fun _ _ => add) zero fun i _ => a i

theorem nsmul (a : PosOn L P A) (n : ℕ) : PosOn L P (n • A) := by simpa only [sum_const, card_range] using sum (s := range n) fun _ => a

theorem of_sup {φ : E} (q : IsPolytope Q) (h : ∀ D, 0 ≤ D → 0 ≤ L (of D * of Q)) (e : P = lin φ ⊔ Q) : PosOn L P (P - lin φ) := by
  subst e
  refine ⟨by fun_prop, by simp, fun {D} _ p l => ?_⟩
  rw [mul_comm, Chow.of_mul_congr (D' := Q) (by fun_prop) q.toric, mul_comm]
  exacts [h D p, fun G n => max_eq_right (le_of_not_ge fun c => n (le_antisymm (by simpa [show Q G ≤ G φ from c] using l G) (p G)))]

end PosOn

def HasMass (L : Chow E →ₗ[ℝ] ℝ) : Prop := ∀ A B : Val E → ℝ, IsToric A → IsToric B → ∃ C, ∀ (D P) (m n : ℕ), 0 < m → 0 < n →
  IsToric D → IsPolytope P → (∀ G, |D G| ≤ m * A G) → (∀ G, P G ≤ n * B G) → |L (of D * of P)| ≤ C * m * n

theorem quadratic_add_abs_le_of_near_multiple {i j : ℕ} {x e : ℝ} (h : 4 * |x - i * e| < e) : 4 * j * x - 2 * j ^ 2 * e + |i * e - j * e| ≤ 4 * i * x - 2 * i ^ 2 * e := by
  have p : 0 < e := lt_of_le_of_lt (by positivity) h
  have a := le_abs_self (x - i * e)
  have b := neg_abs_le (x - i * e)
  rcases lt_trichotomy i j with l | rfl | l
  · have l : (i + 1 : ℝ) ≤ j := mod_cast l
    rw [abs_of_nonpos (by nlinarith)]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ j - i by linarith) (show 0 ≤ 2 * (j - i) * e - e - 4 * (x - i * e) by nlinarith)]
  · simp
  · have l : (j + 1 : ℝ) ≤ i := mod_cast l
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ i - j by linarith) (show 0 ≤ 2 * (i - j) * e - e + 4 * (x - i * e) by nlinarith)]

theorem eq_of_near_multiple {i j : ℕ} {x e : ℝ} (h : 4 * |x - i * e| < e) (k : 4 * |x - j * e| < e) : i = j := by
  have p : 0 < e := lt_of_le_of_lt (by positivity) h
  have : |i * e - j * e| ≤ 0 := by linarith [quadratic_add_abs_le_of_near_multiple (j := j) h, quadratic_add_abs_le_of_near_multiple (j := i) k, abs_nonneg (j * e - i * e)]
  simpa [sub_eq_zero, p.ne'] using this

variable [Module ℚ E]

theorem HasMass.posOn_triple_tie_locus (mass : HasMass L) (r : IsPolytope R) (w : E)
    (pos : ∀ x y, PosOn L (lin x ⊔ (lin y ⊔ R)) fun G => |G x - G w| + |G y - G w|) (x y h : E) : PosOn L (lin x ⊔ (lin y ⊔ R)) (seg h) := by
  refine ⟨by simp, seg_nonneg h, fun {D} t p l => ?_⟩
  set P := lin x ⊔ (lin y ⊔ R)
  have tP : IsToric P := by fun_prop
  obtain ⟨C, c⟩ := mass D (fun G => 4 * |G x - G w| + 4 * |G y - G w| + 6 * |G h| + |P G|) t (by fun_prop)
  have ⟨U, V, u, v, uv⟩ := t
  obtain ⟨C', c'⟩ := mass (fun G => 2 * |G h|) (U ⊔ V) (by fun_prop) (by fun_prop)
  refine le_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (-C - 2 * C')) ((eventually_gt_atTop 0).mono fun N n0 => ?_)
  have n1 : (1 : ℝ) ≤ N := mod_cast n0
  obtain ⟨e, he⟩ : ∃ e : E, ∀ G : Val E, G h = N ^ 2 * G e := ⟨((N : ℚ) ^ 2)⁻¹ • h, fun G => by rw [Val.map_rat]; push_cast; field_simp⟩
  let s := range N ×ˢ range N
  have card : #s = N ^ 2 := by simp [s, sq]
  have le {n} (m : n ∈ s) : (n.1 : ℝ) ≤ N ∧ (n.2 : ℝ) ≤ N := by simp [s] at m; simp [m.1.le, m.2.le]
  let Q (n : ℕ × ℕ) := lin (x - n.1 • e) ⊔ (lin (y - n.2 • e) ⊔ R)
  have q n : IsPolytope (Q n) := by fun_prop
  have near (m n G) : Q m G ≤ Q n G + (|n.1 * G e - m.1 * G e| + |n.2 * G e - m.2 * G e|) := by
    simp only [Q, Pi.sup_apply, lin_apply, ← max_add_add_right]
    simp only [map_sub, map_nsmul, nsmul_eq_mul]
    gcongr ?_ ⊔ (?_ ⊔ ?_) <;> linarith [le_abs_self (n.1 * G e - m.1 * G e), le_abs_self (n.2 * G e - m.2 * G e),
      abs_nonneg (n.1 * G e - m.1 * G e), abs_nonneg (n.2 * G e - m.2 * G e)]
  have near' {n} (m : n ∈ s) (G) : |Q n G - P G| ≤ 2 * N * |G e| := by
    have a := near n 0 G
    have b := near 0 n G
    simp [show Q 0 = P by simp [P, Q]] at a b
    grw [(le m).1, (le m).2] at a b
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  let K (n : ℕ × ℕ) (G : Val E) := max (D G - (4 * N ^ 2 : ℕ) * (|G x - G w - n.1 * G e| + |G y - G w - n.2 * G e|)) 0
  have k n : IsToric (K n) := by fun_prop
  have kD n : K n ≤ D := fun G => max_le (sub_le_self _ (by positivity)) (p G)
  have supp {n G} (z : K n G ≠ 0) : 4 * |G x - G w - n.1 * G e| < G e ∧ 4 * |G y - G w - n.2 * G e| < G e := by
    have := ((lt_max_iff.1 ((show _ < D G by simpa [K] using z).trans_le (l G))).resolve_right
      (not_lt.2 (show 0 ≤ 4 * (N : ℝ) ^ 2 * (|G x - G w - n.1 * G e| + |G y - G w - n.2 * G e|) by positivity)))
    rw [he, mul_comm 4, mul_assoc, mul_lt_mul_iff_right₀ (by positivity)] at this
    constructor <;> linarith [abs_nonneg (G x - G w - n.1 * G e), abs_nonneg (G y - G w - n.2 * G e)]
  have ne : s.Nonempty := ⟨0, by simpa [s]⟩
  let f (i : ℕ) (x : E) (G : Val E) := 4 * i * (G x - G w) - 2 * i ^ 2 * G e
  have pf i x : IsPolytope (f i x) := by convert isPolytope_unit ((4 * i) • (x - w) - (2 * i ^ 2) • e); simp [f]
  let F G := s.sup' ne fun n => f n.1 x G + f n.2 y G + Q n G
  have pF : IsPolytope F := .fun_finsetSup' _ fun n _ => ((pf ..).add (pf ..)).add (q n)
  have step n (m : n ∈ s) : L (of (K n) * of F) ≤ L (of (Q n - P) * of D) + L (of D * of P) := by
    have := ((pos (x - n.1 • e) (y - n.2 • e)).nsmul (4 * N ^ 2)).out (t.sub (k n)) (sub_nonneg.2 (kD n)) fun G =>
      sub_le_comm.1 (le_max_of_le_left (by simp [sub_right_comm, mul_add]))
    change 0 ≤ L (_ * of (Q n)) at this
    rw [Chow.of_sub t (k n), sub_mul, map_sub] at this
    have same : of F * of (K n) = of (Q n) * of (K n) := by
      rw [← Chow.of_add_unit (q n).toric ((4 * n.1) • (x - w) - (2 * n.1 ^ 2) • e + ((4 * n.2) • (y - w) - (2 * n.2 ^ 2) • e))]
      refine Chow.of_mul_congr pF.toric ((q n).toric.add (isToric_unit _)) fun G z => ?_
      trans f n.1 x G + f n.2 y G + Q n G
      · exact le_antisymm (sup'_le _ _ fun m _ => by linarith [near m n G, quadratic_add_abs_le_of_near_multiple (j := m.1) (supp z).1, quadratic_add_abs_le_of_near_multiple (j := m.2) (supp z).2])
          (le_sup'_of_le _ m le_rfl)
      · simp [f, add_comm (Q n G)]
    simp only [Chow.of_sub (q n).toric tP, mul_comm (of (K n)), same, mul_comm _ (of D), mul_sub, map_sub] at this ⊢
    linarith
  have a := c (∑ n ∈ s, K n) F 1 N one_pos n0 (.sum fun n _ => k n) pF (fun G => by
    rw [Finset.sum_apply, abs_of_nonneg (by positivity), Nat.cast_one, one_mul]
    by_cases! z : ∀ n ∈ s, K n G = 0
    · exact (sum_eq_zero z).trans_le (p G)
    obtain ⟨n, m, z⟩ := z
    exact (sum_eq_single_of_mem n m fun _ _ => not_imp_comm.1 fun y =>
      Prod.ext (eq_of_near_multiple (supp y).1 (supp z).1) (eq_of_near_multiple (supp y).2 (supp z).2)).trans_le (kD n G)) fun G => sup'_le _ _ fun n m => by
    have b {i : ℕ} (l : (i : ℝ) ≤ N) x : f i x G ≤ 4 * N * |G x - G w| + 2 * N ^ 2 * |G e| := by
      grw [← l, ← le_abs_self (G x - G w), ← neg_le_abs (G e)]; simp [f]
    rw [he, abs_mul, abs_sq]
    nlinarith [b (le m).1 x, b (le m).2 y, (abs_le.1 (near' m G)).2, le_abs_self (P G), abs_nonneg (P G),
      show N * |G e| ≤ N ^ 2 * |G e| by gcongr; nlinarith, show N ^ 2 * |G e| ≤ N ^ 3 * |G e| by gcongr <;> simp [n1]]
  have tS n (_ : n ∈ s) := (q n).toric.sub tP
  have b W (w : IsPolytope W) (l : W ≤ U ⊔ V) := c' (∑ n ∈ s, (Q n - P)) W N 1 n0 one_pos (.sum tS) w (fun G => by
    rw [Finset.sum_apply, he, abs_mul, abs_sq]
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ _ fun n m => near' m G).trans (by simp [card]; linarith))) fun G => by simpa using l G
  have := sum_le_sum step
  rw [sum_add_distrib, ← map_sum, ← map_sum, ← sum_mul, ← sum_mul, ← Chow.of_sum tS, ← Chow.of_sum fun n _ => k n, sum_const, card] at this
  nth_rw 1 [uv, Chow.of_sub u.toric v.toric, mul_sub, map_sub] at this
  have b₁ := (abs_le.1 (b U u le_sup_left)).2
  have b₂ := (abs_le.1 (b V v le_sup_right)).1
  rw [div_le_iff₀ (by positivity), ← mul_le_mul_iff_left₀ (a := (N : ℝ)) (by positivity)]
  push_cast [nsmul_eq_mul] at this a b₁ b₂
  linarith [(abs_le.1 a).1]

theorem HasMass.nonneg (mass : HasMass L) (h : ∀ D φ, 0 ≤ D → 0 ≤ L (of D * of (seg φ))) (p : IsPolytope P) : ∀ D, 0 ≤ D → 0 ≤ L (of D * of P) := by
  let f (w : E) (l : List E) := l.foldr (lin · ⊔ ·) (lin w)
  have poly w l : IsPolytope (f w l) := by induction l; exacts [isPolytope_lin w, (isPolytope_lin _).sup ‹_›]
  have swap x w l : lin x ⊔ f w l = lin w ⊔ f x l := by
    induction l with
    | nil => exact sup_comm ..
    | cons y l e => exact (sup_left_comm ..).trans ((congrArg _ e).trans (sup_left_comm ..))
  obtain ⟨w, l, rfl⟩ : ∃ w l, P = f w l := p.induction (fun w => ⟨w, [], rfl⟩) fun _ x _ ⟨w, l, e⟩ => ⟨w, x :: l, e ▸ rfl⟩
  clear p
  induction l using List.twoStepInduction generalizing w with
  | nil => simp [f]
  | singleton x =>
    rw [show f w [x] = seg (x - w) + lin w by ext; simp [f, seg, ← max_add_add_right]]
    simpa only [Chow.of_add (isToric_seg _) (isToric_lin w), of_lin, add_zero] using (h · _)
  | cons_cons x y l _ ih =>
    have key := mass.posOn_triple_tie_locus (poly w l) w (fun x y => by
      have a := PosOn.of_sup (P := f w (x :: y :: l)) (poly ..) (ih y w) rfl
      have b := PosOn.of_sup (P := f w (x :: y :: l)) (poly ..) (ih x w) (sup_left_comm ..)
      have c := PosOn.of_sup (P := f w (x :: y :: l)) (poly ..) (ih y x) (swap x w (y :: l))
      refine ⟨by fun_prop, fun _ => by dsimp; positivity, fun t p l => (((a.add b).add c).nsmul 2).out t p (l.trans fun G => ?_)⟩
      have a := a.2 G
      have b := b.2 G
      have c := c.2 G
      simp only [two_nsmul, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, lin_apply] at a b c ⊢
      cases abs_cases (G x - G w) <;> cases abs_cases (G y - G w) <;> linarith) x y
    intro D p
    by_cases t : IsToric D
    · obtain ⟨s, le⟩ := t.exists_abs_le
      refine ((PosOn.sum (s := s) fun φ => (key φ).add (key (-φ))).nsmul 2).out t p fun G => ?_
      simpa [seg, max_zero_add_max_neg_zero_eq_abs_self] using (le_abs_self _).trans (le G)
    · simp [Chow.of_eq_zero_of_not_isToric t]

end Grand.Toric
