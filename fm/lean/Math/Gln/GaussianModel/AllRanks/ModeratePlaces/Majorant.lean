import Gln.GaussianModel.AllRanks.Toric.ConvexPolytopes
import Gln.GaussianModel.AllRanks.Toric.Chow

noncomputable section

namespace Grand.Place

open Filter Topology MeasureTheory Toric Finset
open Chow (of)

variable {E C : Type} [AddCommGroup E] {m d : ℕ} {Y : Numbers E m} {D D' H P Q : Val E → ℝ} {x y x' y' : Chow E} {M M' : ℝ} {ι : Type*}

variable (E) in
def nef : Subsemiring (Chow E) := .closure (of '' {P | IsPolytope P})

theorem of_mem_nef (p : IsPolytope P) : of P ∈ nef E := Subsemiring.subset_closure ⟨P, p, rfl⟩

theorem num_nonneg (Y : Numbers E m) (h : 0 ≤ D) (n : x ∈ nef E) : 0 ≤ Y.num (of D * x) := by
  replace n := Subsemiring.mem_closure_iff.1 n
  induction n using AddSubmonoid.closure_induction with
  | zero => simp
  | add x y _ _ p q => rw [mul_add, map_add]; positivity
  | mem x n =>
    suffices ∃ (k : ℕ) (P : Fin k → Val E → ℝ), (∀ i, IsPolytope (P i)) ∧ ∏ i, of (P i) = x from
      let ⟨_, _, p, e⟩ := this; e ▸ Y.mul_prod_nonneg h fun i _ => p i
    induction n using Submonoid.closure_induction_left with
    | one => exact ⟨0, 0, by simp⟩
    | mul_left _ a _ _ b =>
      obtain ⟨Q, q, rfl⟩ := a
      obtain ⟨k, P, p, rfl⟩ := b
      exact ⟨_, Fin.cons Q P, Fin.cases q p, Fin.prod_univ_succ _⟩

theorem exists_nonneg (p : IsPolytope P) : ∃ H, IsPolytope H ∧ 0 ≤ H ∧ of H = of P :=
  let ⟨φ, l⟩ := p.nonempty; ⟨_, p.sub_unit φ, fun G => sub_nonneg.2 (l G), Chow.of_sub_unit p.toric φ⟩

def Under (x y : Chow E) : Prop := x ∈ nef E ∧ y - x ∈ nef E

namespace Under

theorem left (h : x ∈ nef E) (k : y ∈ nef E) : Under x (x + y) := ⟨h, by simpa⟩

theorem right (h : x ∈ nef E) (k : y ∈ nef E) : Under y (x + y) := ⟨k, by simpa⟩

theorem refl (h : x ∈ nef E) : Under x x := ⟨h, by simp⟩

protected theorem add (h : Under x y) (k : Under x' y') : Under (x + x') (y + y') := ⟨add_mem h.1 k.1, by convert add_mem h.2 k.2 using 1; ring⟩

protected theorem mul (h : Under x y) (k : Under x' y') : Under (x * x') (y * y') :=
  ⟨mul_mem h.1 k.1, by convert add_mem (mul_mem h.2 (add_mem k.1 k.2)) (mul_mem h.1 k.2) using 1; ring⟩

protected theorem prod {s : Finset ι} {x : ι → Chow E} (h : ∀ i, Under (x i) y) : Under (∏ i ∈ s, x i) (y ^ #s) := by
  induction s using Finset.cons_induction with
  | empty => simpa using refl (one_mem _)
  | cons i s _ k => simpa only [prod_cons, card_cons, pow_succ'] using (h i).mul k

protected theorem pow (h : Under x y) (k : ℕ) : Under (x ^ k) (y ^ k) := by simpa using Under.prod (s := range k) fun _ => h

theorem pow_sub (h : Under x y) (k : Under x' y) (d : ℕ) : ∃ w, Under w ((d + 1) • y ^ d) ∧ x ^ (d + 1) - x' ^ (d + 1) = (x - x') * w := by
  induction d with
  | zero => exact ⟨1, by simpa using refl (one_mem _), by simp⟩
  | succ d i =>
    obtain ⟨w, u, e⟩ := i
    exact ⟨w * x + x' ^ (d + 1), by convert (u.mul h).add (k.pow (d + 1)) using 1; ring, by linear_combination x * e⟩

theorem le (u : Under x y) (Y : Numbers E m) (h : 0 ≤ D) : Y.num (of D * x) ≤ Y.num (of D * y) := by simpa [mul_sub] using num_nonneg Y h u.2

theorem le' (u : Under x y) (Y : Numbers E m) (p : IsPolytope P) : Y.num (of P * x) ≤ Y.num (of P * y) :=
  let ⟨_, _, h, e⟩ := exists_nonneg p; e ▸ u.le Y h

end Under

theorem num_nonneg' (Y : Numbers E m) (p : IsPolytope P) (n : x ∈ nef E) : 0 ≤ Y.num (of P * x) := let ⟨_, _, h, e⟩ := exists_nonneg p; e ▸ num_nonneg Y h n

theorem num_mono (Y : Numbers E m) (a : IsToric D) (b : IsToric D') (l : D ≤ D') (n : x ∈ nef E) : Y.num (of D * x) ≤ Y.num (of D' * x) := by
  simpa [Chow.of_sub b a, sub_mul] using num_nonneg Y (sub_nonneg.2 l) n

structure Below (Y : Numbers E m) (d : ℕ) (Q D : Val E → ℝ) (M : ℝ) : Prop where
  toric : IsToric D
  le {H : Val E → ℝ} : IsPolytope H → Y.num (of D⁺ * of H ^ d) ≤ M * Y.num (of Q * of H ^ d)

namespace Below

theorem of_le (b : Below Y d Q D M) (a : IsToric D') (l : D' ≤ D) : Below Y d Q D' M :=
  ⟨a, fun h => (num_mono Y a.posPart b.1.posPart (posPart_mono l) (pow_mem (of_mem_nef h) d)).trans (b.le h)⟩

theorem mono (b : Below Y d Q D M) (q : IsPolytope Q) (l : M ≤ M') : Below Y d Q D M' :=
  ⟨b.1, fun h => (b.le h).trans (mul_le_mul_of_nonneg_right l (num_nonneg' Y q (pow_mem (of_mem_nef h) d)))⟩

protected theorem zero : Below Y d Q 0 0 := ⟨.zero, by simp⟩

protected theorem add (a : Below Y d Q D M) (b : Below Y d Q D' M') : Below Y d Q (D + D') (M + M') := ⟨a.1.add b.1, fun h => by
  grw [add_mul, ← a.le h, ← b.le h, ← map_add, ← add_mul, ← Chow.of_add a.1.posPart b.1.posPart]
  exact num_mono Y (a.1.add b.1).posPart (a.1.posPart.add b.1.posPart)
    (sup_le (add_le_add (le_posPart D) (le_posPart D')) (add_nonneg (posPart_nonneg D) (posPart_nonneg D'))) (pow_mem (of_mem_nef h) d)⟩

theorem exists_bound (Y : Numbers E m) (d : ℕ) (q : IsPolytope Q) (M : ℝ) : ∃ K > 0, ∀ {H D x M'}, IsPolytope H → Below Y d Q H M → Below Y d Q D M' →
    0 ≤ M' → Under x (of H ^ d) → Y.num (of D * x) ≤ M' * K := by
  obtain ⟨T, t, o⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * (d + 1) * M)).and (eventually_ge_atTop 1)).exists
  refine ⟨max (2 * Y.num ((T • of Q) ^ (d + 1))) 1, by simp, fun {H D x M'} h b a p u => ?_⟩
  grw [num_mono Y a.1 a.1.posPart (le_posPart D) u.1, u.le Y (posPart_nonneg D), a.le h, ← le_max_left]
  gcongr
  have n := of_mem_nef h
  have n' := nsmul_mem (of_mem_nef q) T
  have k := (num_mono Y b.1 b.1.posPart (le_posPart H) (pow_mem (of_mem_nef (h.add (q.nsmul T))) d)).trans (b.le (h.add (q.nsmul T)))
  rw [Chow.of_add h.toric (q.nsmul T).toric, Chow.of_nsmul q.toric] at k
  obtain ⟨w, u, e⟩ := (Under.refl (add_mem n n')).pow_sub (.right n n') d
  have l := u.le' Y h
  rw [add_sub_cancel_right] at e
  rw [← e, map_sub, pow_succ' (_ + _), add_mul, map_add, mul_smul_comm, smul_mul_assoc, map_nsmul, map_nsmul] at l
  have z := num_nonneg' Y q (pow_mem (add_mem n n') d)
  grw [((Under.left n n').pow d).le' Y q]
  simp only [nsmul_eq_mul (α := ℝ), Nat.cast_succ] at l
  nlinarith [mul_le_mul_of_nonneg_left k (show (0 : ℝ) ≤ d + 1 by positivity), mul_le_mul_of_nonneg_right t z,
    mul_le_mul_of_nonneg_right (Nat.one_le_cast.2 o) z]

end Below

structure HasPlaces (Y : Numbers E m) (d : ℕ) (Q : Val E → ℝ) (N : E → ℝ) (val : C → Val E) : Prop where
  polytope : IsPolytope Q
  out {H : Val E → ℝ} : IsPolytope H → 0 ≤ H → Q ≤ H → ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (G : X → Val E),
    (∀ φ, Integrable (G · φ) μ ∧ ∫ x, |G x φ| ∂μ ≤ N φ * Y.num (of Q * of H ^ d)) ∧
    (∀ P, IsPolytope P → 0 ≤ P → P ≤ H → ∫ x, P (G x) ∂μ ≤ Y.num (of P * of H ^ d)) ∧
    (∀ φ, lin φ ≤ H → IsPolytope (H - seg φ) → Y.num (of (seg φ) * of H ^ d) ≤ ∫ x, seg φ (G x) ∂μ) ∧
    ∀ s : Set E, s.Countable → ∀ᵐ x ∂μ, ∃ c, ∀ φ ∈ s, val c φ = G x φ

namespace HasPlaces

variable {N : E → ℝ} {val : C → Val E} (B : HasPlaces Y d Q N val)
include B

theorem below [Countable ι] {φ : ι → E} {w : ι → ℝ} (a : IsToric D) (s : Summable fun i => N (φ i)) (p : ∀ i, 0 ≤ w i)
    (t : HasSum (fun i => w i * N (φ i)) M)
    (l : ∀ c u u', HasSum (fun i => |val c (φ i)|) u → HasSum (fun i => w i * |val c (φ i)|) u' → D (val c) ≤ u') : Below Y d Q D M := by
  obtain ⟨k, ψ, R, r, o, e⟩ : ∃ (k : ℕ) (ψ : Fin k → E) (R : Val E → ℝ), IsPolytope R ∧ 0 ≤ R ∧ D⁺ = ∑ i, seg (ψ i) - R := by
    obtain ⟨P, p, q⟩ := isToric_iff.1 a.posPart
    obtain ⟨P', p', z⟩ := q.exists_zonotope
    obtain ⟨χ, k, ψ, e⟩ := z.exists_sum
    have r := (p.add p').add (isPolytope_lin (-χ))
    obtain ⟨ω, l⟩ := r.nonempty
    refine ⟨_, Fin.cons (-ω) ψ, _, r.add (isPolytope_seg (-ω)), le_trans (by simp) (add_le_add (mem_points.1 l) (lin_le_seg _)), ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, map_neg]
    linear_combination e
  have q := B.polytope
  have sg : IsPolytope (∑ i, seg (ψ i)) := .sum fun _ _ => isPolytope_seg _
  have key {H₀} (h : IsPolytope H₀) (h0 : 0 ≤ H₀) : letI H := H₀ + (Q ⊔ 0 + R + ∑ i, seg (ψ i)); Y.num (of D⁺ * of H ^ d) ≤ M * Y.num (of Q * of H ^ d) := by
    generalize eH : H₀ + _ = H
    have q0 : 0 ≤ Q ⊔ 0 := le_sup_right
    have s0 : 0 ≤ ∑ i, seg (ψ i) := sum_nonneg fun _ _ => seg_nonneg _
    have lR : R ≤ H := by grw [← eH, ← h0, ← q0, ← s0]; simp
    obtain ⟨X, _, μ, G, int, up, low, ae⟩ := B.out (eH ▸ h.add (((q.sup .zero).add r).add sg)) (o.trans lR) (by grw [← eH, ← h0, ← o, ← s0]; simp)
    have i {D} (a : IsToric D) := a.integrable fun φ => (int φ).1
    have sum {w : ι → ℝ} {M} (p : ∀ i, 0 ≤ w i) (t : HasSum (fun i => w i * N (φ i)) M) :
        ∃ f, Integrable f μ ∧ ∫ x, f x ∂μ ≤ M * Y.num (of Q * of H ^ d) ∧ ∀ᵐ x ∂μ, HasSum (fun i => w i * |G x (φ i)|) (f x) := by
      have j (i) := (int (φ i)).1.abs.const_mul (w i)
      have b (i) : ∫ x, w i * |G x (φ i)| ∂μ ≤ w i * N (φ i) * Y.num (of Q * of H ^ d) := by
        rw [integral_const_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (int _).2 (p i)
      have s : Summable fun i => ‖(j i).toL1‖ := (t.mul_right _).summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => by
        simpa [L1.norm_of_fun_eq_integral_norm, abs_of_nonneg (p i)] using b i
      refine ⟨_, L1.integrable_coeFn (∑' i, (j i).toL1), ?_, ?_⟩
      · have u := s.of_norm.hasSum.mapL (L1.integralCLM (E := ℝ))
        simp only [← L1.integral_eq, L1.integral_eq_integral, L1.integral_of_fun_eq_integral] at u
        exact hasSum_le b u (t.mul_right _)
      filter_upwards [Lp.hasSum_coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.2 s), ae_all_iff.2 fun i => (j i).coeFn_toL1] with x s e
      simpa only [e] using s
    obtain ⟨f, j, b, u⟩ := sum p t
    obtain ⟨f', -, -, u'⟩ := sum (w := fun _ => 1) (by simp) (s.hasSum.mul_left 1)
    refine le_trans ?_ ((integral_mono_ae (i a.posPart) j ?_).trans b)
    · rw [e, Chow.of_sub sg.toric r.toric, Chow.of_sum fun _ _ => isToric_seg _, sub_mul, map_sub, sum_mul, map_sum]
      simp only [Pi.sub_apply]
      rw [integral_sub (i sg.toric) (i r.toric)]
      simp only [Finset.sum_apply]
      rw [integral_finsetSum _ fun _ _ => i (isToric_seg _)]
      refine sub_le_sub (sum_le_sum fun j m => low _ ?_ ?_) (up R r o lR)
      · grw [← eH, ← h0, ← q0, ← o, ← single_le_sum (fun i _ => seg_nonneg (ψ i)) m]; simp [lin_le_seg]
      · rw [← eH, add_sub_assoc, add_sub_assoc, ← sum_erase_eq_sub m]
        exact h.add (((q.sup .zero).add r).add (.sum fun _ _ => isPolytope_seg _))
    obtain ⟨F, same⟩ := a.exists_finset
    filter_upwards [u, u', ae _ (F.countable_toSet.union (Set.countable_range φ))] with x u u' ⟨c, e⟩
    refine max_le ?_ (u.nonneg fun i => mul_nonneg (p i) (abs_nonneg _))
    simp only [← fun i => e (φ i) (by simp), one_mul] at u u'
    exact same _ _ (fun _ m => e _ (.inl m)) ▸ l c _ _ u' u
  refine ⟨a, fun {H'} h => ?_⟩
  obtain ⟨H, h, o, e⟩ := exists_nonneg h
  have z := ((q.sup .zero).add r).add sg
  generalize Q ⊔ 0 + R + ∑ i, seg (ψ i) = Z at key z
  have lim (x : Chow E) : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ ^ d * Y.num (x * of (n • H + Z) ^ d)) atTop (𝓝 (Y.num (x * of H ^ d))) := by
    have c : Continuous fun t : ℝ => Y.num (x * (of H + t • of Z) ^ d) := by
      simp only [add_pow, mul_sum, map_sum, smul_pow, mul_smul_comm, smul_mul_assoc, map_smul]; fun_prop
    refine ((c.tendsto' 0 _ (by simp)).comp tendsto_inv_atTop_nhds_zero_nat).congr' ((eventually_ne_atTop 0).mono fun n o => ?_)
    dsimp only [Function.comp_apply]
    rw [← smul_eq_mul (_ ^ d), ← map_smul, ← mul_smul_comm, ← smul_pow, Chow.of_add (h.nsmul n).toric z.toric, Chow.of_nsmul h.toric, smul_add,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by simpa)]
  refine e ▸ le_of_tendsto_of_tendsto' (lim _) ((lim _).const_mul M) fun n => ?_
  grw [key (h.nsmul n) (nsmul_nonneg o n), mul_left_comm]

theorem below_abs (φ : E) : Below Y d Q (fun G => |G φ|) (N φ) :=
  B.below (φ := fun _ : Unit => φ) (w := 1) (by fun_prop) .of_finite (by simp) (by simpa using hasSum_unique fun _ : Unit => N φ)
    fun _ _ _ _ u => by simpa using le_hasSum u () (by simp)

theorem sees_chains {φ : ℕ → E} (s : Summable fun i => N (φ i)) : ∃ K : ℝ, ∀ (ε : ℝ) (D : Val E → ℝ) (Δ : Fin d → Val E → ℝ), 0 < ε → IsToric D →
    (∀ j, IsPolytope (Δ j)) → (∀ c u, HasSum (fun i => |val c (φ i)|) u → -(ε * u) ≤ D (val c) ∧ ∀ j, |Δ j (val c)| ≤ u) →
      -(K * ε) ≤ Y.num (of D * ∏ j, of (Δ j)) := by
  have b {D} {ε : ℝ} (a : IsToric D) (p : 0 ≤ ε) (l : ∀ c u, HasSum (fun i => |val c (φ i)|) u → D (val c) ≤ ε * u) : Below Y d Q D (ε * |∑' i, N (φ i)|) :=
    (B.below a s (fun _ => p) (s.hasSum.mul_left ε) fun c _ _ u u' => (u.mul_left ε).unique u' ▸ l c _ u).mono B.polytope (by grw [← le_abs_self])
  obtain ⟨K, -, k⟩ := Below.exists_bound Y d B.polytope (d * |∑' i, N (φ i)|)
  refine ⟨|∑' i, N (φ i)| * K, fun ε D Δ p a q l => ?_⟩
  have h : IsPolytope (∑ j, Δ j) := .sum fun j _ => q j
  have := k h (b h.toric (by simp) fun c u s => by simpa using sum_le_sum fun j (_ : j ∈ univ) => le_of_abs_le ((l c u s).2 j))
    (b a.neg p.le fun c u s => neg_le.1 (l c u s).1) (by positivity) (x := ∏ j, of (Δ j)) <| by
      simpa using Under.prod (s := univ) fun j => show Under (of (Δ j)) (of (∑ j, Δ j)) from ⟨of_mem_nef (q j), by
        rw [Chow.of_sum fun j _ => (q j).toric, ← sum_erase_eq_sub (mem_univ j)]; exact sum_mem fun j _ => of_mem_nef (q j)⟩
  rw [Chow.of_neg, neg_mul, map_neg] at this
  linarith

end HasPlaces

end Grand.Place
