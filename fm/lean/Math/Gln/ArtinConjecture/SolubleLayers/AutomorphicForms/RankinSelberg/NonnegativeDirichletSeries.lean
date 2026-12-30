import Gln.ArtinConjecture.GaloisFields.LFunctions.PairSeries.EulerIdentity
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
namespace ArtinSoluble.X.A12.InverseRoots₂
open Filter Topology
open ArtinGaloisProofs.a12_l1d (pol negLogTerm negLogTerm_sum)

def Pos (f : ℂ → ℂ) : Prop := ∃ (ι : Type) (a : ι → NNReal) (n : ι → ℕ+), ∀ s : ℂ, 1 < s.re → HasSum (fun i => (a i : ℂ) * (n i : ℂ) ^ (-s)) (f s)

variable {f g : ℂ → ℂ} {s : ℂ} {J : Type}

theorem norm_term (a : NNReal) (n : ℕ+) (s : ℂ) : (‖(a : ℂ) * (n : ℂ) ^ (-s)‖ : ℂ) = a * (n : ℂ) ^ (-(s.re : ℂ)) := by
  simp [Complex.norm_natCast_cpow_of_pos n.pos, Complex.ofReal_cpow]

namespace Pos
theorem congr (h : Pos f) (e : ∀ s : ℂ, 1 < s.re → f s = g s) : Pos g := let ⟨ι, a, n, h⟩ := h; ⟨ι, a, n, fun s k => e s k ▸ h s k⟩
theorem const {a : ℝ} (h : 0 ≤ a) : Pos fun _ => a := by lift a to NNReal using h; exact ⟨Unit, fun _ => a, 1, by simp⟩
theorem cpow (n : ℕ+) : Pos fun s => (n : ℂ) ^ (-s) := ⟨Unit, 1, fun _ => n, by simp⟩

theorem mul (h : Pos f) (k : Pos g) : Pos fun s => f s * g s := by
  obtain ⟨ι, a, n, h⟩ := h
  obtain ⟨κ, b, m, k⟩ := k
  refine ⟨ι × κ, fun i => a i.1 * b i.2, fun i => n i.1 * m i.2, fun s r => ?_⟩
  have := summable_mul_of_summable_norm (h s r).summable.norm (k s r).summable.norm
  have := (h s r).mul (k s r) this
  refine this.congr_fun fun i => ?_
  push_cast; rw [Complex.natCast_mul_natCast_cpow]; ring

theorem pow (h : Pos f) : ∀ n : ℕ, Pos fun s => f s ^ n
  | 0 => by simpa using const zero_le_one
  | n + 1 => (pow h n).mul h

theorem real (h : Pos f) {x : ℝ} (k : 1 < x) : (‖f x‖ : ℂ) = f x := by
  obtain ⟨ι, a, n, h⟩ := h
  have := Complex.hasSum_ofReal.2 (h x k).summable.norm.hasSum
  simp only [norm_term] at this
  rw [(h x k).unique this, Complex.norm_of_nonneg (by positivity)]

theorem exists_sum {f : J → ℂ → ℂ} (h : ∀ j, Pos (f j)) (k : ∀ x : ℝ, 1 < x → Summable (f · x)) : ∃ g, Pos g ∧ ∀ s : ℂ, 1 < s.re → HasSum (f · s) (g s) := by
  choose ι a n h using h
  have (s : ℂ) (r : 1 < s.re) : Summable fun i : Σ j, ι j => (a i.1 i.2 : ℂ) * (n i.1 i.2 : ℂ) ^ (-s) := by
    have this (j) := Complex.hasSum_re (h j s.re r)
    simp only [← norm_term, Complex.ofReal_re] at this
    exact .of_norm ((summable_sigma_of_nonneg fun _ => norm_nonneg _).2 ⟨fun j => (this j).summable,
      (Complex.hasSum_re (k _ r).hasSum).summable.congr fun j => (this j).tsum_eq.symm⟩)
  exact ⟨_, ⟨_, _, _, fun s r => (this s r).hasSum⟩, fun s r => (this s r).hasSum.sigma fun j => h j s r⟩

theorem sum {f : J → ℂ → ℂ} (h : ∀ j, Pos (f j)) (k : ∀ s : ℂ, 1 < s.re → HasSum (f · s) (g s)) : Pos g :=
  let ⟨_, a, b⟩ := exists_sum h fun x r => (k x r).summable
  a.congr fun s r => (b s r).unique (k s r)

theorem exp (h : Pos f) : Pos fun s => (f s).exp - 1 :=
  sum (fun n : ℕ => (const (a := ((n + 1).factorial : ℝ)⁻¹) (by positivity)).mul (h.pow (n + 1))) fun s _ => by
    simpa [Complex.exp_eq_exp_ℂ] using (hasSum_nat_add_iff' 1).2 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (f s))

theorem prod {f : J → ℂ → ℂ} (h : ∀ j, Pos (f j)) (k : ∀ s : ℂ, 1 < s.re → HasProd (fun j => (f j s).exp) (g s)) : Pos fun s => g s - 1 := by
  obtain ⟨l, a, b⟩ := exists_sum h fun x r => .of_norm <| summable_of_sum_le (c := ‖g x‖) (fun _ => norm_nonneg _) fun S =>
    ge_of_tendsto (x := atTop) (Tendsto.norm (k x r)) <| (eventually_ge_atTop S).mono fun T le => by
      rw [← Complex.exp_sum, ← Finset.sum_congr rfl fun j _ => (h j).real r, ← Complex.ofReal_sum, Complex.norm_exp_ofReal]
      exact (Finset.sum_le_sum_of_subset_of_nonneg le fun _ _ _ => norm_nonneg _).trans ((lt_add_one _).le.trans (Real.add_one_le_exp _))
  exact a.exp.congr fun s r => by rw [(k s r).unique (b s r).cexp]
end Pos

theorem small {q : ℕ+} (two : 2 ≤ (q : ℕ)) {c : ℂ} (h : ‖c‖ ≤ q) (r : 1 < s.re) : ‖c * (q : ℂ) ^ (-s)‖ < 1 := by
  rw [Complex.cpow_neg, ← div_eq_mul_inv, norm_div, Complex.norm_natCast_cpow_of_pos q.pos, div_lt_one (by positivity)]
  exact h.trans_lt (Real.self_lt_rpow_of_one_lt (Nat.one_lt_cast.2 two) r)

theorem Pos.series (h : Pos fun s => f s - 1) {N : ℕ+} (two : 2 ≤ (N : ℕ)) : ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ (∀ m, 1 ≤ b ((N : ℕ) ^ m)) ∧
    ∀ s : ℂ, 1 < s.re → LSeriesHasSum (b ·) s ((1 - (N : ℂ) ^ (-s))⁻¹ * f s) := by
  have geo (s : ℂ) (r : 1 < s.re) := hasSum_geometric_of_norm_lt_one (small two (c := 1) (by rw [norm_one]; exact Nat.one_le_cast.2 N.pos) r)
  simp only [one_mul] at geo
  obtain ⟨ι, a, n, one, h⟩ : ∃ (ι : Type) (a : ι → NNReal) (n : ι → ℕ+), (∀ m, ∃ i, a i = 1 ∧ (n i : ℕ) = (N : ℕ) ^ m) ∧
      ∀ s : ℂ, 1 < s.re → HasSum (fun i => (a i : ℂ) * (n i : ℂ) ^ (-s)) ((1 - (N : ℂ) ^ (-s))⁻¹ * f s) := by
    obtain ⟨ι, a, n, h⟩ := (Pos.sum (Pos.cpow N).pow geo).mul h
    refine ⟨ℕ ⊕ ι, Sum.elim 1 a, Sum.elim (N ^ ·) n, fun m => ⟨.inl m, rfl, rfl⟩, fun s r => ?_⟩
    rw [← add_sub_cancel 1 (f s), mul_add, mul_one]
    exact .sum ((geo s r).congr_fun fun m => by simp [← Complex.natCast_cpow_natCast_mul, ← Complex.cpow_nat_mul]) (h s r)
  have e (m : ℕ) (i : (fun i => (n i : ℕ)) ⁻¹' {m}) : (n i : ℕ) = m := i.2
  refine ⟨fun m => ∑' i : (fun i => (n i : ℕ)) ⁻¹' {m}, (a i : ℝ), fun m => by positivity, fun m => ?_, fun s r => ((h s r).tsum_fiberwise fun i => (n i : ℕ)).congr_fun fun m => ?_⟩
  · obtain ⟨i, x, y⟩ := one m
    have := (h 2 (by simp)).summable.comp_injective (i := fun i : (fun i => (n i : ℕ)) ⁻¹' {(N : ℕ) ^ m} => i.1) Subtype.val_injective
    simp only [Function.comp_def, e] at this
    rw [summable_mul_right_iff (by simp), Complex.summable_ofReal] at this
    exact le_trans (by simp [x]) (this.le_tsum ⟨i, y⟩ fun _ _ => by positivity)
  · have : IsEmpty ((fun i => (n i : ℕ)) ⁻¹' {0}) := ⟨fun i => (n i).ne_zero i.2⟩
    rw [LSeries.term_def₀ (by simp)]
    simp only [e, tsum_mul_right, Complex.ofReal_tsum]

theorem pol_add (A B u) : pol (A + B) u = pol A u * pol B u := by simp [pol]
theorem pol_cons (a B u) : pol (a ::ₘ B) u = (1 - u * a) * pol B u := by simp [pol]
@[simp] theorem pol_zero (u) : pol 0 u = 1 := rfl

theorem pol_diff (M) (q : ℕ+) : Differentiable ℂ fun s => pol M ((q : ℂ) ^ (-s : ℂ)) := by
  induction M using Multiset.induction with
  | empty => simp
  | cons a M ih => simp only [pol_cons]; exact (((differentiable_neg.const_cpow (by simp)).mul_const a).const_sub 1).mul ih

theorem pol_le {M : Multiset ℂ} {q : ℕ+} (two : 2 ≤ (q : ℕ)) (h : ∀ c ∈ M, ‖c‖ ≤ q) {σ : ℝ} (one : 1 ≤ σ) (r : 1 - σ ≤ s.re) :
    ‖pol M ((q : ℂ) ^ (-s))‖ ≤ ((q : ℝ) ^ σ) ^ (2 * M.card) := by
  have q2 : (2 : ℝ) ≤ q := mod_cast two
  induction M using Multiset.induction with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.forall_mem_cons] at h
    rw [pol_cons, Multiset.card_cons, mul_add, pow_add, mul_comm]
    refine norm_mul_le_of_le (ih h.2) ((norm_sub_le ..).trans ?_)
    have : ‖(q : ℂ) ^ (-s) * a‖ ≤ (q : ℝ) ^ σ := (norm_mul_le_of_le (Complex.norm_natCast_cpow_of_pos q.pos _).le h.1).trans (by
      rw [← Real.rpow_add_one (by positivity)]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [Complex.neg_re]; linarith))
    have := q2.trans (Real.self_le_rpow_of_one_le (by linarith) one)
    rw [norm_one, mul_one]; nlinarith

theorem exists_series {q : J → ℕ+} (two : ∀ v, 2 ≤ (q v : ℕ)) {M : J → Multiset ℂ} (le : ∀ v, ∀ c ∈ M v, ‖c‖ ≤ q v) {d : ℕ} (card : ∀ v, (M v).card ≤ d)
    {B : Finset J} (pos : ∀ v ∉ B, ∀ m : ℕ, ∃ a : ℝ, 0 ≤ a ∧ ((M v).map (· ^ m)).sum = a) {w} (hw : w ∈ B) (one : 1 ∈ M w)
    (h : ∀ s : ℂ, 1 < s.re → HasProd (fun v => (pol (M v) ((q v : ℂ) ^ (-s)))⁻¹) (f s)) :
    ∃ (b : ℕ → ℝ) (H : ℂ → ℂ), (∀ n, 0 ≤ b n) ∧ (∀ m, 1 ≤ b ((q w : ℕ) ^ m)) ∧ Differentiable ℂ H ∧
      (∀ σ ≥ (1 : ℝ), ∀ s : ℂ, 1 - σ ≤ s.re → ‖H s‖ ≤ (∏ v ∈ B, (q v : ℝ)) ^ ((2 * d : ℕ) * σ)) ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum (b ·) s (H s * f s) := by
  classical
  have lt (v) (s : ℂ) (r : 1 < s.re) := negLogTerm_sum fun c m => small (two v) (le v c m) r
  choose! l hl ex ne using lt
  obtain ⟨b, b0, b1, hb⟩ := Pos.series (f := fun s => (∏ v ∈ B, pol (M v) ((q v : ℂ) ^ (-s))) * f s) (by
    refine Pos.prod (f := fun v s => if v ∈ B then 0 else l v s) (fun v => ?_) fun s r => ?_
    · split_ifs with m
      · exact Pos.const le_rfl
      refine Pos.sum (fun n => ?_) (hl v)
      obtain ⟨a, a0, e⟩ := pos v m (n + 1)
      refine ((Pos.const (a := a / (n + 1)) (by positivity)).mul ((Pos.cpow (q v)).pow (n + 1))).congr fun s _ => ?_
      simp [negLogTerm, mul_pow, Multiset.sum_map_mul_right, e, div_mul_eq_mul_div]
    · refine ((hasProd_subtype_iff_mulIndicator.1 (B.hasProd _)).mul (h s r)).congr_fun fun v => ?_
      by_cases m : v ∈ B <;> simp [m, ex v s r, ne v s r]) (two w)
  obtain ⟨G, sub, e⟩ : ∃ G : J → Multiset ℂ, (∀ v, G v ≤ M v) ∧ ∀ v u, pol (M v) u = (if v = w then 1 - u else 1) * pol (G v) u := by
    obtain ⟨G, e⟩ := Multiset.exists_cons_of_mem one
    refine ⟨Function.update M w G, fun v => ?_, fun v u => ?_⟩ <;> by_cases k : v = w <;> simp [k, e, pol_cons, Multiset.le_cons_self]
  refine ⟨b, fun s => ∏ v ∈ B, pol (G v) ((q v : ℂ) ^ (-s)), b0, b1, .fun_finset_prod fun v _ => pol_diff _ _, fun σ o s r => ?_, fun s r => ?_⟩
  · rw [norm_prod, ← Real.finset_prod_rpow _ _ fun _ _ => by positivity]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => (pol_le (two v) (fun c m => le v c (Multiset.mem_of_le (sub v) m)) o r).trans ?_
    rw [mul_comm _ σ, Real.rpow_mul_natCast (by positivity)]
    exact pow_le_pow_right₀ (Real.one_le_rpow (Nat.one_le_cast.2 (q v).pos) (by linarith)) (Nat.mul_le_mul_left _ ((Multiset.card_le_card (sub v)).trans (card v)))
  · have n := ne w s r
    rw [e, if_pos rfl] at n
    simpa only [e, Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos hw, mul_assoc, inv_mul_cancel_left₀ (left_ne_zero_of_mul n)] using hb s r

end ArtinSoluble.X.A12.InverseRoots₂
