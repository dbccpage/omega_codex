import Gln.ArtinConjecture.AllFields.EveryField.Operators.CurvedCycle.Integrand
noncomputable section
open Matrix MeasureTheory NumberField
namespace ArtinAllFields.EF.Op.CurvedCycle.Cv
open ArtinSoluble.L.Op ArtinSoluble.L.Op.Th
variable {k L I D : Type} [Field k] [NumberField k] [Fintype L] [DecidableEq L] [Nontrivial L] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {σ : k →+* ℂ} {δ : D → I → k} (G : Data L σ δ)

structure Dom (a b : L) (c : ℝ) (τ : D → ℝ) (s : L → ℝ) : Prop where
  one : 1 ≤ c
  box : τ ∈ Set.Icc 0 1
  pos : 0 < s a
  lo : ∀ i, s a ≤ s i
  hi : ∀ i, s i ≤ s b

theorem Dom.le {a b : L} {c s} {τ : D → ℝ} (h : Dom a b c τ s) : ∀ j : L ⊕ I ⊕ I, s a ≤ wt a b c s j :=
  Sum.rec h.lo (Sum.rec (fun _ => le_rfl) fun _ => (h.lo b).trans (le_mul_of_one_le_left (h.pos.le.trans (h.lo b)) h.one))

open scoped Classical in
def cut (S : Set (I → k)) (l : L ⊕ I ⊕ I → k) : ℂ := if (fun i => l (.inr (.inr i))) ∈ S then G.ϕ l else 0

open scoped Classical in
theorem cut_ne {S l} : cut G S l ≠ 0 ↔ (fun i => l (.inr (.inr i))) ∈ S ∧ G.ϕ l ≠ 0 := ite_ne_right_iff

theorem mv_low (τ z i) : (mv G τ *ᵥ z) (.inr (.inr i)) = z (.inr (.inr i)) := by
  simp only [mv, sub_mulVec, one_mulVec, sum_mulVec, smul_mulVec]; simp [nu_eq, mulVec, dotProduct]

theorem mv_levi (τ) {z : L ⊕ I ⊕ I → ℂ} (h : ∀ i, z (.inr (.inr i)) = 0) (i) : (mv G τ *ᵥ z) (.inl i) = z (.inl i) := by
  simp only [mv, sub_mulVec, one_mulVec, sum_mulVec, smul_mulVec]; simp [nu_eq, mulVec, dotProduct, h]

theorem norm_mv : ∃ C > 0, ∀ τ ∈ Set.Icc 0 1, ∀ z, ‖mv G τ *ᵥ z‖ ≤ C * ‖z‖ ∧ ‖z‖ ≤ C * ‖mv G τ *ᵥ z‖ := by
  choose C C0 hC using fun d => (nu G d).mulVecLin.toContinuousLinearMap.bound
  have (τ : D → ℝ) (h : ∀ d, |τ d| ≤ 1) (z) : ‖mv G τ *ᵥ z‖ ≤ (1 + ∑ d, C d) * ‖z‖ := by
    simp only [mv, sub_mulVec, one_mulVec, sum_mulVec, smul_mulVec, add_mul, one_mul, Finset.sum_mul]
    refine norm_sub_le_of_le le_rfl (norm_sum_le_of_le _ fun d _ => ?_)
    rw [norm_smul, Complex.norm_real]; exact (mul_le_of_le_one_left (norm_nonneg _) (h d)).trans (hC d z)
  refine ⟨1 + ∑ d, C d, add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun d _ => (C0 d).le), fun τ h z => ?_⟩
  have h (d) : |τ d| ≤ 1 := (abs_of_nonneg (h.1 d)).trans_le (h.2 d)
  exact ⟨this τ h z, by simpa [mv_neg] using this (-τ) (by simpa using h) (mv G τ *ᵥ z)⟩

theorem weight_mul_norm_sq_le_quadraticForm {w : L ⊕ I ⊕ I → ℝ} (h : ∀ j, 0 ≤ w j) (z : L ⊕ I ⊕ I → ℂ) (j) : w j * ‖z j‖ ^ 2 ≤ qf w z :=
  Finset.single_le_sum (fun j _ => mul_nonneg (h j) (sq_nonneg ‖z j‖)) (Finset.mem_univ j)

theorem exists_norm_le_sqrt_qf : ∃ C > 0, ∀ a b c τ s, Dom a b c τ s → ∀ z, √(s a) * ‖z‖ ≤ C * √(qf (wt a b c s) (mv G τ *ᵥ z)) := by
  obtain ⟨C, C0, hC⟩ := norm_mv G
  refine ⟨C, C0, fun a b c τ s h z => ?_⟩
  have p := Real.sqrt_pos.2 h.pos
  grw [(hC τ h.box z).2]; rw [mul_left_comm]; gcongr C * ?_
  rw [← le_div_iff₀' p, pi_norm_le_iff_of_nonneg (by positivity)]
  refine fun j => (le_div_iff₀' p).2 (Real.le_sqrt_of_sq_le (le_trans ?_ (weight_mul_norm_sq_le_quadraticForm (fun j => h.pos.le.trans (h.le j)) _ j)))
  rw [mul_pow, Real.sq_sqrt h.pos.le]; gcongr; exact h.le j

theorem fair_one_sub_singleton (a : L) : IsThetaAdmissible 1 {sub k I {a}} G.ϕ := G.fair _ (by simp) (Set.singleton_ne_univ a)

theorem mem_sub {T : Set L} {l : L ⊕ I ⊕ I → k} : l ∈ sub k I T ↔ (∀ i ∉ T, l (.inl i) = 0) ∧ ∀ i, l (.inr (.inr i)) = 0 := by simp [sub]

theorem exists_major {ε : ℝ} (h : 0 < ε) (m : ℕ) :
    ∃ g : (L → ℝ) → ℝ, Integrable g (orth L) ∧ ∀ s, ∀ X ≥ 0, (∀ i, s i ≤ X) → (1 + X) ^ m * Real.exp (-(ε * X)) ≤ g s := by
  obtain ⟨C, hC⟩ := pow_le_exp h m
  have n : (0 : ℝ) < Fintype.card L := by simp [Fintype.card_pos]
  refine ⟨_, ((Integrable.fintype_prod fun _ : L => exp_neg_integrableOn_Ioi 0 (div_pos (half_pos h) n)).const_mul |C|).mul_const (Real.exp ε), fun s X X0 hs => ?_⟩
  have := hC (1 + X) (by positivity)
  rw [Real.norm_of_nonneg (by positivity)] at this
  rw [show -(ε * X) = -ε * (1 + X) + ε by ring, Real.exp_add, ← mul_assoc, ← Real.exp_sum]
  grw [this]; gcongr
  · exact le_abs_self C
  calc _ = ∑ _i : L, -(ε / 2 / Fintype.card L) * (1 + X) := by simp; field_simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => by rw [neg_mul, neg_mul]; gcongr; linarith [hs i]

variable (hk : Module.finrank ℚ k = 2) (hσ : ¬ ComplexEmbedding.IsReal σ) (S : Set (I → k)) (a b : L)
include hk hσ

theorem exists_gap : ∃ ε > 0, ∀ c τ s, Dom a b c τ s → (0 ∈ S → c = 1) → ∀ l, cut G S l ≠ 0 → 2 * (ε * (c * s b)) ≤ qf (wt a b c s) (mv G τ *ᵥ σ ∘ l) := by
  obtain ⟨T, hT⟩ := exists_supp (fair_one_sub_singleton G a).tame
  choose C C0 hC using fun j => gap hk hσ T (.proj j)
  obtain ⟨ε, e0, he⟩ := Pi.exists_forall_pos_add_lt (x := 0) fun i => inv_pos.2 (C0 i)
  refine ⟨ε ^ 2 / 2, by positivity, fun c τ s h hc l hl => ?_⟩
  rw [cut_ne] at hl
  obtain ⟨j, j0, hw, hz⟩ : ∃ j, l j ≠ 0 ∧ wt a b c s j = c * s b ∧ (mv G τ *ᵥ σ ∘ l) j = σ (l j) := by
    by_cases! z : ∀ i, l (.inr (.inr i)) = 0
    · exact ⟨.inl b, fun e => hl.2 ((G.fair {b}ᶜ (by simp) (by simp)).miss _ rfl _ (by simp [mem_sub, e, z])),
        by simp [wt, hc (by have := hl.1; simp only [z] at this; exact this)], mv_levi G τ (by simp [z]) b⟩
    · exact z.elim fun i hi => ⟨_, hi, rfl, mv_low ..⟩
  have w0 (j : L ⊕ I ⊕ I) := h.pos.le.trans (h.le j)
  calc _ = wt a b c s j * ε ^ 2 := by rw [hw]; ring
    _ ≤ _ := le_trans (by
      rw [hz]; gcongr
      exacts [w0 j, ((zero_add ε).ge.trans (he j).le).trans ((inv_le_iff_one_le_mul₀' (C0 j)).2 (hC j l (hT l hl.2) j0))]) (weight_mul_norm_sq_le_quadraticForm w0 _ j)

theorem bound_const (R : MvPolynomial ((L ⊕ I ⊕ I) ⊕ (L ⊕ I ⊕ I)) ℂ) (n : ℕ) : ∃ ε > 0, ∃ C ≥ 0, ∀ c τ s, Dom a b c τ s → (0 ∈ S → c = 1) →
    ∃ x, HasSum (fun l => cut G S l * R.eval (Sum.elim (σ ∘ l) (star (σ ∘ l))) * Real.exp (-qf (wt a b c s) (mv G τ *ᵥ σ ∘ l))) x ∧
      ‖x‖ ≤ C * min (s a) 1 ^ n * Real.exp (-(ε * (c * s b))) := by
  obtain ⟨ε, e0, he⟩ := exists_gap G hk hσ S a b
  obtain ⟨B, B0, hB⟩ := exists_norm_le_sqrt_qf G
  obtain ⟨d, sw⟩ := summable_weight hk hσ (fair_one_sub_singleton G a).tame
  let T (P : Prop) := {t : ℝ × (D → ℝ) × (L → ℝ) // Dom a b t.1 t.2.1 t.2.2 ∧ (0 ∈ S → t.1 = 1) ∧ (P ↔ 1 ≤ t.2.2 a)}
  have (P) (t : T P) : ∃ A : (L ⊕ I ⊕ I → k) →+ EuclideanSpace ℂ (L ⊕ I ⊕ I), ∀ l, ‖A l‖ ^ 2 = qf (wt a b t.1.1 t.1.2.2) (mv G t.1.2.1 *ᵥ σ ∘ l) := by
    refine ⟨.mk' (fun l => .toLp 2 fun j => √(wt a b t.1.1 t.1.2.2 j) * (mv G t.1.2.1 *ᵥ σ ∘ l) j) fun _ _ => by ext; simp [mulVec_add, mul_add], fun l => ?_⟩
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ => by simp [mul_pow, t.2.1.pos.le.trans (t.2.1.le j)]
  choose A hA using this
  have r0 {P} (t : T P) : 0 < √(min (t.1.2.2 a) 1) := Real.sqrt_pos.2 (lt_min t.2.1.pos one_pos)
  have low {P} (t : T P) (l) : √(min (t.1.2.2 a) 1) * ‖σ ∘ l‖ ≤ B * ‖A P t l‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (A P t l)), hA]; exact le_trans (by gcongr; simp) (hB _ _ _ _ _ t.2.1 _)
  choose C hC using fun P => decay (A := A P) (φ := cut G S) (d := d) (m := fun t => ε * (t.1.1 * t.1.2.2 b)) r0 (fun _ => by simp) (sw.mul_right (B ^ d)) (fun l => by positivity)
    (fun t l hl => by
      refine ⟨?_, hA P t l ▸ he _ _ _ t.2.1 t.2.2.1 l hl⟩
      rw [cut_ne] at hl
      simp only [cut, hl.1, if_true, mul_assoc, ← mul_pow]; gcongr
      rw [le_inv_mul_iff₀' (norm_pos_iff.2 fun h => hl.2 (by rw [show l = 0 from funext fun j => by simpa using congrFun h j, (fair_one_sub_singleton G a).origin]))]
      exact low t l)
    ((em P).imp (fun h t => by simp [t.2.2.2.1 h]) fun hP => by
      obtain ⟨c, c0, r, m, u, hu, h⟩ := (fair_one_sub_singleton G a).kill _ le_rfl (by
        rw [sInf_singleton, Submodule.ne_bot_iff]; exact ⟨Pi.single (.inl a) 1, by simp +contextual [mem_sub], by simp⟩)
      have : NeZero c := ⟨c0⟩
      rw [sInf_singleton] at hu
      have mem (x : Fin m → Fin (c ^ r)) : ∑ i, (x i : ℕ) • u i ∈ sub k I {a} := sum_mem fun i _ => nsmul_mem (hu i).1 _
      refine ⟨_, inferInstance, inferInstance, fun x : Fin m → Fin (c ^ r) => ∑ i, (x i : ℕ) • u i, fun x => ?_, fun l => ?_⟩
      · have hv := mem_sub.1 (neg_mem (mem x))
        beta_reduce; generalize -∑ i, (x i : ℕ) • u i = v at hv
        obtain ⟨E, -, hE⟩ := norm_mv G
        refine ⟨√(∑ _j : L ⊕ I ⊕ I, (E * ‖σ ∘ v‖) ^ 2), Real.sqrt_nonneg _, fun t => ?_⟩
        have p := t.2.1.pos
        rw [← Real.sqrt_mul (by positivity), min_eq_left (le_of_not_ge (mt t.2.2.2.2 hP)), mul_comm, Finset.mul_sum]
        refine Real.le_sqrt_of_sq_le ((hA P t v).trans_le (Finset.sum_le_sum fun j _ => ?_))
        calc _ = t.1.2.2 a * ‖(mv G t.1.2.1 *ᵥ σ ∘ v) j‖ ^ 2 := by
              obtain j | j | j := j
              · by_cases e : j = a
                · rw [e]; rfl
                · rw [mv_levi G _ (by simp [hv.2])]; simp [hv.1 j e]
              · rfl
              · simp [mv_low, hv.2]
          _ ≤ _ := by gcongr; exact (norm_le_pi_norm _ j).trans (hE _ t.2.1.box _).1
      · have z (x) := (mem_sub.1 (mem x)).2
        (classical simp only [cut, Pi.add_apply, z, add_zero])
        split_ifs; exacts [h l, Finset.sum_const_zero])
    (fun j => .mk' (fun l => Sum.elim (σ ∘ l) (star (σ ∘ l)) j) (by cases j <;> simp))
    (fun j => ⟨B, fun t l => le_trans (by gcongr; obtain j | j := j <;> simpa using norm_le_pi_norm (σ ∘ l) j) (low t l)⟩) R (2 * n)
  obtain ⟨M, hM⟩ := Finite.exists_le C
  refine ⟨ε, e0, |M|, abs_nonneg _, fun c τ s h hc => (hC _ ⟨(c, τ, s), h, hc, .rfl⟩).imp fun x hx => ?_⟩
  have := lt_min h.pos one_pos
  simp only [hA, pow_mul, Real.sq_sqrt this.le] at hx
  exact ⟨hx.1, hx.2.trans (by gcongr; exact (hM _).trans (le_abs_self M))⟩

variable {F : ((D ⊕ L) ⊕ Unit → ℝ) → (L ⊕ I ⊕ I → ℂ) → ℂ} (hF : Pol F)
include hF

theorem bound : ∃ g : (L → ℝ) → ℝ, Integrable g (orth L) ∧ ∀ c τ s, Dom a b c τ s → (0 ∈ S → c = 1) →
    ∃ x, HasSum (fun l => cut G S l * F (pt c τ s) (σ ∘ l) * Real.exp (-qf (wt a b c s) (mv G τ *ᵥ σ ∘ l))) x ∧ ‖x‖ ≤ g s / c := by
  refine hF.ind (fun m R => ?_) ?_
  · obtain ⟨ε, e0, C, C0, hC⟩ := bound_const G hk hσ S a b R (∑ i, m i + 1)
    obtain ⟨g, ig, hg⟩ := exists_major (L := L) e0 (∑ i, m i + 1)
    refine ⟨_, ig.const_mul C, fun c τ s h hc => ?_⟩
    obtain ⟨x, hx, le⟩ := hC c τ s h hc
    refine ⟨_, (hx.mul_right (∏ i, (pt c τ s i : ℂ) ^ m i)).congr_fun fun l => by ring, ?_⟩
    have c0 := one_pos.trans_le h.one
    have s0 (i) := h.pos.trans_le (h.lo i)
    have X0 := mul_pos c0 (s0 b)
    have sX (i) : s i ≤ c * s b := (h.hi i).trans (le_mul_of_one_le_left (s0 b).le h.one)
    have r0 := lt_min h.pos one_pos
    have r1 := min_le_right (s a) 1
    have rc : min (s a) 1 * c ≤ 1 + c * s b := by nlinarith [min_le_left (s a) 1, h.lo b]
    generalize min (s a) 1 = r at *
    have this (i) : r * ‖pt c τ s i‖ ≤ 1 + c * s b := by
      obtain (i | i) | i := i <;> simp only [pt, Sum.elim_inl, Sum.elim_inr]
      · rw [Real.norm_of_nonneg (h.box.1 i)]; nlinarith [show τ i ≤ 1 from h.box.2 i]
      · rw [Real.norm_of_nonneg (s0 i).le]; nlinarith [sX i, s0 i]
      · rwa [Real.norm_of_nonneg c0.le]
    simp only [le_div_iff₀ c0, norm_mul, norm_prod, norm_pow, Complex.norm_real]
    grw [le, ← hg s _ X0.le sX]
    simp only [pow_succ, ← Finset.prod_pow_eq_pow_sum]
    calc _ = C * ((∏ i, (r * ‖pt c τ s i‖) ^ m i) * (r * c) * Real.exp (-(ε * (c * s b)))) := by simp only [mul_pow, Finset.prod_mul_distrib]; ring
      _ ≤ _ := by gcongr C * ((∏ i, ?_ ^ _) * ?_ * _) with i; exact this i
  · rintro F F' ⟨g, i, hg⟩ ⟨g', i', hg'⟩
    refine ⟨_, i.add i', fun c τ s h hc => ?_⟩
    obtain ⟨x, hx, le⟩ := hg c τ s h hc
    obtain ⟨y, hy, le'⟩ := hg' c τ s h hc
    exact ⟨_, (hx.add hy).congr_fun fun l => by ring, (norm_add_le_of_le le le').trans_eq (add_div ..).symm⟩

theorem dominated {c s} (h : Dom a b c (0 : D → ℝ) s) : ∃ w : (L ⊕ I ⊕ I → k) → ℝ, Summable w ∧ ∀ l, ∀ τ ∈ Set.Icc 0 1,
    ‖cut G S l * F (pt c τ s) (σ ∘ l) * Real.exp (-qf (wt a b c s) (mv G τ *ᵥ σ ∘ l))‖ ≤ w l := by
  refine hF.ind (fun m R => ?_) ?_
  · obtain ⟨B, B0, hB⟩ := exists_norm_le_sqrt_qf G
    obtain ⟨_, -, _, -, hC⟩ := bound_const G hk hσ S a b R 0
    have n : (0 : ℝ) < Fintype.card (L ⊕ I ⊕ I) := Nat.cast_pos.2 Fintype.card_pos
    have p := h.pos
    obtain ⟨x, hx, -⟩ := hC 1 0 (fun _ => s a / B ^ 2 / Fintype.card (L ⊕ I ⊕ I)) ⟨le_rfl, h.box, by positivity, fun _ => le_rfl, fun _ => le_rfl⟩ fun _ => rfl
    refine ⟨_, hx.summable.norm.mul_right (∏ i, ‖pt c 1 s i‖ ^ m i), fun l τ hτ => ?_⟩
    rw [← mul_assoc, mul_right_comm]
    simp only [norm_mul, norm_prod, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr _ * Real.exp (-?_) * ∏ i, ?_ ^ _ with i
    · have (x : ℝ) : wt (I := I) a b 1 (fun _ => x) = fun _ => x := by ext (j | j | j) <;> simp [wt]
      rw [this, show mv G 0 = 1 by simp [mv], one_mulVec]
      have := pow_le_pow_left₀ (by positivity) (hB a b c τ s {h with box := hτ} (σ ∘ l)) 2
      rw [mul_pow, mul_pow, Real.sq_sqrt p.le, Real.sq_sqrt (show 0 ≤ qf _ _ from Finset.sum_nonneg fun j _ => mul_nonneg (p.le.trans (h.le j)) (sq_nonneg _)), ← div_le_iff₀' (by positivity)] at this
      calc _ ≤ ∑ _j : L ⊕ I ⊕ I, s a / B ^ 2 / Fintype.card (L ⊕ I ⊕ I) * ‖σ ∘ l‖ ^ 2 := by unfold qf; gcongr; exact norm_le_pi_norm ..
        _ ≤ _ := le_of_eq_of_le (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp) this
    · obtain (i | i) | i := i
      exacts [abs_le_abs_of_nonneg (hτ.1 i) (hτ.2 i), le_rfl, le_rfl]
  · rintro F F' ⟨g, i, hg⟩ ⟨g', i', hg'⟩
    exact ⟨_, i.add i', fun l τ hτ => by rw [mul_add, add_mul]; exact norm_add_le_of_le (hg l τ hτ) (hg' l τ hτ)⟩

end ArtinAllFields.EF.Op.CurvedCycle.Cv
