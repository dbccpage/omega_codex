import Gln.GaussianModel.Arakelov.Spectrum.Points.HardSubspaces.GaussianComparison

noncomputable section
namespace GaussianFoundations.Points.Hardness
open Maass Maass.HardSubspace₂ Maass.HardSubspace₂.Permutations Finset Function MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators
variable {K : Lin} [Tensor K] {α ν I : Type} [Fintype α] [Fintype ν] [Fintype I] [DecidableEq I] (Q : Maass.Partition K α) (X Y : K.Sub Unit)
  {f g c : (ν → ℝ) → α → ℝ} {h : ℕ} [NeZero h] {ψ : ℝ → ℝ}

def chosen (ω : I → Fin h) : Finset I := {i | ω i = 0}

theorem expect_chosen {φ d : Finset I → I → ℝ} (p : ∀ S i, 0 ≤ d S i) (l : ∀ S i, φ (S.erase i) i ≤ φ S i + d S i) :
    (𝔼 ω : I → Fin h, ∑ i, φ (chosen ω) i) / h ≤ 𝔼 ω : I → Fin h, ∑ i ∈ chosen ω, (φ (chosen ω) i + d (chosen ω) i) := by
  conv_rhs => enter [2, ω]; rw [chosen, sum_filter, ← chosen]
  rw [expect_sum_comm, expect_sum_comm, sum_div]; refine sum_le_sum fun i _ => ?_
  have e (g : (I → Fin h) → ℝ) : 𝔼 ω, g ω = 𝔼 ω, 𝔼 j, g (update ω i j) := by
    have : Involutive fun p : (I → Fin h) × Fin h => (update p.1 i p.2, p.1 i) := fun p => by simp
    have := Fintype.expect_bijective _ this.bijective _ (g ·.1) fun _ => rfl
    simpa only [← univ_product_univ, expect_product, Fintype.expect_const] using this.symm
  rw [expect_div]; conv_rhs => rw [e]
  refine expect_le_expect fun ω _ => ?_
  simp only [update_self, Fintype.expect_eq_sum_div_card, sum_ite_eq', Finset.mem_univ, ite_true, Fintype.card_fin]; gcongr
  by_cases z : ω i = 0
  · rw [← z, update_eq_self]; linarith [p (chosen ω) i]
  · convert l _ i; ext j; by_cases n : j = i <;> simp [chosen, n, z]

theorem ordered_sub_le (i : ∀ a, Integrable (f · a) (gauss ν)) (m : Measurable c) {b : (ν → ℝ) → ℝ} (j : Integrable b (gauss ν))
    (l : ∀ x, ∑ a, |f x a| * |grade Q (c x) X a - grade Q (c x) Y a| ≤ b x) : ordered Q X f c - ordered Q Y f c ≤ ∫ x, b x ∂gauss ν := by
  have k X := integrable_ordered Q X i m
  rw [ordered, ordered, ← integral_sub (k X) (k Y)]; refine integral_mono ((k X).sub (k Y)) j fun x => le_trans ?_ (l x)
  simp only [← sum_sub_distrib, ← mul_sub, ← abs_mul]; exact sum_le_sum fun _ _ => le_abs_self _

theorem ordered_sub_le_sq (i : ∀ a, MemLp (f · a) 2 (gauss ν)) (m : Measurable c) {v t : ℝ} (l : ∀ a, ∫ x, f x a ^ 2 ∂gauss ν ≤ v) (p : 0 < t) :
    ordered Q X f c - ordered Q Y f c ≤ t * dist X Y + v / t := by
  have j a (_ : a ∈ Finset.univ) := ((i a).integrable_sq.div_const t).mul_const (rk (Q a))
  refine (ordered_sub_le Q X Y (fun a => (i a).integrable one_le_two) m ((integrable_const (t * dist X Y)).add (integrable_finsetSum _ j)) fun x => ?_).trans ?_
  · grw [Pi.add_apply, ← sum_abs_grade_sub Q (c x), mul_sum, ← sum_add_distrib]; refine sum_le_sum fun a _ => ?_
    grw [← abs_grade_sub_le Q (c := c x) (X := X) (Y := Y), ← add_mul]; gcongr
    rw [← sub_le_iff_le_add', le_div_iff₀ p]; nlinarith [sq_nonneg (|f x a| - t), abs_nonneg (f x a), sq_abs (f x a)]
  rw [integral_add' (integrable_const _) (integrable_finsetSum _ j), integral_finsetSum _ j]
  refine add_le_add (by simp) ((sum_le_sum (g := fun a => v / t * rk (Q a)) fun a _ => ?_).trans (by simp [← mul_sum, Q.sum_rk]))
  have := rk_nonneg (Q a); grw [integral_mul_const, integral_div, l]

structure Centred (ψ : ℝ → ℝ) (ε : ℝ) : Prop where
  memLp : MemLp ψ 2 (gaussianReal 0 1)
  mean : ∫ x, ψ x ∂gaussianReal 0 1 = 0
  le : variance ψ (gaussianReal 0 1) ≤ ε ^ 2

theorem centred_id : Centred id 1 := ⟨memLp_id_gaussianReal 2, by simp, by simp⟩

theorem exists_centred_abs_sub_le {ε : ℝ} (p : 0 < ε) : ∃ B > (0 : ℝ), ∃ ψ, Centred ψ ε ∧ ∀ x, |x - ψ x| ≤ B := by
  have m := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)
  have i (B : ℝ) : MemLp ({x | B < |x|}.indicator id) 2 _ := m.indicator (by measurability)
  have := tendsto_integral_filter_of_dominated_convergence (l := atTop) (f := (0 : ℝ → ℝ)) _ (.of_forall fun B => (i B).integrable_sq.1)
    (.of_forall fun B => .of_forall fun x => by by_cases h : B < |x| <;> simp [h, sq_nonneg]) m.integrable_sq
    (.of_forall fun x => tendsto_const_nhds.congr' ((eventually_ge_atTop |x|).mono fun B l => by simp [l]))
  obtain ⟨B, B0, l⟩ := ((eventually_gt_atTop 0).and (this.eventually_le_const (u := ε ^ 2) (by simp [p]))).exists
  replace i := i B
  have b x : |x - {x | B < |x|}.indicator id x| ≤ B := by by_cases h : B < |x| <;> simp [h] <;> linarith
  generalize {x | B < |x|}.indicator id = φ at i l b
  refine ⟨B + |∫ x, φ x ∂gaussianReal 0 1|, by positivity, fun x => φ x - ∫ x, φ x ∂gaussianReal 0 1, ⟨i.sub (memLp_const _),
    by simp [integral_sub (i.integrable one_le_two)], (variance_sub_const i.aestronglyMeasurable _).trans_le ((variance_le_expectation_sq i.aestronglyMeasurable).trans l)⟩, fun x => ?_⟩
  grw [← sub_add, abs_add_le, b]

variable (π : α → I → I)

def table (S : Finset I) (k : I × I) (a : α) : ℝ := if k.1 ∈ S then if π a k.1 = k.2 then 1 else 0 else 0

theorem table_sq (S a b) : ∑ k, (table π S k a - table π S k b) ^ 2 = 2 * #{i ∈ S | π a i ≠ π b i} := by
  rw [Fintype.sum_prod_type, ← sum_boole, mul_sum, ← Fintype.sum_extend_by_zero S]; refine sum_congr rfl fun i _ => ?_
  by_cases m : i ∈ S; swap; simp [table, m]
  by_cases e : π a i = π b i; simp [table, e]
  norm_num [table, m, e, sub_sq, sum_add_distrib]

def share (ψ : ℝ → ℝ) (S : Finset I) : ℝ := ordered Q X (fun x a => ∑ i ∈ S, ψ (x (i, π a i))) (charge (table π .univ))

theorem share_id (S) : share Q X π id S = ordered Q X (charge (table π S)) (charge (table π .univ)) := by
  rw [share]; congr 1; ext; simp [charge, table, dotProduct, Fintype.sum_prod_type]

theorem share_eq (i : MemLp ψ 2 (gaussianReal 0 1)) (S) : share Q X π ψ S = ∑ i ∈ S, ordered Q X (fun x a => ψ (x (i, π a i))) (charge (table π .univ)) := by
  refine .trans ?_ (integral_finsetSum _ fun _ _ => integrable_ordered Q X (fun a => integrable_comp_eval (i.integrable one_le_two)) (measurable_charge _))
  simp only [share, ordered, sum_mul, sum_comm (t := S)]

theorem Centred.share_le {ε t : ℝ} (H : Centred ψ ε) (p : 0 < t) (S) : share Q X π ψ S - share Q Y π ψ S ≤ t * dist X Y + Fintype.card I * ε ^ 2 / t := by
  have m (k : I × I) : MemLp (fun x => ψ (x k)) 2 (gauss _) := H.memLp.comp_measurePreserving (measurePreserving_eval _ k)
  refine ordered_sub_le_sq Q X Y (fun a => memLp_finsetSum _ fun _ _ => m _) (measurable_charge _) (fun a => ?_) p
  have ind := iIndepFun_pi (μ := fun _ : I × I => gaussianReal 0 1) fun _ => H.memLp.aemeasurable
  rw [← variance_of_integral_eq_zero (memLp_finsetSum _ fun _ _ => m _).aemeasurable, ← sum_fn,
    IndepFun.variance_sum (fun _ _ => m _) fun i _ j _ n => ind.indepFun (by simp [n])]
  · grw [← card_le_univ S, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun i _ => ((measurePreserving_eval _ (i, π a i)).variance_fun_comp H.memLp.aemeasurable).trans_le H.le
  rw [integral_finsetSum _ fun _ _ => (m _).integrable one_le_two]
  exact sum_eq_zero fun _ _ => (integral_comp_eval (μ := fun _ : I × I => gaussianReal 0 1) H.memLp.aestronglyMeasurable).trans H.mean

theorem exists_terms {ε : ℝ} (p : 0 < ε) : ∃ B > (0 : ℝ), ∀ {α I : Type} [Fintype α] [Fintype I] [DecidableEq I] (Q : Maass.Partition K α) (π : α → I → I),
    ∀ r > (0 : ℝ), Fintype.card I = r ^ 2 → ∃ φ : K.Sub Unit → I → ℝ, (∀ X Y i, φ X i ≤ φ Y i + B * dist Y X) ∧
      ∀ X S, |share Q X π id S - ∑ i ∈ S, φ X i| ≤ 2 * ε * r := by
  obtain ⟨B, B0, ψ, H, b⟩ := exists_centred_abs_sub_le p
  have j := (centred_id.memLp.sub H.memLp).integrable one_le_two
  refine ⟨B, B0, fun Q π r r0 e => ⟨fun X i => ordered Q X (fun x a => (id - ψ : ℝ → ℝ) (x (i, π a i))) (charge (table π .univ)), fun X Y i => ?_, fun X S => ?_⟩⟩
  · refine sub_le_iff_le_add'.1 ((ordered_sub_le Q X Y (fun _ => integrable_comp_eval j) (measurable_charge _) (integrable_const (B * dist X Y)) fun x => ?_).trans (by simp [dist_comm]))
    grw [← sum_abs_grade_sub Q (charge (table π .univ) x), mul_sum]; gcongr; exact b _
  suffices |share Q X π ψ S| ≤ 2 * ε * r by
    convert this using 2
    rw [share_eq _ _ _ H.memLp, share_eq _ _ _ centred_id.memLp, ← sum_sub_distrib]; refine sum_congr rfl fun i _ => ?_
    refine (integral_sub (integrable_ordered Q X (fun _ => (memLp_eval _).integrable one_le_two) (measurable_charge _))
      (integrable_ordered Q X (fun _ => integrable_comp_eval j) (measurable_charge _))).symm.trans ?_
    simp [ordered, sub_mul]
  have k X Y := H.share_le Q X Y π (mul_pos p r0) S
  have z : share Q ⊥ π ψ S = 0 := by
    have this c a : grade Q c ⊥ a = 0 := (sum_eq_zero_iff_of_nonneg fun _ _ => grade_nonneg Q).1 ((sum_grade Q c ⊥).trans rk_bot) a (by simp)
    simp [share, ordered, this]
  have a := k X ⊥; have b := k ⊥ X
  rw [dist_comm] at a; grw [z, dist_of_le bot_le, rk_bot, rk_le_one, e, show r ^ 2 * ε ^ 2 / (ε * r) = ε * r by field_simp] at a b
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem exists_retained (h : ℕ) [NeZero h] {c : ℝ} (p : 0 < c) : ∃ γ > (0 : ℝ), ∀ {α I : Type} [Fintype α] [Fintype I] [DecidableEq I] (Q : Maass.Partition K α)
    (π : α → I → I) {r : ℝ} {T : ℕ} {X : ℕ → K.Sub Unit} {Y : Finset I → ℕ → K.Sub Unit}, 0 < r → Fintype.card I = r ^ 2 → T ≤ γ * r →
    (∀ t < T, c * r ≤ meanPeak Q (X t) (table π .univ)) → 𝔼 ω : I → Fin h, ∑ t ∈ range T, dist (X t) (Y (chosen ω) t) ≤ T * (c ^ 2 / 16) →
    (∀ S, ∑ i ∈ S, ∑ t ∈ range T, dist (Y S t) (Y (S.erase i) t) ≤ 2 * T ^ 2) → ∃ S, c / (4 * h) * T * r ≤ ∑ t ∈ range T, meanPeak Q (Y S t) (table π S) := by
  have h1 : (1 : ℝ) ≤ h := mod_cast NeZero.pos h
  obtain ⟨ε, ε0, hε⟩ : ∃ ε > 0, c = 32 * ε * h := ⟨c / (32 * h), by positivity, by field_simp⟩
  obtain ⟨B, B0, terms⟩ := exists_terms (K := K) ε0
  refine ⟨2 * ε / B, by positivity, fun {α I} _ _ _ Q π r T X Y r0 e hT wide near cost => ?_⟩
  obtain ⟨φ, lip, err⟩ := terms Q π r r0 e
  have full S : ∑ t ∈ range T, (11 / 16 * c * r - 4 * r / c * dist (X t) (Y S t)) ≤ ∑ i, ∑ t ∈ range T, φ (Y S t) i := by
    rw [sum_comm]; refine sum_le_sum fun t m => ?_
    have a := centred_id.share_le Q (X t) (Y S t) π (t := 4 * r / c) (by positivity) .univ
    rw [e, show r ^ 2 * 1 ^ 2 / (4 * r / c) = c * r / 4 by field_simp] at a
    have : 32 * ε * 1 * r ≤ c * r := by rw [hε]; gcongr
    linarith [(wide t (Finset.mem_range.1 m)).trans (share_id ..).ge, le_of_abs_le (err (Y S t) .univ)]
  have a := expect_chosen (h := h) (φ := fun S i => ∑ t ∈ range T, φ (Y S t) i) (d := fun S i => B * ∑ t ∈ range T, dist (Y S t) (Y (S.erase i) t))
    (fun _ _ => by positivity) fun S i => by rw [mul_sum, ← sum_add_distrib]; exact sum_le_sum fun _ _ => lip ..
  obtain ⟨ω, -, l⟩ := exists_le_of_le_expect univ_nonempty <| a.trans' <| show 14 * ε * T * r ≤ _ by
    grw [le_div_iff₀ (by positivity), ← expect_le_expect fun ω _ => full (chosen ω)]
    simp only [sum_sub_distrib, expect_sub_distrib, Fintype.expect_const, ← mul_sum, ← mul_expect, sum_const, card_range, nsmul_eq_mul]
    grw [near, hε]; exact le_of_eq (by field_simp; ring)
  refine ⟨chosen ω, ?_⟩
  generalize chosen ω = S at l
  have b : ∑ t ∈ range T, ∑ i ∈ S, φ (Y S t) i ≤ ∑ t ∈ range T, (meanPeak Q (Y S t) (table π S) + 2 * ε * r) := sum_le_sum fun t _ => by
    linarith [neg_le_of_abs_le (err (Y S t) S), (share_id Q (Y S t) π S).trans_le (ordered_le Q _ _ injective_id (measurable_charge _))]
  grw [sum_add_distrib, ← mul_sum, cost, sum_comm, b, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at l
  have : B * T * T ≤ 2 * ε * r * T := by gcongr ?_ * _; grw [hT]; exact le_of_eq (by field_simp)
  rw [show c / (4 * h) = 8 * ε by rw [hε]; field_simp; ring]; linarith

theorem le_meanPeak_table (code : Pairwise fun a b => Fintype.card I ≤ 16 * #{i | π a i ≠ π b i}) (u : α → Bool) {r : ℝ} (r0 : 0 < r) (e : Fintype.card I = r ^ 2) :
    r / 3 * (width (Q.map u) X * meanPos) ≤ 2 * meanPeak Q X (table π .univ) + 2 := by
  have := le_sum_tilt Q (fun (_ : Unit) a => if u a then 1 else 0) X (k := ()) fun _ => rfl
  rw [one_mul, sum_tilt] at this; grw [this]; refine meanPeak_le Q X fun a b => ?_
  obtain rfl | n := eq_or_ne a b; · simp
  have : r ^ 2 ≤ 16 * #{i | π a i ≠ π b i} := e ▸ mod_cast code n
  rw [table_sq, Fintype.sum_unique]; split_ifs <;> linarith [sq_nonneg r]

end GaussianFoundations.Points.Hardness
