import Mathlib

open Filter Topology
open scoped Classical

namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.VoronoiContinuation

theorem tube {G Y α : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Y] {Φ : G × Y → α} (h : IsLocallyConstant Φ)
    {K : Set G} (hK : IsCompact K) {Y₀ : Set Y} (hY : IsCompact Y₀) {a : α} (off : ∀ x ∉ K, ∀ y, Φ (x, y) = a) :
    ∀ᶠ u in 𝓝 (1 : G), ∀ x, ∀ y ∈ Y₀, Φ (u * x, y) = Φ (x, y) := by
  have key : ∀ᶠ u in 𝓝 (1 : G), ∀ p ∈ K ×ˢ Y₀, Φ (u * p.1, p.2) = Φ p := by
    refine (hK.prod hY).eventually_forall_of_forall_eventually fun p _ => ?_
    have c : Continuous fun z : G × G × Y => (z.1 * z.2.1, z.2.2) := by fun_prop
    filter_upwards [(c.tendsto' (1, p) p (by simp)).eventually (h.eventually_eq p), (continuous_snd.tendsto (1, p)).eventually (h.eventually_eq p)] with z a b
    exact a.trans b.symm
  filter_upwards [key, (continuous_inv.tendsto' (1 : G) 1 inv_one).eventually key] with u k k' x y hy
  by_cases m : x ∈ K
  · exact k (x, y) ⟨m, hy⟩
  by_cases m' : u * x ∈ K
  · simpa using (k' (u * x, y) ⟨m', hy⟩).symm
  · rw [off _ m, off _ m']

theorem const_of_right {G α : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {f : G → α} {U : Set G} (hU : U ∈ 𝓝 1) (h : ∀ u ∈ U, ∀ x, f (x * u) = f x) :
    IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  filter_upwards [((continuous_const_mul x⁻¹).tendsto' x 1 (by simp)).eventually hU] with y hy
  simpa using h _ hy x

open MeasureTheory in
theorem mean_right {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [SFinite μ]
    [μ.IsMulRightInvariant] {k e W : G → ℂ} (hk : Integrable k μ) (he : Integrable e μ) (one : ∫ u, e u ∂μ = 1) (inv : ∀ u, e u ≠ 0 → ∀ x, k (x * u) = k x)
    (c : Continuous W) {C : ℝ} (b : ∀ x, ‖W x‖ ≤ C) : ∫ x, k x * ∫ u, e u * W (x * u) ∂μ ∂μ = ∫ x, k x * W x ∂μ := by
  have i : Integrable (fun p : G × G => k p.1 * e p.2 * W (p.1 * p.2)) (μ.prod μ) :=
    (hk.mul_prod he).mul_bdd (c.comp continuous_mul).aestronglyMeasurable (.of_forall fun p => b _)
  simp only [← integral_const_mul, ← mul_assoc]
  rw [integral_integral_swap i, ← one_mul (∫ x, k x * W x ∂μ), ← one, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun u => ?_)
  by_cases h : e u = 0
  · simp [h]
  · beta_reduce
    rw [← integral_mul_right_eq_self (fun x => k x * W x) u, ← integral_const_mul]
    simp only [inv u h]
    congr 1; funext x; ring

theorem prod_near (m : Multiset ℂ) {δ : ℝ} (d0 : 0 ≤ δ) (d1 : δ ≤ 1) (h : ∀ u ∈ m, ‖u - 1‖ ≤ δ) : ‖m.prod - 1‖ ≤ (2 ^ m.card - 1) * δ := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons u m ih =>
    have a := h u (by simp)
    have b := ih fun w hw => h w (by simp [hw])
    have e : u * m.prod - 1 = (u - 1) * (m.prod - 1) + (u - 1) + (m.prod - 1) := by ring
    have p : ‖u - 1‖ * ‖m.prod - 1‖ ≤ ‖m.prod - 1‖ := mul_le_of_le_one_left (norm_nonneg _) (a.trans d1)
    rw [Multiset.prod_cons, Multiset.card_cons, e, pow_succ]
    refine ((norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans_eq (by rw [norm_mul])) _)).trans ?_
    linarith

theorem factor_near (β : Multiset ℂ) (X : ℂ) {r : ℕ} (hr : β.card ≤ r) {ε : ℝ} (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 2) (h : ∀ z ∈ β, ‖z * X‖ ≤ ε) :
    (β.map (1 - · * X)).prod ≠ 0 ∧ ‖(β.map (1 - · * X)).prod⁻¹ - 1‖ ≤ 2 ^ (r + 1) * ε := by
  have lo (z) (m : z ∈ β) : 1 / 2 ≤ ‖1 - z * X‖ := by have := norm_sub_norm_le (1 : ℂ) (z * X); rw [norm_one] at this; linarith [h z m]
  refine ⟨Multiset.prod_ne_zero fun m => ?_, ?_⟩
  · obtain ⟨z, mz, e⟩ := Multiset.mem_map.1 m
    have := lo z mz
    rw [e, norm_zero] at this; linarith
  rw [← Multiset.prod_map_inv]
  refine (prod_near _ (δ := 2 * ε) (by linarith) (by linarith) fun u m => ?_).trans ?_
  · obtain ⟨z, mz, rfl⟩ := Multiset.mem_map.1 m
    have l := lo z mz
    have n : 1 - z * X ≠ 0 := norm_pos_iff.1 (by linarith)
    rw [show (1 - z * X)⁻¹ - 1 = z * X / (1 - z * X) by field_simp; ring, norm_div, div_le_iff₀ (by linarith)]
    nlinarith [h z mz]
  · rw [Multiset.card_map, pow_succ]
    have : (2 : ℝ) ^ β.card ≤ 2 ^ r := pow_le_pow_right₀ one_le_two hr
    nlinarith

theorem hasProd_off {P : Type} (n : ℕ) (p : ℕ → P → ℂ) (ne : ∀ i v, p i v ≠ 0) {b : P → ℝ} (hb : Summable b) (le : ∀ i v, ‖(p i v)⁻¹ - 1‖ ≤ b v) (T : Finset P) :
    HasProd (fun v => if v ∈ T then 1 else (∏ i ∈ Finset.range n, p i v)⁻¹) ((∏ i ∈ Finset.range n, ∏' v, (p i v)⁻¹) * ∏ v ∈ T, ∏ i ∈ Finset.range n, p i v) := by
  have m (i) : Multipliable fun v => (p i v)⁻¹ := by
    simpa using multipliable_one_add_of_summable (f := fun v => (p i v)⁻¹ - 1) (.of_nonneg_of_le (fun _ => norm_nonneg _) (le i) hb)
  have a := hasProd_prod (s := Finset.range n) fun i _ => (m i).hasProd
  have c : HasProd (fun v => if v ∈ T then ∏ i ∈ Finset.range n, p i v else 1) (∏ v ∈ T, ∏ i ∈ Finset.range n, p i v) := by
    have := hasProd_prod_of_ne_finset_one (L := .unconditional P) (s := T) (f := fun v => if v ∈ T then ∏ i ∈ Finset.range n, p i v else 1) fun v hv => if_neg hv
    rwa [Finset.prod_congr rfl fun v hv => if_pos hv] at this
  refine (a.mul c).congr_fun fun v => ?_
  rw [Finset.prod_inv_distrib]
  split_ifs
  · rw [inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ => ne i v)]
  · rw [mul_one]

theorem norm_sum_sq {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (F : Finset ι) (w : ι → E) (h : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → inner ℂ (w i) (w j) = 0) :
    ‖∑ i ∈ F, w i‖ ^ 2 = ∑ i ∈ F, ‖w i‖ ^ 2 := by
  have : (inner ℂ (∑ i ∈ F, w i) (∑ i ∈ F, w i) : ℂ) = ∑ i ∈ F, inner ℂ (w i) (w i) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum, Finset.sum_eq_single_of_mem i hi fun j hj e => h i hi j hj e.symm]
  simp only [inner_self_eq_norm_sq_to_K] at this
  exact_mod_cast this

theorem fold_le {X A : Type} {p : X → Prop} {ν : X → ℝ} {Y : A → X → X} {t : ℝ} (t0 : 0 ≤ t) {b : A → ℝ} (b0 : ∀ a, 0 ≤ b a) {x : X} (hx : p x) :
    ∀ l : List A, (∀ a ∈ l, ∀ x, p x → p (Y a x) ∧ t * ν (Y a x) ≤ b a * ν x) → p (l.foldr Y x) ∧ t ^ l.length * ν (l.foldr Y x) ≤ (l.map b).prod * ν x
  | [], _ => ⟨hx, by simp⟩
  | a :: l, h => by
    obtain ⟨i1, i2⟩ := fold_le t0 b0 hx l fun a' m => h a' (by simp [m])
    obtain ⟨j1, j2⟩ := h a (by simp) _ i1
    refine ⟨j1, ?_⟩
    rw [List.foldr_cons, List.length_cons, pow_succ, mul_assoc, List.map_cons, List.prod_cons, mul_assoc]
    refine (mul_le_mul_of_nonneg_left j2 (pow_nonneg t0 _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left i2 (b0 a)

theorem cancel {Λ L γ C₁ W b x y z : ℝ} {n : ℕ} (Λ0 : 0 ≤ Λ) (γ0 : 0 < γ) (W0 : 0 ≤ W) (y0 : 0 ≤ y) (h1 : Λ ≤ C₁ * L ^ n)
    (h2 : (L * γ) ^ (2 * n) * x ^ 2 ≤ W * y ^ 2) (h3 : y ≤ b * γ ^ n * z) : (Λ * x) ^ 2 ≤ C₁ ^ 2 * W * b ^ 2 * z ^ 2 := by
  refine le_of_mul_le_mul_left ?_ (pow_pos γ0 (2 * n))
  calc γ ^ (2 * n) * (Λ * x) ^ 2 = γ ^ (2 * n) * x ^ 2 * Λ ^ 2 := by ring
    _ ≤ γ ^ (2 * n) * x ^ 2 * (C₁ * L ^ n) ^ 2 := by gcongr
    _ = C₁ ^ 2 * ((L * γ) ^ (2 * n) * x ^ 2) := by ring
    _ ≤ C₁ ^ 2 * (W * (b * γ ^ n * z) ^ 2) := mul_le_mul_of_nonneg_left (h2.trans (by gcongr)) (sq_nonneg _)
    _ = _ := by ring

theorem prod_le_sq {A : Type} (C : ℝ) (C0 : 0 ≤ C) (w : A → ℝ) (w1 : ∀ a, 1 ≤ w a) : ∀ l : List A, 1 ≤ (l.map w).prod ∧ (l.map fun a => C * w a).prod ≤ C ^ l.length * (l.map w).prod ^ 2
  | [] => by simp
  | a :: l => by
    obtain ⟨i1, i2⟩ := prod_le_sq C C0 w w1 l
    have := w1 a
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    refine ⟨one_le_mul_of_one_le_of_one_le this i1, ?_⟩
    calc C * w a * (l.map fun a => C * w a).prod ≤ C * w a ^ 2 * (C ^ l.length * (l.map w).prod ^ 2) := by
          refine (mul_le_mul_of_nonneg_left i2 (by positivity)).trans ?_
          gcongr; nlinarith
      _ = _ := by ring

theorem order_sum {ι : Type} (F : Finset ι) (J : ι → ℂ → ℂ) (A : ℝ) (h : ∀ i ∈ F, ∃ C ρ : ℝ, ∀ s : ℂ, |s.re| ≤ A → ‖J i s‖ ≤ C * Real.exp ((1 + ‖s‖) ^ ρ)) :
    ∃ C ρ : ℝ, ∀ s : ℂ, |s.re| ≤ A → ‖∑ i ∈ F, J i s‖ ≤ C * Real.exp ((1 + ‖s‖) ^ ρ) := by
  choose! C ρ h using h
  refine ⟨∑ i ∈ F, |C i|, ∑ i ∈ F, |ρ i|, fun s hs => ?_⟩
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i hi => (h i hi s hs).trans (mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _) (abs_nonneg _))
  exact Real.rpow_le_rpow_of_exponent_le (by simp) ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |ρ i|) (fun _ _ => abs_nonneg _) hi))

theorem index_le {Q V : ℝ} {r e a : ℕ} (Q0 : 0 < Q) (h : 1 ≤ V * Q ^ (r * e)) : (Q ^ e) ^ ((a : ℝ) - r / 2) ≤ (Q ^ e) ^ a * √V := by
  have p : 0 < Q ^ e := pow_pos Q0 e
  rw [Real.rpow_sub p, Real.rpow_natCast, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (by positivity)
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul p.le, show (r : ℝ) / 2 * (2 : ℕ) = r by push_cast; ring, Real.rpow_natCast, inv_le_iff_one_le_mul₀ (by positivity), ← pow_mul, mul_comm e]
  exact h

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.VoronoiContinuation
