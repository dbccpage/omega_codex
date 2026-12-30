import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.AlmostPeriodic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Nil
open Filter Topology Module Siegel ComplexConjugate MeasureTheory
open scoped BigOperators TensorProduct

section general
variable {M I Γ : Type*} [AddCommGroup M]

theorem le_of_forall_pow_le {x C : ℝ} (hC : 0 ≤ C) (k : ℕ) (h : ∀ n : ℕ, x ^ n ≤ (n + 1) ^ k * C ^ n) : x ≤ C := by
  by_contra! hx
  have h0 := hC.trans_lt hx
  have := (tendsto_pow_const_mul_const_pow_of_lt_one k (div_nonneg hC h0.le) ((div_lt_one h0).2 hx)).const_mul (2 ^ k)
  obtain ⟨n, hn, h1⟩ := ((this.eventually_lt_const (u := 1) (by simp)).and (eventually_ge_atTop 1)).exists
  rw [← mul_assoc, ← mul_pow, div_pow, ← mul_div_assoc, div_lt_one (by positivity), two_mul] at hn
  exact hn.not_ge ((h n).trans (by gcongr; exact_mod_cast h1))

theorem addChar_sum (z : AddChar M ℂ) (s : Finset I) (m : I → M) : z (∑ i ∈ s, m i) = ∏ i ∈ s, z (m i) := by
  induction s using Finset.cons_induction <;> simp [*, AddChar.map_add_eq_mul]

theorem norm_twist_le [Fintype I] [DecidableEq M] (a : I → ℂ) (d : I → M) (z : AddChar M ℂ) (hz : ∀ m, ‖z m‖ = 1)
    {C : ℝ} (h : ∀ n m, ‖∑ f : Fin n → I with ∑ k, d (f k) = m, ∏ k, a (f k)‖ ≤ C ^ n) :
    ‖∑ i, z (d i) * a i‖ ≤ C := by
  classical
  have hC : 0 ≤ C := pow_one C ▸ (norm_nonneg _).trans (h 1 0)
  refine le_of_forall_pow_le hC (Fintype.card I) fun n => ?_
  let T := Finset.univ.image fun c : I → Fin (n + 1) => ∑ i, (c i).1 • d i
  have hT (f : Fin n → I) : ∑ k, d (f k) ∈ T := Finset.mem_image.2
    ⟨fun i => ⟨Finset.card {k | f k = i}, Nat.lt_succ_of_le (card_finset_fin_le _)⟩, Finset.mem_univ _, by
      simpa using Finset.sum_fiberwise' Finset.univ f d⟩
  rw [← norm_pow, Fintype.sum_pow, ← Finset.sum_fiberwise_of_maps_to fun f _ => hT f]
  refine (norm_sum_le_of_le (n := fun _ => C ^ n) _ fun m _ => ?_).trans ?_
  · rw [Finset.sum_congr rfl (g := fun f => z m * ∏ k, a (f k)) fun f hf => by
      rw [Finset.prod_mul_distrib, ← addChar_sum, (Finset.mem_filter.1 hf).2], ← Finset.mul_sum, norm_mul, hz, one_mul]
    exact h n m
  · rw [Finset.sum_const, nsmul_eq_mul]
    gcongr
    have : T.card ≤ (n + 1) ^ Fintype.card I := Finset.card_image_le.trans (by simp)
    exact_mod_cast this

theorem IsUniformLimit.exists_approx {R : (Γ → ℂ) → (Γ → ℂ) → Prop} {F : Γ → ℂ}
    (h : IsUniformLimit (fun F => ∃ G, R F G) F)
    (hR : ∀ F G F' G' C, R F G → R F' G' → (∀ y, ‖F y - F' y‖ ≤ C) → ∀ y, ‖G y - G' y‖ ≤ C) :
    ∃ G : Γ → ℂ, ∀ ε > 0, ∃ F' G', R F' G' ∧ (∀ y, ‖F y - F' y‖ ≤ ε) ∧ ∀ y, ‖G y - G' y‖ ≤ ε := by
  choose F' hF' hd using fun n : ℕ => h (1 / (n + 1)) Nat.one_div_pos_of_nat
  choose G' hG' using hF'
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have key (m n : ℕ) := hR _ _ _ _ (1 / (n + 1) + 1 / (m + 1)) (hG' m) (hG' n) fun y => by
    simpa using norm_sub_le_of_le (hd n y) (hd m y)
  have (y : _) : CauchySeq (G' · y) := cauchySeq_of_le_tendsto_0' (fun n : ℕ => 1 / (n + 1) + 1 / (n + 1))
    (fun n m hnm => (dist_eq_norm _ _).trans_le ((key n m y).trans (by gcongr))) (by simpa using h0.add h0)
  choose G hG using fun y => cauchySeq_tendsto_of_complete (this y)
  refine ⟨G, fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := (h0.eventually_le_const hε).exists
  exact ⟨_, _, hG' n, fun y => (hd n y).trans hn, fun y =>
    (le_of_tendsto_of_tendsto' ((hG y).sub_const _).norm (h0.const_add _) (key · n y)).trans (by rwa [add_zero])⟩

end general

variable {p : ℕ} [Fact p.Prime] {U V W X Y I : Type*} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]
  [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [NormedAddCommGroup W] [NormedSpace ℚ_[p] W]
  {ω η : Curvature p U} {F G : U → ℂ} {Λ : Submodule ℚ (Dual ℚ_[p] U)} {F' G' : U → ℂ} {C : ℝ}

theorem IsNilsequence.isComponent (hF : IsNilsequence ω F) : IsComponent ω F F :=
  ⟨hF, fun _ _ => by simpa using hasMean_const (0 : ℂ)⟩

theorem IsNilsequence.isComponent_of_ne (hF : IsNilsequence ω F) (h : η ≠ ω) : IsComponent η F fun _ => 0 :=
  ⟨isNilsequence_zero _, fun _ hK => by simpa using (hF.mul hK.star).hasMean_zero (mt add_neg_eq_zero.1 h.symm)⟩

theorem IsComponent.add (h : IsComponent ω F G) (h' : IsComponent ω F' G') :
    IsComponent ω (fun y => F y + F' y) fun y => G y + G' y :=
  ⟨h.1.add h'.1, fun K hK => ((h.2 K hK).add (h'.2 K hK)).congr (fun _ => by ring) (add_zero _)⟩

theorem IsComponent.sub (h : IsComponent ω F G) (h' : IsComponent ω F' G') :
    IsComponent ω (fun y => F y - F' y) fun y => G y - G' y :=
  ⟨h.1.sub h'.1, fun K hK => ((h.2 K hK).sub (h'.2 K hK)).congr (fun _ => by ring) (sub_zero _)⟩

theorem IsComponent.sum {s : Finset I} {F G : I → U → ℂ} (h : ∀ i ∈ s, IsComponent ω (F i) (G i)) :
    IsComponent ω (fun y => ∑ i ∈ s, F i y) fun y => ∑ i ∈ s, G i y :=
  ⟨.sum fun i hi => (h i hi).1, fun K hK => (HasMean.sum fun i hi => (h i hi).2 K hK).congr
    (fun _ => by rw [← Finset.sum_mul, Finset.sum_sub_distrib]) Finset.sum_const_zero⟩

theorem isComponent_sum [DecidableEq (Curvature p U)] {d : I → Curvature p U} {G : I → U → ℂ}
    (h : ∀ i, IsNilsequence (d i) (G i)) (s : Finset I) (ω : Curvature p U) :
    IsComponent ω (fun y => ∑ i ∈ s, G i y) fun y => ∑ i ∈ s with d i = ω, G i y := by
  simp only [Finset.sum_filter]
  refine .sum fun i _ => ?_
  split_ifs with hi
  exacts [hi ▸ (h i).isComponent, (h i).isComponent_of_ne (Ne.symm hi)]

theorem IsComponent.of_tendsto (h : IsComponent ω F G) (hb : Bounded fun y => F' y - F y)
    (ht : Tendsto (fun y => F' y - F y) (conull U) (𝓝 0)) : IsComponent ω F' G :=
  ⟨h.1, fun K hK => ((h.2 K hK).add ((hK.bounded.star.mul hb).hasMean_zero (hK.bounded.star.mul_tendsto ht))).congr
    (fun _ => by ring) (add_zero _)⟩

theorem IsComponent.norm_le (h : IsComponent ω F G) (hC : ∀ y, ‖F y‖ ≤ C) (y : U) : ‖G y‖ ≤ C := by
  have hS := h.1.bounded.le_supNorm
  have h0 := (norm_nonneg _).trans (hC 0)
  have key (z) : ‖G z‖ ^ 2 ≤ C * supNorm G := le_of_forall_pos_le_add fun ε hε => by
    have hG := h.1.mul_star h.1
    obtain ⟨K, hK, hz⟩ := hG.exists_kernel_at hG.hasBase z hε
    have := (((hK.nil.zero_mul hG).hasMean.add (h.2 _ ((hK.nil.map Complex.continuous_conj).zero_mul h.1))).congr
      (g := fun y => F y * conj (G y) * K y) (fun y => by simp only [map_mul, Complex.conj_conj]; ring)
      (add_zero _)).norm_le (hK.hasMean.const_mul (C * supNorm G)) fun y =>
        norm_mul_le_of_le (norm_mul_le_of_le (hC y) (by simpa using hS y)) le_rfl
    rw [norm_mul, Complex.norm_conj] at hz
    linarith
  have := supNorm_nonneg G
  have : supNorm G ≤ (C + supNorm G) / 2 := supNorm_le fun z =>
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by linarith [key z, sq_nonneg (C - supNorm G)])
  linarith [hS y]

theorem IsComponent.norm_le_of_eventually (h : IsComponent ω F G) (hb : Bounded F)
    (hC : ∀ᶠ y in conull U, ‖F y‖ ≤ C) (y : U) : ‖G y‖ ≤ C := by
  have h0 : 0 ≤ C := hC.exists.elim fun _ => (norm_nonneg _).trans
  have (y : _) : ‖if ‖F y‖ ≤ C then F y else 0‖ ≤ C := by split_ifs <;> simp [*]
  exact (h.of_tendsto (.sub ⟨C, this⟩ hb)
    (tendsto_nhds_of_eventually_eq (hC.mono fun y hy => by simp [hy]))).norm_le this y

theorem IsComponent.eq (h : IsComponent ω F G) : component ω F = G := funext fun y => by
  have he : ∃ G, IsComponent ω F G := ⟨G, h⟩
  simpa [component, he, sub_eq_zero] using (he.choose_spec.sub h).norm_le (C := 0) (by simp) y

theorem isComponent_of_approx
    (h : ∀ ε > 0, ∃ F' G', IsComponent ω F' G' ∧ (∀ y, ‖F y - F' y‖ ≤ ε) ∧ ∀ y, ‖G y - G' y‖ ≤ ε) :
    IsComponent ω F G := by
  refine ⟨IsUniformLimit.isNilsequence fun ε hε => ?_, fun K hK => IsUniformLimit.hasMean_const fun ε hε => ?_⟩
  · obtain ⟨_, G', hG', -, hd⟩ := h ε hε
    exact ⟨G', hG'.1, hd⟩
  obtain ⟨C, hC, hb⟩ := hK.bounded.star.exists_pos
  obtain ⟨F', G', hG', h₁, h₂⟩ := h (ε / C / 2) (by positivity)
  refine ⟨_, hG'.2 K hK, fun y => ?_⟩
  rw [← sub_mul, sub_sub_sub_comm]
  exact (norm_mul_le_of_le (norm_sub_le_of_le (h₁ y) (h₂ y)) (hb y)).trans_eq
    (by rw [add_halves, div_mul_cancel₀ _ hC.ne'])

theorem isNilsequence_component (ω : Curvature p U) (F : U → ℂ) : IsNilsequence ω (component ω F) := by
  unfold component
  split_ifs with h
  exacts [h.choose_spec.1, isNilsequence_zero ω]

theorem norm_component_le (h : ∀ y, ‖F y‖ ≤ C) (ω : Curvature p U) (y : U) : ‖component ω F y‖ ≤ C := by
  unfold component
  split_ifs with he
  exacts [he.choose_spec.norm_le h y, by simpa using (norm_nonneg _).trans (h 0)]

theorem IsNilsequence.component_self (hF : IsNilsequence ω F) : component ω F = F := hF.isComponent.eq

theorem IsNilsequence.component_of_ne (hF : IsNilsequence ω F) (h : η ≠ ω) : component η F = 0 :=
  (hF.isComponent_of_ne h).eq

theorem IsNilsequence.unique (hF : IsNilsequence ω F) (hF' : IsNilsequence η F) (h : F ≠ 0) : ω = η :=
  by_contra fun hne => h (hF.component_self.symm.trans (hF'.component_of_ne hne))

theorem norm_twist_nilsequence_le [Fintype I] {d : I → Curvature p U} {G : I → U → ℂ}
    (h : ∀ i, IsNilsequence (d i) (G i)) (hC : ∀ᶠ y in conull U, ‖∑ i, G i y‖ ≤ C) (z : AddChar (Curvature p U) ℂ)
    (hz : ∀ ω, ‖z ω‖ = 1) (y : U) : ‖∑ i, z (d i) * G i y‖ ≤ C := by
  classical
  refine norm_twist_le _ d z hz fun n ω => ?_
  have hp (f : Fin n → I) := IsNilsequence.prod (s := .univ) fun k _ => h (f k)
  refine (isComponent_sum hp .univ ω).norm_le_of_eventually (.sum fun f _ => (hp f).bounded) (hC.mono fun y hy => ?_) y
  rw [← Fintype.sum_pow (G · y), norm_pow]
  gcongr

theorem isNilSum_sum {d : I → Curvature p U} {G : I → U → ℂ} (h : ∀ i, IsNilsequence (d i) (G i)) (s : Finset I)
    (hF : ∀ y, F y = ∑ i ∈ s, G i y) : IsNilSum p F := by
  classical
  exact ⟨s.image d, _, fun ω => (isComponent_sum h s ω).1, fun y =>
    (hF y).trans (Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem d) _).symm⟩

theorem IsNilSum.bounded : IsNilSum p F → Bounded F :=
  fun ⟨_, _, h, hF⟩ => funext hF ▸ .sum fun ω _ => (h ω).bounded

theorem IsNilsequence.isNil (hF : IsNilsequence ω F) : IsNil p F :=
  IsUniformLimit.of (isNilSum_sum (fun _ : Unit => hF) .univ (by simp))

theorem IsUniformLimit.isNil (h : IsUniformLimit (IsNil p) F) : IsNil p F := h.bind fun _ => id

theorem IsNil.bounded (hF : IsNil p F) : Bounded F := IsUniformLimit.bounded hF fun _ => IsNilSum.bounded

theorem IsNil.add (hF : IsNil p F) (hG : IsNil p G) : IsNil p fun y => F y + G y :=
  IsUniformLimit.add hF hG fun _ _ ⟨s, A, hA, h₁⟩ ⟨t, B, hB, h₂⟩ =>
    isNilSum_sum (d := Sum.elim id id) (G := Sum.elim A B) (Sum.forall.2 ⟨hA, hB⟩) (s.disjSum t) (by simp [h₁, h₂])

theorem IsNil.mul (hF : IsNil p F) (hG : IsNil p G) : IsNil p fun y => F y * G y :=
  IsUniformLimit.mul hF hG (fun _ => IsNilSum.bounded) fun _ _ ⟨s, _, hA, h₁⟩ ⟨t, _, hB, h₂⟩ =>
    isNilSum_sum (fun i : _ × _ => (hA i.1).mul (hB i.2)) (s ×ˢ t)
      (by simp [h₁, h₂, Finset.sum_product, Finset.sum_mul_sum])

theorem IsNil.star (hF : IsNil p F) : IsNil p fun y => conj (F y) :=
  IsUniformLimit.star hF fun _ ⟨s, _, hA, h⟩ => isNilSum_sum (fun ω => (hA ω).star) s (by simp [h])

theorem IsNil.map (hF : IsNil p F) {φ : ℂ → ℂ} (hφ : Continuous φ) : IsNil p fun y => φ (F y) :=
  (hF.bounded.isUniformLimit_map hF hF.star (fun c => (isNilsequence_const c).isNil) (fun _ _ => IsNil.add)
    (fun _ _ => IsNil.mul) hφ).isNil

theorem IsNil.sub (hF : IsNil p F) (hG : IsNil p G) : IsNil p fun y => F y - G y := hF.add (hG.map continuous_neg)

theorem IsNil.sum {s : Finset I} {F : I → U → ℂ} (h : ∀ i ∈ s, IsNil p (F i)) : IsNil p fun y => ∑ i ∈ s, F i y := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ _ (fun _ _ => IsNil.add) (isNilsequence_const 0).isNil h

theorem IsNil.comp (hF : IsNil p F) (f : V →ₗ[ℚ_[p]] U) : IsNil p fun y => F (f y) :=
  IsUniformLimit.comp hF f fun _ ⟨s, _, hA, h⟩ => isNilSum_sum (fun ω => (hA ω).comp f) s fun _ => h _

theorem IsNil.translate (hF : IsNil p F) (a : U) : IsNil p fun y => F (y + a) :=
  IsUniformLimit.comp hF _ fun _ ⟨s, _, hA, h⟩ => ⟨s, _, fun ω => (hA ω).translate a, fun _ => h _⟩

theorem IsNil.isComponent (hF : IsNil p F) (ω : Curvature p U) : IsComponent ω F (component ω F) := by
  classical
  obtain ⟨G, hG⟩ := IsUniformLimit.exists_approx (R := IsComponent ω)
    (IsUniformLimit.mono hF fun _ ⟨s, _, hA, h⟩ => funext h ▸ ⟨_, isComponent_sum hA s ω⟩)
    fun _ _ _ _ _ h h' => (h.sub h').norm_le
  have := isComponent_of_approx hG
  rwa [this.eq]

theorem IsNil.eq_zero_of_tendsto (hF : IsNil p F) (h : Tendsto F (conull U) (𝓝 0)) (y : U) : F y = 0 :=
  eq_of_forall_dist_le fun ε hε => by
    obtain ⟨G, ⟨s, A, hA, hG⟩, hd⟩ := hF (ε / 3) (by positivity)
    simp only [← Finset.sum_coe_sort s] at hG
    have := norm_twist_nilsequence_le (C := ε / 3 + ε / 3) (fun ω : s => hA ω)
      ((Metric.tendsto_nhds.1 h (ε / 3) (by positivity)).mono fun x hx => by
        rw [dist_zero_right] at hx
        simpa only [← hG, sub_sub_cancel] using norm_sub_le_of_le hx.le (hd x)) 1 (by simp) y
    simp only [AddChar.one_apply, one_mul, ← hG] at this
    simpa [add_thirds] using norm_add_le_of_le this (hd y)

theorem IsNil.eq_of_tendsto (hF : IsNil p F) (hG : IsNil p G) (h : Tendsto (fun y => F y - G y) (conull U) (𝓝 0)) :
    F = G := funext fun y => sub_eq_zero.1 ((hF.sub hG).eq_zero_of_tendsto h y)

theorem IsNil.mem_of_tendsto (hG : IsNil p G) (ht : Tendsto (fun y => F y - G y) (conull U) (𝓝 0)) {s : Set ℂ}
    (hs : IsClosed s) (h : ∀ᶠ y in conull U, F y ∈ s) (y : U) : G y ∈ s := by
  have hφ : Continuous fun w : ℂ => (Metric.infDist w s : ℂ) := by fun_prop
  rw [hs.mem_iff_infDist_zero (h.exists.elim fun _ h => ⟨_, h⟩), ← Complex.ofReal_eq_zero]
  refine (hG.map hφ).eq_zero_of_tendsto ?_ y
  rw [← neg_zero]
  exact (hG.bounded.tendsto_map_sub hφ ht).neg.congr' (h.mono fun x hx => by simp [Metric.infDist_zero_of_mem hx])

theorem IsNil.mem_of_eventually (hF : IsNil p F) {s : Set ℂ} (hs : IsClosed s)
    (h : ∀ᶠ y in conull U, F y ∈ s) (y : U) : F y ∈ s := hF.mem_of_tendsto (by simp) hs h y

theorem IsNil.eq_of_component (hF : IsNil p F) (hG : IsNil p G)
    (h : ∀ ω : Curvature p U, component ω F = component ω G) : F = G := by
  have hD := hF.sub hG
  have h₁ : IsUniformLimit (fun K => HasMean (fun y => (F y - G y) * K y) 0) fun y => conj (F y - G y) :=
    IsUniformLimit.star hD fun _ ⟨s, A, hA, hK⟩ => by
      simpa [h, hK, Finset.mul_sum] using
        HasMean.sum (s := s) fun ω _ => ((hF.isComponent ω).sub (hG.isComponent ω)).2 _ (hA ω)
  have h₂ : HasMean (fun y => ‖(F y - G y) * (F y - G y)‖) 0 :=
    ((h₁.bounded_mul (Q := (HasMean · 0)) hD.bounded fun _ => id).hasMean_const.map Complex.reCLM).congr
      (fun y => by rw [Complex.mul_conj, norm_mul, Complex.norm_mul_self_eq_normSq]; rfl) rfl
  exact funext fun y => sub_eq_zero.1 (mul_self_eq_zero.1 ((hD.mul hD).eq_zero_of_tendsto h₂.tendsto_conull y))

theorem IsNil.exists_near_of_idempotent (hF : IsNil p F) (h : ∀ y, F y = 0 ∨ F y = 1) :
    ∃ G, IsNilsequence (0 : Curvature p U) G ∧ ∀ y, ‖G y - F y‖ ≤ 1 / 3 := by
  classical
  obtain ⟨G, ⟨s, A, hA, hG⟩, hd⟩ := hF (1 / 10) (by norm_num)
  simp only [← Finset.sum_coe_sort s, norm_sub_rev (F _)] at hG hd
  have hsq (y) (w : ℂ) : ∃ r, |r - 1| ≤ ‖w - F y‖ ∧ ‖w * w - w‖ = ‖w - F y‖ * r := by
    obtain hy | hy := h y <;> rw [hy]
    · exact ⟨‖w - 1‖, by simpa using abs_norm_sub_norm_le (w - 1) (-1), by simp [← mul_sub_one]⟩
    · exact ⟨‖w‖, by simpa using abs_norm_sub_norm_le w 1, by simp [← sub_one_mul]⟩
  let z (φ : Curvature p U →ₗ[ℚ] ℝ) : AddChar (Curvature p U) ℂ :=
    ⟨fun ω => Complex.exp (φ ω * .I), by simp, by simp [add_mul, Complex.exp_add]⟩
  have hz (φ ω) : z φ ω = Complex.exp (φ ω * .I) := rfl
  have hz1 (φ ω) : ‖z φ ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  let T (φ) (y : U) := ∑ ω : s, z φ ω * A ω y
  have h₁ (φ y) : ‖T φ y * T φ y - T φ y‖ ≤ 1 / 5 := by
    have := norm_twist_nilsequence_le (I := s × s ⊕ s) (C := 1 / 5) (d := Sum.elim (fun i => i.1.1 + i.2.1) (·.1))
      (G := Sum.elim (fun i y => A i.1 y * A i.2 y) fun i y => -1 * A i y)
      (Sum.forall.2 ⟨fun _ => (hA _).mul (hA _), fun _ => (hA _).const_mul _⟩) ?_ (z φ) (hz1 φ) y
    · simpa only [T, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, Finset.sum_mul_sum,
        AddChar.map_add_eq_mul, mul_mul_mul_comm (z φ _) (z φ _), neg_one_mul, mul_neg, Finset.sum_neg_distrib,
        ← sub_eq_add_neg] using this
    refine .of_forall fun y => ?_
    obtain ⟨r, hr, he⟩ := hsq y (G y)
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, ← Finset.sum_mul_sum,
      neg_one_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg, ← hG, he]
    nlinarith [hd y, (abs_le.1 hr).2, norm_nonneg (G y - F y)]
  have h₂ (y φ) : ‖T φ y - F y‖ ≤ 1 / 3 := by
    by_contra! hlt
    have hc : Continuous fun t : ℝ => ‖T (t • φ) y - F y‖ := by
      simp only [T, hz, LinearMap.smul_apply]; fun_prop
    obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hc <| show 1 / 3 ∈ _ from ⟨by
      simp only [T, hz, zero_smul, LinearMap.zero_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, ← hG]
      linarith [hd y], by simpa only [one_smul] using hlt.le⟩
    obtain ⟨r, hr, he⟩ := hsq y (T (t • φ) y)
    dsimp only at ht
    rw [ht] at hr he
    linarith [h₁ (t • φ) y, (abs_le.1 hr).1]
  have h₃ (ω) : HasMean (z · ω) (if ω = 0 then 1 else 0) := by
    split_ifs with hω
    · simpa [hω] using hasMean_const (1 : ℂ)
    obtain ⟨δ, hδ⟩ := Projective.exists_dual_eq_one ℚ hω
    exact hasMean_of_map_add (hz1 · ω) (a := δ.smulRight Real.pi) (c := -1) (by norm_num) fun φ => by
      simp [hz, hδ, add_mul, Complex.exp_add]
  refine ⟨_, (isComponent_sum (fun ω : s => hA ω) .univ 0).1, fun y => ?_⟩
  refine HasMean.norm_le (.sub ?_ (hasMean_const _)) (hasMean_const _) (h₂ y)
  exact (HasMean.sum (s := .univ) fun (ω : s) _ => (h₃ ω).const_mul (A ω y)).congr (fun _ => by simp only [T, mul_comm])
    (by simp only [Finset.sum_filter, mul_ite, mul_one, mul_zero])

theorem IsNil.eq_of_idempotent (hF : IsNil p F) (h : ∀ y, F y = 0 ∨ F y = 1) (y : U) : F y = F 0 := by
  obtain ⟨G, hG, hd⟩ := hF.exists_near_of_idempotent h
  obtain ⟨N, t, ht⟩ := bohr_syndetic (hasBase_iff.1 hG.hasBase (1 / 4) (by norm_num))
  let P : AddSubgroup U :=
    ⟨⟨⟨{a | Function.Periodic F a}, Function.Periodic.add_period⟩, fun _ => by simp⟩, Function.Periodic.neg⟩
  have : Finite (U ⧸ P) := .of_surjective (fun i => (t i : U ⧸ P)) <| QuotientAddGroup.mk_surjective.forall.2 fun y =>
    (ht y).imp fun i ⟨_, hi⟩ => (QuotientAddGroup.eq_iff_sub_mem.2 fun x => by
      have := norm_sub_le_of_le (norm_add_le_of_le (hi x) (hd x)) (hd (x + (y - t i)))
      rw [weyl_zero, sub_add_sub_cancel, sub_sub_sub_cancel_left] at this
      revert this
      obtain h₁ | h₁ := h x <;> obtain h₂ | h₂ := h (x + (y - t i)) <;> norm_num [h₁, h₂]).symm
  have hy := P.nsmul_index_mem ((P.index : ℚ_[p])⁻¹ • y) 0
  rwa [← Nat.cast_smul_eq_nsmul ℚ_[p], smul_inv_smul₀ (Nat.cast_ne_zero.2 P.index_ne_zero_of_finite), zero_add] at hy

theorem IsNil.isPreconnected (hF : IsNil p F) : IsPreconnected (closure (Set.range F)) := by
  refine (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_closure).2 fun u v hu hv h hd => ?_
  obtain ⟨φ, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed hu hv hd
  have hm (y) : F y ∈ u ∨ F y ∈ v := h (subset_closure ⟨y, rfl⟩)
  have := (hF.map (φ := fun w => φ w) (by fun_prop)).eq_of_idempotent fun y =>
    (hm y).imp (fun h => by simp [h0 h]) fun h => by simp [h1 h]
  simp only [hu.closure_subset_iff, hv.closure_subset_iff, Set.range_subset_iff]
  exact (hm 0).imp (fun a y => (hm y).resolve_right fun b => by simpa [h0 a, h1 b] using this y)
    fun a y => (hm y).resolve_left fun b => by simpa [h1 a, h0 b] using this y

theorem IsNil.isAlmostNil (hF : IsNil p F) : IsAlmostNil p F := ⟨hF.bounded, F, hF, by simp⟩

theorem IsNil.nilPart_eq (hG : IsNil p G) (h : Tendsto (fun y => F y - G y) (conull U) (𝓝 0)) :
    nilPart p F = G := by
  obtain ⟨h₁, h₂⟩ := Classical.epsilon_spec
    (p := fun G => IsNil p G ∧ Tendsto (fun y => F y - G y) (conull U) (𝓝 0)) ⟨G, hG, h⟩
  exact h₁.eq_of_tendsto hG (by simpa using h.sub h₂)

theorem IsAlmostNil.isNil (hF : IsAlmostNil p F) : IsNil p (nilPart p F) := (Classical.epsilon_spec hF.2).1

theorem IsAlmostNil.tendsto (hF : IsAlmostNil p F) : Tendsto (fun y => F y - nilPart p F y) (conull U) (𝓝 0) :=
  (Classical.epsilon_spec hF.2).2

theorem IsAlmostNil.tendsto_add (hF : IsAlmostNil p F) (hG : IsAlmostNil p G) :
    Tendsto (fun y => F y + G y - (nilPart p F y + nilPart p G y)) (conull U) (𝓝 0) := by
  simpa [add_sub_add_comm] using hF.tendsto.add hG.tendsto

theorem IsAlmostNil.tendsto_mul (hF : IsAlmostNil p F) (hG : IsAlmostNil p G) :
    Tendsto (fun y => F y * G y - nilPart p F y * nilPart p G y) (conull U) (𝓝 0) := by
  convert (hF.1.mul_tendsto hG.tendsto).add (hG.isNil.bounded.mul_tendsto hF.tendsto) using 2 <;> ring

theorem IsAlmostNil.add (hF : IsAlmostNil p F) (hG : IsAlmostNil p G) : IsAlmostNil p fun y => F y + G y :=
  ⟨hF.1.add hG.1, _, hF.isNil.add hG.isNil, hF.tendsto_add hG⟩

theorem IsAlmostNil.mul (hF : IsAlmostNil p F) (hG : IsAlmostNil p G) : IsAlmostNil p fun y => F y * G y :=
  ⟨hF.1.mul hG.1, _, hF.isNil.mul hG.isNil, hF.tendsto_mul hG⟩

theorem IsAlmostNil.map (hF : IsAlmostNil p F) {φ : ℂ → ℂ} (hφ : Continuous φ) : IsAlmostNil p fun y => φ (F y) :=
  ⟨hF.1.map hφ, _, hF.isNil.map hφ, hF.isNil.bounded.tendsto_map_sub hφ hF.tendsto⟩

theorem nilPart_add (hF : IsAlmostNil p F) (hG : IsAlmostNil p G) :
    nilPart p (fun y => F y + G y) = fun y => nilPart p F y + nilPart p G y :=
  (hF.isNil.add hG.isNil).nilPart_eq (hF.tendsto_add hG)

theorem nilPart_mul (hF : IsAlmostNil p F) (hG : IsAlmostNil p G) :
    nilPart p (fun y => F y * G y) = fun y => nilPart p F y * nilPart p G y :=
  (hF.isNil.mul hG.isNil).nilPart_eq (hF.tendsto_mul hG)

theorem nilPart_map (hF : IsAlmostNil p F) {φ : ℂ → ℂ} (hφ : Continuous φ) :
    nilPart p (fun y => φ (F y)) = fun y => φ (nilPart p F y) :=
  (hF.isNil.map hφ).nilPart_eq (hF.isNil.bounded.tendsto_map_sub hφ hF.tendsto)

theorem IsAlmostNil.nilPart_mem (hF : IsAlmostNil p F) {s : Set ℂ} (hs : IsClosed s)
    (h : ∀ᶠ y in conull U, F y ∈ s) (y : U) : nilPart p F y ∈ s := hF.isNil.mem_of_tendsto hF.tendsto hs h y

theorem component_nilPart (hF : IsAlmostNil p F) (ω : Curvature p U) : component ω (nilPart p F) = component ω F :=
  ((hF.isNil.isComponent ω).of_tendsto (hF.1.sub hF.isNil.bounded) hF.tendsto).eq.symm

theorem IsAlmostNil.isComponent (hF : IsAlmostNil p F) (ω : Curvature p U) : IsComponent ω F (component ω F) :=
  component_nilPart hF ω ▸ (hF.isNil.isComponent ω).of_tendsto (hF.1.sub hF.isNil.bounded) hF.tendsto

theorem IsAlmostNil.hasMean (hF : IsAlmostNil p F) : HasMean F (mean F) := by
  simpa using (((hF.isComponent 0).2 _ (isNilsequence_const 1)).add (hF.isComponent 0).1.hasMean).hasMean

theorem component_add (hF : IsAlmostNil p F) (hG : IsAlmostNil p G) (ω : Curvature p U) :
    component ω (fun y => F y + G y) = fun y => component ω F y + component ω G y :=
  ((hF.isComponent ω).add (hG.isComponent ω)).eq

theorem component_mul (hF : IsNilsequence η F) (hG : IsAlmostNil p G) (ω : Curvature p U) :
    component ω (fun y => F y * G y) = fun y => F y * component (ω - η) G y :=
  IsComponent.eq ⟨by simpa using hF.mul (isNilsequence_component (ω - η) G), fun K hK =>
    ((hG.isComponent (ω - η)).2 (fun y => K y * conj (F y)) (sub_eq_add_neg ω η ▸ hK.mul hF.star)).congr
      (fun y => by simp only [map_mul, Complex.conj_conj]; ring) rfl⟩

theorem component_translate (hF : IsAlmostNil p F) (a : U) (ω : Curvature p U) :
    component ω (fun y => F (y + a)) = fun y => component ω F (y + a) :=
  IsComponent.eq ⟨(hF.isComponent ω).1.translate a, fun K hK => by
    simpa using ((hF.isComponent ω).2 _ (hK.translate (-a))).translate a⟩

theorem isNil_tsum {G : Curvature p U → U → ℂ} (hG : ∀ ω, IsNilsequence ω (G ω))
    (h : Summable fun ω => supNorm (G ω)) :
    IsNil p (fun y => ∑' ω, G ω y) ∧ ∀ ω, IsComponent ω (fun y => ∑' ω, G ω y) (G ω) := by
  classical
  have key := Metric.tendstoUniformly_iff.1 (tendstoUniformly_tsum h fun ω => (hG ω).bounded.le_supNorm)
  simp only [dist_eq_norm] at key
  refine ⟨fun ε hε => ?_, fun ω => isComponent_of_approx fun ε hε => ?_⟩
  · obtain ⟨s, hs⟩ := (key ε hε).exists
    exact ⟨_, ⟨s, G, hG, fun _ => rfl⟩, fun y => (hs y).le⟩
  · obtain ⟨s, hs, hω⟩ := ((key ε hε).and (eventually_ge_atTop {ω})).exists
    exact ⟨_, _, isComponent_sum hG s ω, fun y => (hs y).le, fun y => by
      simp [Finset.sum_filter, hω (Finset.mem_singleton_self ω), hε.le]⟩

theorem IsAlmostNil.hasSum_component (hF : IsAlmostNil p F)
    (h : Summable fun ω : Curvature p U => supNorm (component ω F)) (y : U) :
    HasSum (fun ω : Curvature p U => component ω F y) (nilPart p F y) := by
  obtain ⟨h₁, h₂⟩ := isNil_tsum (isNilsequence_component · F) h
  rw [hF.isNil.eq_of_component h₁ fun ω => (component_nilPart hF ω).trans (h₂ ω).eq.symm]
  exact (h.of_norm_bounded fun ω => (isNilsequence_component ω F).bounded.le_supNorm y).hasSum

end MainClauses.AnabelianReciprocity.Forms.Theta.Nil
