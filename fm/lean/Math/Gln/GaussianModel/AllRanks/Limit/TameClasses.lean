import Gln.GaussianModel.AllRanks.Limit.TameSeries

namespace Grand.Limit

open Filter Topology ComplexConjugate Classes

variable {n : ℕ} {P 𝕜 : Type} [Classes n P] [RCLike 𝕜] {ι J A : Type*} {R : ι → ℝ}

variable (P) in
theorem inv_root_pos : 0 < (root P : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (root_pos P))

theorem norm_smul_class (c : ℂ) (x : Class P) : ‖c • x‖ = ‖c‖ ^ (root P : ℝ)⁻¹ * ‖x‖ := by
  rcases eq_or_ne c 0 with rfl | h
  · simp [(root_pos P).ne']
  refine (Classes.norm_smul_le c x).antisymm ?_
  have := Classes.norm_smul_le c⁻¹ (c • x)
  rwa [inv_smul_smul₀ h, norm_inv, Real.inv_rpow (norm_nonneg _), le_inv_mul_iff₀ (by positivity)] at this

theorem norm_smul_pow_root (c : ℂ) (x : Class P) : ‖c • x‖ ^ root P = ‖c‖ * ‖x‖ ^ root P := by
  rw [norm_smul_class, mul_pow, Real.rpow_inv_natCast_pow (norm_nonneg _) (root_pos P).ne']

instance : PowSMul ℂ (Class P) := ⟨_, inv_root_pos P, Classes.norm_smul_le⟩
instance : PowSMul ℝ (Class P) := ⟨_, inv_root_pos P, fun c x => by simpa using Classes.norm_smul_le (c : ℂ) x⟩

instance : ContinuousSMul ℂ (Class P) := by
  refine continuousSMul_of_algebraMap _ _ (continuous_of_continuousAt_zero _ ?_)
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  simp only [Algebra.algebraMap_eq_smul_one, norm_smul_class]
  exact ((continuous_norm.rpow_const fun _ => .inr (inv_root_pos P).le).mul continuous_const).tendsto' _ _ (by simp [(root_pos P).ne'])

theorem cls_of_not_tame {u : P → 𝕜} (h : ¬Tame u) : cls u = 0 := by simp [cls, h]

@[simp] theorem Classes.of_zero : of (fun _ : P => 0) = 0 := of_unit (zero_mem _)

theorem Tame.cls_eq {u : P → ℝ} (h : Tame u) : cls u = of u := by simp [cls, h]

theorem Tame.cls_parts {u : P → 𝕜} (h : Tame u) : cls u = cls (fun p => RCLike.re (u p)) + Complex.I • cls fun p => RCLike.im (u p) := by
  rw [Tame.cls_eq (u := fun p => RCLike.re (u p)) (h.map RCLike.reLm), Tame.cls_eq (u := fun p => RCLike.im (u p)) (h.map RCLike.imLm)]
  simp [cls, h]

@[simp] theorem cls_zero : cls (fun _ : P => (0 : 𝕜)) = 0 := by simp [cls]
@[simp] theorem cls_zero' : cls (0 : P → 𝕜) = 0 := cls_zero
theorem cls_congr {u v : P → 𝕜} (e : ∀ p, u p = v p) : cls u = cls v := congrArg _ (funext e)

@[simp] theorem cls_ofReal (u : P → ℝ) : cls (fun p => (u p : ℂ)) = cls u := by
  by_cases h : Tame u
  · simp [h.ofReal.cls_parts]
  · rw [cls_of_not_tame h, cls_of_not_tame fun k => h (Tame.re k)]

theorem cls_add {u v : P → 𝕜} (h : Tame u) (h' : Tame v) : cls (fun p => u p + v p) = cls u + cls v := by
  have key (l : 𝕜 →ₗ[ℝ] ℝ) : of (fun p => l (u p + v p)) = of (fun p => l (u p)) + of fun p => l (v p) := by
    simp only [map_add]; exact of_add (h.map l) (h'.map l)
  have a := key RCLike.reLm
  have b := key RCLike.imLm
  simp only [RCLike.reLm_coe, RCLike.imLm_coe] at a b
  simp only [cls, h, h', h.add h', ite_true, a, b]
  module

@[simp] theorem cls_neg (u : P → 𝕜) : cls (fun p => -u p) = -cls u := by
  by_cases h : Tame u
  · simpa [eq_neg_iff_add_eq_zero] using (cls_add h.neg h).symm
  · rw [cls_of_not_tame h, cls_of_not_tame fun k => h (by simpa using k.neg), neg_zero]

theorem cls_sub {u v : P → 𝕜} (h : Tame u) (h' : Tame v) : cls (fun p => u p - v p) = cls u - cls v := by
  simp only [sub_eq_add_neg, cls_add h h'.neg, cls_neg]

theorem cls_sum {s : Finset A} {u : A → P → 𝕜} (h : ∀ a ∈ s, Tame (u a)) : cls (fun p => ∑ a ∈ s, u a p) = ∑ a ∈ s, cls (u a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s hk ih =>
    rw [Finset.forall_mem_cons] at h
    simp only [Finset.sum_cons, cls_add h.1 (.sum h.2), ih h.2]

theorem cls_real_mul (c : ℝ) (u : P → ℝ) : cls (fun p => c * u p) = (c : ℂ) • cls u := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  by_cases h : Tame u
  · rw [h.cls_eq, (h.mul c).cls_eq]; exact of_smul c h
  · rw [cls_of_not_tame h, cls_of_not_tame fun k => h (by simpa [hc] using k.mul c⁻¹), smul_zero]

theorem cls_const_mul (c : ℂ) (u : P → ℂ) : cls (fun p => c * u p) = c • cls u := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  by_cases h : Tame u
  · rw [h.cls_parts, (h.mul c).cls_parts]
    simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.mul_re, Complex.mul_im]
    rw [cls_sub (h.re.mul _) (h.im.mul _), cls_add (h.im.mul _) (h.re.mul _)]
    simp only [cls_real_mul]
    match_scalars <;> apply Complex.ext <;> simp
  · rw [cls_of_not_tame h, cls_of_not_tame fun k => h (by simpa [hc] using k.mul c⁻¹), smul_zero]

theorem cls_unit {u : P → ℝ} (h : u ∈ units P) : cls u = 0 := (IsConvex.of_unit h).tame.cls_eq.trans (of_unit h)

theorem cls_eq_of_unit {u v : P → ℝ} (h : (fun p => u p - v p) ∈ units P) : cls u = cls v := by
  have t := (IsConvex.of_unit h).tame
  by_cases hv : Tame v
  · simpa [cls_unit h] using cls_add t hv
  · rw [cls_of_not_tame hv, cls_of_not_tame fun k => hv (by simpa using k.sub t)]

@[simp] theorem star_cls (u : P → ℝ) : star (cls u) = cls u := by
  by_cases h : Tame u
  · rw [h.cls_eq, star_of h]
  · simp [cls_of_not_tame h]

theorem cls_conj (u : P → ℂ) : cls (fun p => conj (u p)) = star (cls u) := by
  by_cases h : Tame u
  · simp [h.cls_parts, h.star.cls_parts]
  · rw [cls_of_not_tame h, cls_of_not_tame fun k => h (by simpa using k.star), star_zero]

variable (P 𝕜) in
def tameSpace : Submodule 𝕜 (P → 𝕜) := ⟨⟨⟨{u | Tame u}, Tame.add⟩, Tame.zero⟩, fun c _ h => Tame.mul h c⟩

@[simp] theorem mem_tameSpace {u : P → 𝕜} : u ∈ tameSpace P 𝕜 ↔ Tame u := Iff.rfl

noncomputable def clsLinear : tameSpace P ℂ →ₗ[ℂ] Class P := ⟨⟨fun u => cls u.1, fun u v => cls_add u.2 v.2⟩, fun c u => cls_const_mul c u.1⟩

@[simp] theorem clsLinear_apply (u : tameSpace P ℂ) : clsLinear u = cls u.1 := rfl

variable (P) in
theorem exists_norm_cls_le : ∃ k, ∃ C > 0, ∀ (u : P → ℝ) M, TameLE k u M → ‖cls u‖ ≤ C * M ^ (root P : ℝ)⁻¹ := by
  obtain ⟨k, C, h⟩ := norm_of P
  refine ⟨k, max C 1, by positivity, fun u M hu => ?_⟩
  by_cases t : Tame u
  swap
  · have := hu.nonneg; rw [cls_of_not_tame t, norm_zero]; positivity
  rcases hu.nonneg.eq_or_lt with rfl | hM
  · rw [cls_congr (v := 0) fun p => by simpa using hu.sizeLE p, cls_zero', norm_zero]; positivity
  have := h _ (t.mul M⁻¹) ((hu.const_mul M⁻¹).mono (by simp [abs_of_pos hM, hM.ne']))
  rw [← (t.mul _).cls_eq, cls_real_mul, norm_smul_class, Complex.norm_of_nonneg (by positivity), Real.inv_rpow hM.le, inv_mul_le_iff₀' (by positivity)] at this
  exact this.trans (by gcongr; exact le_max_left ..)

theorem Tame.norm_cls_le {u : P → 𝕜} (h : Tame u) : ‖cls u‖ ≤ ‖cls fun p => RCLike.reLm (u p)‖ + ‖cls fun p => RCLike.imLm (u p)‖ := by
  rw [h.cls_parts]; exact (norm_add_le _ _).trans (by simp [norm_smul_class])

protected theorem BoundedTame.cls {u : ι → P → 𝕜} (h : BoundedTame R u) : Bounded R fun i => cls (u i) := by
  obtain ⟨k, C, -, hC⟩ := exists_norm_cls_le P
  have key (l : 𝕜 →ₗ[ℝ] ℝ) : Bounded R fun i => cls fun p => l (u i p) :=
    let ⟨_, a, b⟩ := h l k; ((Bounded.const C).mul (a.rpow (inv_root_pos P).le)).of_le fun i => hC _ _ (b i)
  exact ((key _).norm.add (key _).norm).of_le fun i => (h.tame i).norm_cls_le

theorem BoundedTame.negligible_cls {u : ι → P → 𝕜} (h : BoundedTame R u) (hn : NegligibleSize R u) : Negligible R fun i => cls (u i) := by
  obtain ⟨k, C, -, hC⟩ := exists_norm_cls_le P
  have key (l : 𝕜 →ₗ[ℝ] ℝ) : Negligible R fun i => cls fun p => l (u i p) :=
    let ⟨_, a, b⟩ := h.negligible hn l k; ((Bounded.const C).mul_negligible (a.rpow (inv_root_pos P))).of_le fun i => hC _ _ (b i)
  exact ((key _).norm.add (key _).norm).of_le fun i => (h.tame i).norm_cls_le

theorem BoundedTame.negligible_cls_sub {u v : ι → P → 𝕜} (h : BoundedTame R u) (h' : BoundedTame R v)
    (hn : NegligibleSize R fun i p => u i p - v i p) : Negligible R fun i => cls (u i) - cls (v i) :=
  ((h.sub h').negligible_cls hn).congr fun i => cls_sub (h.tame i) (h'.tame i)

theorem SummableTame.hasSum_cls {u : J → P → 𝕜} (h : SummableTame u) : HasSum (fun j => cls (u j)) (cls fun p => ∑' j, u j p) := by
  obtain ⟨k, C, -, hC⟩ := exists_norm_cls_le P
  have key (l : 𝕜 →ₗ[ℝ] ℝ) : HasSum (fun j => cls fun p => l (u j p)) (cls fun p => l (∑' j, u j p)) := by
    obtain ⟨M, a, b⟩ := h l k
    have t := ((tendsto_tsum_compl_atTop_zero M).rpow_const (.inr (inv_root_pos P).le)).const_mul C
    rw [Real.zero_rpow (inv_root_pos P).ne', mul_zero] at t
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) t)
    rw [norm_sub_rev, ← cls_sum fun j _ => (h.each j).map l, ← cls_sub (h.tame.map l) (.sum fun j _ => (h.each j).map l)]
    refine hC _ _ ((TameLE.tsum (fun j : {j // j ∉ s} => b j) (a.subtype _)).congr fun p => ?_)
    rw [← h.map_tsum, ← (SizeLE.summable (fun j => (b j).sizeLE) (a.mul_left 2) p).sum_add_tsum_subtype_compl s]; ring
  simp only [h.tame.cls_parts, (h.each _).cls_parts]
  exact (key RCLike.reLm).add ((key RCLike.imLm).const_smul _)

private theorem exists_parts [Fintype A] [DecidableEq A] : ∃ (l : Bool → 𝕜 →ₗ[ℝ] ℝ) (c : (A → Bool) → ℂ), (∀ b x, ‖l b x‖ ≤ ‖x‖) ∧ (∀ e, ‖c e‖ = 1) ∧
    ∀ u : A → P → 𝕜, (∀ a, Tame (u a)) → ∏ a, cls (u a) = ∑ e, c e • ∏ a, cls fun p => l (e a) (u a p) := by
  refine ⟨fun b => cond b RCLike.reLm RCLike.imLm, fun e => ∏ a, cond (e a) 1 Complex.I, ?_, fun e => ?_, fun u h => ?_⟩
  · rintro (_ | _) x
    exacts [RCLike.norm_im_le_norm x, RCLike.norm_re_le_norm x]
  · rw [norm_prod]; exact Finset.prod_eq_one fun a _ => by cases e a <;> simp
  · simp only [← Finset.prod_smul]
    rw [← Fintype.prod_sum fun a (b : Bool) => cond b 1 Complex.I • cls fun p => cond b RCLike.reLm RCLike.imLm (u a p)]
    simp [(h _).cls_parts]

theorem prod_cls_eq_zero [Fintype A] {u : A → P → 𝕜} (h : ∀ p, ∃ a, u a p = 0) : ∏ a, cls (u a) = 0 := by
  classical
  by_cases! t : ∃ a, ¬Tame (u a)
  · exact Finset.prod_eq_zero (Finset.mem_univ _) (cls_of_not_tame t.choose_spec)
  have pos (u : A → P → ℝ) (t : ∀ a, Tame (u a)) (h0 : ∀ a, 0 ≤ u a) (h : ∀ p, ∃ a, u a p = 0) : ∏ a, cls (u a) = 0 := by
    simp only [(t _).cls_eq, ← (Fintype.equivFin A).symm.prod_comp]
    exact apart (fun _ => t _) (fun _ => h0 _) fun p => (Fintype.equivFin A).symm.surjective.exists.1 (h p)
  have real (u : A → P → ℝ) (t : ∀ a, Tame (u a)) (h : ∀ p, ∃ a, u a p = 0) : ∏ a, cls (u a) = 0 := by
    have e (a) : cls (u a) = ∑ b : Bool, cond b 1 (-1) * cls fun p => max (cond b 1 (-1) * u a p) 0 := by
      simp [← sub_eq_add_neg, ← cls_sub ((t a).max .zero) ((t a).neg.max .zero)]
    simp only [e, Fintype.prod_sum, Finset.prod_mul_distrib]
    exact Finset.sum_eq_zero fun e _ => mul_eq_zero_of_right _ <|
      pos _ (fun a => ((t a).mul _).max .zero) (fun _ _ => le_max_right ..) fun p => (h p).imp fun a z => by simp [z]
  obtain ⟨l, c, -, -, e⟩ := exists_parts (P := P) (𝕜 := 𝕜) (A := A)
  rw [e u t]
  exact Finset.sum_eq_zero fun e _ => by rw [real _ (fun a => (t a).map _) fun p => (h p).imp fun a z => by simp [z], smul_zero]

theorem cls_mul_cls_eq_zero {u v : P → 𝕜} (h : ∀ p, u p = 0 ∨ v p = 0) : cls u * cls v = 0 := by
  simpa using prod_cls_eq_zero (u := ![u, v]) (by simpa using h)

theorem cls_mul_cls_mul_cls_eq_zero {u v w : P → 𝕜} (h : ∀ p, u p = 0 ∨ v p = 0 ∨ w p = 0) : cls u * cls v * cls w = 0 := by
  simpa [Fin.prod_univ_three] using prod_cls_eq_zero (u := ![u, v, w]) (by simpa [Fin.exists_fin_succ] using h)

theorem cls_mul_congr {D u v : P → 𝕜} (hu : Tame u) (hv : Tame v) (h : ∀ p, D p ≠ 0 → u p = v p) : cls D * cls u = cls D * cls v := by
  rw [← sub_eq_zero, ← mul_sub, ← cls_sub hu hv]
  exact cls_mul_cls_eq_zero fun p => or_iff_not_imp_left.2 fun z => sub_eq_zero.2 (h p z)

variable (P) in
noncomputable def gain : ℝ := ((2 * (exists_norm_cls_le P).choose + 1 : ℕ) : ℝ)⁻¹ * (root P : ℝ)⁻¹

variable (P) in
theorem gain_pos : 0 < gain P := mul_pos (by positivity) (inv_root_pos P)

private theorem locality_real [Fintype A] {u : A → ι → P → ℝ} {δ : ι → ℝ} (t : ∀ a, BoundedTame R (u a)) (h0 : ∀ i, 0 ≤ δ i) (hδ : Bounded R δ)
    (h : ∀ i p, ∃ a, ‖u a i p‖ ≤ δ i * majorant p) : ∃ M : ι → ℝ, Bounded R M ∧ ∀ i, ‖∏ a, cls (u a i)‖ ≤ M i * δ i ^ gain P := by
  let w a i p := clip (δ i * majorant p) (u a i p)
  have tw (a) : BoundedTame R (w a) := (tame_majorant.bounded.mul hδ).clip (t a)
  have small (a) : ∃ M : ι → ℝ, Bounded R M ∧ ∀ i, ‖cls (w a i)‖ ≤ M i * δ i ^ gain P := by
    obtain ⟨C, -, hC⟩ := (exists_norm_cls_le P).choose_spec
    obtain ⟨M, b, o, c⟩ := (tw a).exists_uniform (R := R) id (2 * (exists_norm_cls_le P).choose + 1)
    refine ⟨_, (Bounded.const C).mul (b.rpow (inv_root_pos P).le), fun i => ?_⟩
    refine (hC _ _ ((c i).of_sizeLE (δ := δ i) (o i) fun p => abs_clip_le (mul_nonneg (h0 i) (majorant_pos p).le))).trans_eq ?_
    rw [gain, Real.mul_rpow (zero_le_one.trans (o _)) (Real.rpow_nonneg (h0 i) _), Real.rpow_mul (h0 i), mul_assoc]; rfl
  have key (s : Finset A) : ∃ M : ι → ℝ, Bounded R M ∧ ∀ i, ‖∏ a ∈ s, cls (u a i) - ∏ a ∈ s, (cls (u a i) - cls (w a i))‖ ≤ M i * δ i ^ gain P := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨_, .const 0, by simp⟩
    | cons a s ha ih =>
      obtain ⟨M, b, c⟩ := ih
      obtain ⟨M', b', c'⟩ := small a
      refine ⟨_, ((t a).cls.norm.mul b).add (b'.mul (Bounded.prod (s := s) fun a _ => (t a).cls.sub (tw a).cls).norm), fun i => ?_⟩
      rw [Finset.prod_cons, Finset.prod_cons, sub_mul, ← sub_add, ← mul_sub]
      exact (norm_add_le_of_le (norm_mul_le_of_le le_rfl (c i)) (norm_mul_le_of_le (c' i) le_rfl)).trans_eq (by ring)
  obtain ⟨M, b, c⟩ := key .univ
  refine ⟨M, b, fun i => ?_⟩
  have z : ∏ a, (cls (u a i) - cls (w a i)) = 0 := by
    simp only [← cls_sub ((t _).tame i) ((tw _).tame i)]
    exact prod_cls_eq_zero fun p => (h i p).imp fun a e => sub_eq_zero.2 (clamp_eq_self_of_abs_le e).symm
  simpa only [z, sub_zero] using c i

theorem locality [Fintype A] {u : A → ι → P → 𝕜} {δ : ι → ℝ} (t : ∀ a, BoundedTame R (u a)) (h0 : ∀ i, 0 ≤ δ i) (hδ : Bounded R δ)
    (h : ∀ i p, ∃ a, ‖u a i p‖ ≤ δ i * majorant p) : ∃ M : ι → ℝ, Bounded R M ∧ ∀ i, ‖∏ a, cls (u a i)‖ ≤ M i * δ i ^ gain P := by
  classical
  obtain ⟨l, c, hl, hc, e⟩ := exists_parts (P := P) (𝕜 := 𝕜) (A := A)
  choose M a b using fun e : A → Bool => locality_real (fun a => (t a).map (l (e a))) h0 hδ fun i p => (h i p).imp fun a k => (hl _ _).trans k
  refine ⟨_, .sum (s := .univ) fun e _ => a e, fun i => ?_⟩
  rw [e _ fun a => (t a).tame i, Finset.sum_mul]
  exact norm_sum_le_of_le _ fun e _ => by simpa [norm_smul_class, hc] using b e i

theorem negligible_prod_cls [Fintype A] {u : A → ι → P → 𝕜} {S : A → ι → Set P} (t : ∀ a, BoundedTame R (u a))
    (h : ∀ a, NegligibleOn R (S a) (u a)) (cover : ∀ i p, ∃ a, p ∈ S a i) : Negligible R fun i => ∏ a, cls (u a i) := by
  choose ε a pos b using fun a => (h a).exists_pos
  have s := Negligible.sum (s := .univ) fun k _ => a k
  obtain ⟨M, c, d⟩ := locality t (fun i => Finset.sum_nonneg fun a _ => (pos a i).le) s.bounded fun i p => (cover i p).imp fun a hp =>
    (b a i p hp).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun a _ => (pos a i).le) (Finset.mem_univ a)) (majorant_pos p).le)
  exact (c.mul_negligible (s.rpow (gain_pos P))).of_le d

theorem negligible_cls_mul_cls {D u : ι → P → 𝕜} {S : ι → Set P} (tD : BoundedTame R D) (t : BoundedTame R u)
    (hD : NegligibleOn R (fun i => (S i)ᶜ) D) (h : NegligibleOn R S u) : Negligible R fun i => cls (D i) * cls (u i) := by
  simpa using negligible_prod_cls (R := R) (u := ![D, u]) (S := ![fun i => (S i)ᶜ, S]) (by simp [tD, t]) (by simp [hD, h]) (by simp [em'])

theorem exists_norm_map_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : Class P →L[ℂ] E) : ∃ C > 0, ∀ x, ‖f x‖ ≤ C * ‖x‖ ^ root P := by
  obtain ⟨δ, hδ, h⟩ := (Metric.nhds_basis_closedBall.tendsto_iff Metric.nhds_basis_closedBall).1 (f.continuous.tendsto 0) 1 one_pos
  refine ⟨(δ ^ root P)⁻¹, by positivity, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp [(root_pos P).ne']
  have x0 := norm_pos_iff.2 hx
  have e : ‖(((δ / ‖x‖) ^ root P : ℝ) : ℂ)‖ = (δ / ‖x‖) ^ root P := Complex.norm_of_nonneg (by positivity)
  have := h ((((δ / ‖x‖) ^ root P : ℝ) : ℂ) • x) (by
    rw [mem_closedBall_zero_iff, norm_smul_class, e, Real.pow_rpow_inv_natCast (by positivity) (root_pos P).ne', div_mul_cancel₀ _ x0.ne'])
  rw [map_zero, mem_closedBall_zero_iff, map_smul, norm_smul, e, div_pow, div_mul_eq_mul_div, div_le_one (by positivity)] at this
  rwa [le_inv_mul_iff₀ (by positivity)]

protected theorem Bounded.num {x : ι → Class P} (h : Bounded R x) : Bounded R fun i => num (x i) :=
  let ⟨C, _, b⟩ := exists_norm_map_le (num (P := P)); ((Bounded.const C).mul (h.norm.pow _)).of_le fun _ => b _

protected theorem Negligible.num {x : ι → Class P} (h : Negligible R x) : Negligible R fun i => num (x i) :=
  let ⟨C, _, b⟩ := exists_norm_map_le (num (P := P))
  ((Bounded.const C).mul_negligible (h.norm.rpow (Nat.cast_pos.2 (root_pos P)))).of_le fun _ => by simpa using b _

macro_rules | `(tactic| bounded) => `(tactic| first
  | with_reducible assumption | bounded_by BoundedTame.cls | bounded_by Bounded.num | bounded_by Negligible.num)

end Grand.Limit
