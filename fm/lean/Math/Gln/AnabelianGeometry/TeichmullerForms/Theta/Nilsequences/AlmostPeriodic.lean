import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.Weyl
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.Means

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Nil
open Filter Topology Module Siegel ComplexConjugate MeasureTheory
open scoped BigOperators TensorProduct
open scoped Uniformity

section general
variable {Γ J : Type*}

theorem Bounded.tendsto_map_sub {f g : Γ → ℂ} (hg : Bounded g) {φ : ℂ → ℂ} (hφ : Continuous φ) {l : Filter Γ}
    (h : Tendsto (fun y => f y - g y) l (𝓝 0)) : Tendsto (fun y => φ (f y) - φ (g y)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hc⟩ := Metric.mem_uniformity_dist.1
    ((isCompact_closedBall (0 : ℂ) (supNorm g)).uniformContinuousAt_of_continuousAt φ (fun _ _ => hφ.continuousAt)
      (Metric.dist_mem_uniformity hε))
  filter_upwards [Metric.tendsto_nhds.1 h δ hδ] with y hy
  rw [dist_zero_right, ← dist_eq_norm'] at hy ⊢
  exact hc hy (mem_closedBall_zero_iff.2 (hg.le_supNorm y))

theorem isCompact_closure_range {Φ : Γ → J → ℂ} (h : ∀ y j, ‖Φ y j‖ ≤ 1) : IsCompact (closure (Set.range Φ)) :=
  (isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1).closure_of_subset <| by
    rintro _ ⟨y, rfl⟩ j -; simpa using h y j

theorem isUniformLimit_of_uniformity {Φ : Γ → J → ℂ} (h : ∀ y j, ‖Φ y j‖ ≤ 1) {F : Γ → ℂ}
    (hF : Tendsto (Prod.map F F) (comap (Prod.map Φ Φ) (𝓤 _)) (𝓤 ℂ)) (A : StarSubalgebra ℂ (Γ → ℂ))
    (hA : ∀ j, (Φ · j) ∈ A) : IsUniformLimit (· ∈ A) F := fun ε hε => by
  let _ : UniformSpace Γ := .comap Φ inferInstance
  let K := closure (Set.range Φ)
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closure_range h)
  let i (y : Γ) : K := ⟨Φ y, subset_closure ⟨y, rfl⟩⟩
  have hi : IsUniformInducing i := isUniformEmbedding_subtype_val.isUniformInducing.of_comp_iff.1 ⟨rfl⟩
  have hd : DenseRange i := Subtype.dense_iff.2 (by rw [← Set.range_comp]; exact subset_rfl)
  let g : C(K, ℂ) := ⟨_, (uniformContinuous_uniformly_extend hi hd (f := F) hF).continuous⟩
  let r : C(K, ℂ) →⋆ₐ[ℂ] Γ → ℂ := ⟨⟨⟨⟨⟨fun q y => q (i y), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩,
    fun _ => rfl⟩, fun _ => rfl⟩
  have hg : g ∈ (A.comap r).topologicalClosure := by
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ fun a b hab => ?_]
    · trivial
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (Subtype.val_injective.ne hab)
    exact ⟨_, ⟨⟨fun a => a.1 j, (continuous_apply j).comp continuous_subtype_val⟩, hA j, rfl⟩, hj⟩
  obtain ⟨q, hq, hgq⟩ := Metric.mem_closure_iff.1 hg ε hε
  refine ⟨r q, hq, fun y => ?_⟩
  rw [← dist_eq_norm, ← uniformly_extend_of_ind hi hd (f := F) hF y]
  exact (ContinuousMap.dist_apply_le_dist (i y)).trans hgq.le

variable [AddCommGroup Γ] {f : Γ → ℂ}

theorem IsUniformLimit.hasMean_const {c : ℂ} (h : IsUniformLimit (HasMean · c) f) : HasMean f c := fun ε hε =>
  let ⟨_, hg, hd⟩ := h _ (half_pos hε)
  let ⟨A, hA⟩ := hg _ (half_pos hε)
  ⟨A, add_halves ε ▸ Sample.Approx.of_norm_sub_le hA hd⟩

theorem hasMean_of_map_add (hn : ∀ y, ‖f y‖ = 1) {a : Γ} {c : ℂ} (hc : c ≠ 1) (h : ∀ y, f (y + a) = f y * c) :
    HasMean f 0 := by
  have : HasMean (fun y => f (y + a) - f y) 0 := fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨⟨Fin (N + 1), fun k => k.1 • a⟩, fun y => ?_⟩
    simp only [Sample.avg_eq, add_assoc, ← succ_nsmul, sub_zero, norm_div, Fintype.card_fin, Complex.norm_natCast]
    rw [← Finset.sum_range fun k => f (y + (k + 1) • a) - f (y + k • a), Finset.sum_range_sub fun k => f (y + k • a),
      div_le_iff₀ (by positivity)]
    refine (norm_sub_le_of_le (hn _).le (hn _).le).trans ?_
    push_cast
    linarith [(div_lt_iff₀ hε).1 hN]
  have hc' := sub_ne_zero.2 hc
  exact (this.const_mul (c - 1)⁻¹).congr (fun y => by rw [h]; field_simp) (mul_zero _)

end general

variable {p : ℕ} [Fact p.Prime] {U V W X Y I : Type*} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]
  [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [NormedAddCommGroup W] [NormedSpace ℚ_[p] W]
  {ω η : Curvature p U} {F G : U → ℂ} {Λ : Submodule ℚ (Dual ℚ_[p] U)}

theorem exists_awayInt_arg (x : ℚ_[p]) :
    ∃ r ∈ awayInt p, ‖x - r‖ ≤ 1 ∧ (r : ℝ) = (stdChar p x).arg / (2 * Real.pi) := by
  have := Complex.norm_mul_exp_arg_mul_I (stdChar p x)
  rw [norm_stdChar_eq_one, Complex.ofReal_one, one_mul] at this
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 this
  refine ⟨fract x + k, add_mem (fract_mem x) (intCast_mem _ _), ?_, ?_⟩
  · convert (Padic.nonarchimedean _ _).trans (max_le (norm_sub_fract x) (Padic.norm_int_le_one (-k))) using 2
    push_cast; ring
  · rw [eq_div_iff (by positivity)]
    refine Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero ?_)
    rw [hk]; push_cast; ring

theorem exists_lift {M : Type*} [AddCommGroup M] [Module ℚ M] {l : Filter I} (x : I → M →ₗ[ℚ] ℚ_[p])
    (h : ∀ ξ, Tendsto (fun i => stdChar p (x i ξ)) l (𝓝 1)) :
    ∃ γ : Finset M × I → Dual ℚ M, ∀ ξ, Tendsto (fun q => (γ q ξ : ℝ)) (atTop.curry l) (𝓝 0) ∧
      ∀ᶠ q in atTop.curry l, γ q ξ ∈ awayInt p ∧ ‖x q.2 ξ - γ q ξ‖ ≤ 1 := by
  suffices ∀ s : Finset M, ∃ γ : I → Dual ℚ M, ∀ ξ : Submodule.span ℤ (s : Set M),
      Tendsto (fun i => (γ i ξ : ℝ)) l (𝓝 0) ∧ ∀ i, γ i ξ ∈ awayInt p ∧ ‖x i ξ - γ i ξ‖ ≤ 1 by
    choose γ hγ using this
    refine ⟨fun q => γ q.1 q.2, fun ξ => ?_⟩
    have hs : ∀ᶠ s : Finset M in atTop, ξ ∈ Submodule.span ℤ (s : Set M) :=
      (eventually_ge_atTop {ξ}).mono fun s hs => Submodule.subset_span (hs (Finset.mem_singleton_self ξ))
    exact ⟨fun u hu => eventually_curry_iff.2 (hs.mono fun s hs => (hγ s ⟨ξ, hs⟩).1 hu),
      eventually_curry_iff.2 (hs.mono fun s hs => .of_forall (hγ s ⟨ξ, hs⟩).2)⟩
  intro s
  choose r hr hr' harg using exists_awayInt_arg (p := p)
  have := IsAddTorsionFree.of_module_rat M
  let b := Free.chooseBasis ℤ (Submodule.span ℤ (s : Set M))
  choose γ hγ using fun i => (Baer.of_divisible ℚ).extension_property _ (Submodule.injective_subtype _)
    (b.constr ℤ fun k => r (x i (b k)))
  refine ⟨fun i => (γ i).toAddMonoidHom.toRatLinearMap, fun ξ => ?_⟩
  change Tendsto (fun i => (γ i ξ : ℝ)) l (𝓝 0) ∧ ∀ i, γ i ξ ∈ awayInt p ∧ ‖x i ξ - γ i ξ‖ ≤ 1
  induction b.mem_span ξ using Submodule.span_induction with
  | mem _ hk =>
    obtain ⟨k, rfl⟩ := hk
    have (i : _) : γ i (b k) = r (x i (b k)) := (LinearMap.congr_fun (hγ i) (b k)).trans (b.constr_basis ..)
    simpa [this, hr, hr', harg] using
      ((Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp (h (b k))).div_const (2 * Real.pi)
  | zero => simp [tendsto_const_nhds]
  | add ξ ζ _ _ h₁ h₂ =>
    simp only [Submodule.coe_add, map_add, Rat.cast_add, add_sub_add_comm]
    exact ⟨by simpa using h₁.1.add h₂.1, fun i => ⟨add_mem (h₁.2 i).1 (h₂.2 i).1,
      (Padic.nonarchimedean _ _).trans (max_le (h₁.2 i).2 (h₂.2 i).2)⟩⟩
  | smul k ξ _ h₁ =>
    simp only [Submodule.coe_smul, map_zsmul, zsmul_eq_mul, Rat.cast_mul, Rat.cast_intCast, ← mul_sub]
    exact ⟨by simpa using h₁.1.const_mul (k : ℝ), fun i => ⟨mul_mem (intCast_mem _ _) (h₁.2 i).1,
      (norm_mul_le_of_le (Padic.norm_int_le_one k) (h₁.2 i).2).trans_eq (one_mul _)⟩⟩

variable (Λ) in
def toBohr (y : U) (ξ : Λ) : ℂ := character ξ.1 y

theorem eventually_uniformity {P : U × Dual ℚ (Dual ℚ_[p] U) → Prop} (h : ∀ᶠ n in bohr Λ, P n) :
    ∀ᶠ q in comap (Prod.map (toBohr Λ) (toBohr Λ)) (𝓤 _), ∃ γ, P (q.1 - q.2, γ) := by
  obtain ⟨γ, hγ⟩ := exists_lift (l := comap (Prod.map (toBohr Λ) (toBohr Λ)) (𝓤 _)) (M := Λ) (p := p)
    (fun q => LinearMap.applyₗ' ℚ (q.1 - q.2) ∘ₗ Λ.subtype) fun ξ => by
      refine tendsto_iff_norm_sub_tendsto_zero.2 ((tendsto_uniformity_iff_dist_tendsto_zero.1
        (Tendsto.comp (Pi.uniformContinuous_proj (fun _ => ℂ) ξ) tendsto_comap)).congr fun q => ?_)
      change dist (character ξ.1 q.1) (character ξ.1 q.2) = ‖character ξ.1 (q.1 - q.2) - 1‖
      conv_lhs => rw [← sub_add_cancel q.1 q.2, character_add, dist_eq_norm, ← sub_one_mul]
      simp
  choose δ hδ using fun q => (γ q).exists_extend
  obtain rfl := funext hδ
  obtain ⟨s, hs⟩ := (eventually_curry_iff.1
    (((tendsto_bohr (f := fun q : _ × U × U => (q.2.1 - q.2.2, δ q))).2 fun ξ hξ => hγ ⟨ξ, hξ⟩).eventually h)).exists
  exact hs.mono fun q hq => ⟨_, hq⟩

theorem bohr_syndetic {P : U × Dual ℚ (Dual ℚ_[p] U) → Prop} (h : ∀ᶠ n in bohr Λ, P n) :
    ∃ (N : ℕ) (t : Fin N → U), ∀ y, ∃ i γ, P (y - t i, γ) := by
  obtain ⟨u, hu, hP⟩ := eventually_uniformity h
  obtain ⟨T, hT, hf, hc⟩ := totallyBounded_iff_subset.1 ((isCompact_closure_range (Φ := toBohr Λ)
    fun _ _ => (norm_character ..).le).totallyBounded.subset subset_closure) u hu
  obtain ⟨N, f, rfl⟩ := hf.fin_embedding
  choose t ht using fun i => hT ⟨i, rfl⟩
  refine ⟨N, t, fun y => ?_⟩
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Set.mem_iUnion₂.1 (hc ⟨y, rfl⟩)
  exact ⟨i, @hP (y, t i) (by rw [← ht] at hi; exact hi)⟩

theorem exists_lt_norm_apply {ξ : Dual ℚ_[p] U} (h : ξ ≠ 0) (C : ℝ) : ∃ y, C < ‖ξ y‖ :=
  (LinearMap.surjective h).exists.1 (NormedField.exists_lt_norm ℚ_[p] C)

theorem frequently_contract_ne_zero (h : ω ≠ 0) : ∃ᶠ n in bohr ⊤, contract n.2 ω ≠ 0 := by
  intro h0
  refine h ((TensorProduct.comm ℚ _ _).injective (ext_contract fun δ => ?_))
  rw [map_zero, map_zero]
  by_contra hξ
  set ξ := contract δ (TensorProduct.comm ℚ _ _ ω)
  obtain ⟨N, t, ht⟩ := bohr_syndetic (h0.and (bohr_integral (ξ := ξ) Submodule.mem_top))
  obtain ⟨C, hC⟩ := Finite.exists_le fun i => ‖ξ (t i)‖
  obtain ⟨y, hy⟩ := exists_lt_norm_apply hξ (1 + C)
  obtain ⟨i, γ, h₁, -, h₂⟩ := ht y
  have : γ ξ = 0 := by rw [contract_comm, not_not.1 h₁, map_zero]
  exact hy.not_ge (by simpa [this] using norm_add_le_of_le h₂ (hC i))

theorem HasBase.isUniformLimit (h : HasBase Λ 0 F) (_hb : Bounded F) :
    IsUniformLimit (· ∈ Submodule.span ℂ (character '' (Λ : Set (Dual ℚ_[p] U)))) F := by
  refine (isUniformLimit_of_uniformity (Φ := toBohr Λ) (fun _ _ => (norm_character ..).le) ?_
    (StarAlgebra.adjoin ℂ (character '' (Λ : Set (Dual ℚ_[p] U))))
    fun ξ => StarAlgebra.subset_adjoin _ _ ⟨ξ, ξ.2, rfl⟩).mono
    fun G hG => Submodule.span_mono (fun K hK => ?_) ((StarAlgebra.adjoin_eq_span (R := ℂ) _).le hG)
  · refine Metric.uniformity_basis_dist_le.tendsto_right_iff.2 fun ε hε => ?_
    filter_upwards [eventually_uniformity (hasBase_iff.1 h ε hε)] with q ⟨_, hq⟩
    simpa [dist_eq_norm] using hq q.2
  · induction hK using Submonoid.closure_induction with
    | mem K hK =>
      exact hK.elim id fun ⟨ξ, hξ, h⟩ => ⟨-ξ, Λ.neg_mem hξ, funext fun y => by simp [← conj_character, h]⟩
    | one => exact ⟨0, Λ.zero_mem, funext zero_character⟩
    | mul _ _ _ _ h₁ h₂ =>
      obtain ⟨⟨ξ, hξ, rfl⟩, ζ, hζ, rfl⟩ := And.intro h₁ h₂
      exact ⟨ξ + ζ, Λ.add_mem hξ hζ, funext (add_character ξ ζ)⟩

theorem isNilsequence_zero_iff : IsNilsequence (0 : Curvature p U) F ↔
    IsUniformLimit (· ∈ Submodule.span ℂ (Set.range (character (p := p) (U := U)))) F := by
  refine ⟨fun hF => ?_, fun h => (h.mono fun G hG => ?_).isNilsequence⟩
  · simpa using hF.hasBase.isUniformLimit hF.bounded
  · induction hG using Submodule.span_induction with
    | mem _ h => obtain ⟨ξ, rfl⟩ := h; exact isNilsequence_character ξ
    | zero => exact isNilsequence_zero _
    | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
    | smul c _ _ h => exact h.const_mul c

theorem hasMean_character {ξ : Dual ℚ_[p] U} (h : ξ ≠ 0) : HasMean (character ξ) 0 :=
  let ⟨a, ha⟩ := exists_lt_norm_apply h 1
  hasMean_of_map_add (norm_character ξ) (mt stdChar_eq_one_iff_norm_le.1 ha.not_ge) (character_add ξ · a)

open Classical in
theorem hasMean_character_mul_conj (ξ ζ : Dual ℚ_[p] U) :
    HasMean (fun y => character ξ y * conj (character ζ y)) (if ξ = ζ then 1 else 0) := by
  simp only [conj_character, ← add_character, ← sub_eq_add_neg]
  split_ifs with h
  · simpa [h] using hasMean_const (1 : ℂ)
  · exact hasMean_character (sub_ne_zero.2 h)

theorem hasMean_norm_sum_sq [Fintype I] {ξ : I → Dual ℚ_[p] U} (h : Function.Injective ξ) (c : I → ℂ) :
    HasMean (fun y => ‖∑ i, c i * character (ξ i) y‖ ^ 2) (∑ i, ‖c i‖ ^ 2) := by
  classical
  have hn (z : ℂ) : ‖z‖ ^ 2 = Complex.reCLM (z * conj z) := by simp [Complex.mul_conj, Complex.sq_norm]
  simp only [hn, ← map_sum]
  refine .map ((HasMean.sum (s := .univ) fun i _ => HasMean.sum (s := .univ) fun j _ =>
    (hasMean_character_mul_conj (ξ i) (ξ j)).const_mul (c i * conj (c j))).congr (fun y => ?_) (by simp [h.eq_iff])) _
  simp only [map_sum, Finset.sum_mul_sum, map_mul, mul_mul_mul_comm (c _) (conj _)]

theorem norm_weyl_sub (ω : Curvature p U) (n : U × Dual ℚ (Dual ℚ_[p] U)) (F : U → ℂ) (y : U) (c : ℂ) :
    ‖weyl ω n F y - c‖ = ‖F (y + n.1) - stdChar p (contract n.2 ω y + contract n.2 ω n.1 / 2) * c‖ := by
  rw [weyl]
  generalize contract n.2 ω y + contract n.2 ω n.1 / 2 = x
  rw [← one_mul ‖_ - c‖, ← norm_stdChar_eq_one x, ← norm_mul, mul_sub, ← mul_assoc, ← AddChar.map_add_eq_mul,
    add_neg_cancel, AddChar.map_zero_eq_one, one_mul]

theorem IsNilsequence.hasMean_zero (hF : IsNilsequence ω F) (h : ω ≠ 0) : HasMean F 0 := fun ε hε => by
  obtain ⟨C, hC, hb⟩ := hF.bounded.exists_pos
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ > 0, ε = 4 * δ := ⟨ε / 4, by positivity, by ring⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (C ^ 2 / δ / δ)
  have hk (k : ℕ) : Tendsto (k • ·) (bohr (p := p) (U := U) ⊤) (bohr ⊤) := tendsto_bohr.2 fun ξ _ => by
    simpa using tendsto_bohr.1 (tendsto_id (x := bohr ⊤)) (k • ξ) Submodule.mem_top
  obtain ⟨n, hn, hw⟩ := ((frequently_contract_ne_zero h).and_eventually
    (eventually_all.2 fun k : Fin (N + 1) => (hk k).eventually (hasBase_iff.1 hF.hasBase δ hδ))).exists
  let A : Sample (U × Dual ℚ (Dual ℚ_[p] U)) := ⟨Fin (N + 1), fun k => k.1 • n⟩
  let S (y : U) : ℂ := A.avg fun m => stdChar p (contract m.2 ω y + contract m.2 ω m.1 / 2)
  have hS : HasMean (fun y => ‖S y‖ ^ 2) ((N + 1 : ℕ) : ℝ)⁻¹ := by
    refine (hasMean_norm_sum_sq (ξ := fun k : Fin (N + 1) => contract (A.pt k).2 ω) (fun j k hjk => ?_)
      fun k => stdChar p (contract (A.pt k).2 ω (A.pt k).1 / 2) / (N + 1 : ℕ)).congr (fun y => ?_) ?_
    · refine Fin.ext (Nat.cast_injective (R := ℚ) (smul_left_injective ℚ hn ?_))
      simpa only [A, Prod.smul_snd, map_nsmul, LinearMap.smul_apply, Nat.cast_smul_eq_nsmul] using hjk
    · simp only [S, Sample.avg_eq, Finset.sum_div, AddChar.map_add_eq_mul, character, A, Fintype.card_fin]
      congr 3; ext; ring
    · simp only [norm_div, norm_stdChar_eq_one, Complex.norm_natCast, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp
  have key (y : U) : ‖A.avg fun m => F (y + m.1)‖ ≤ 2 * δ + C ^ 2 / δ * ‖S y‖ ^ 2 := by
    have h₁ : ‖A.avg (fun m => F (y + m.1)) - S y * F y‖ ≤ δ := by
      rw [← A.avg_mul_const, ← A.avg_sub]
      exact A.norm_avg_le fun k => (norm_weyl_sub ω (A.pt k) F y _).ge.trans (hw k y)
    have h₂ := norm_add_le_of_le h₁ (norm_mul_le_of_le (le_refl ‖S y‖) (hb y))
    have h₃ : ‖S y‖ * C - δ ≤ C ^ 2 / δ * ‖S y‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      nlinarith [sq_nonneg (‖S y‖ * C - δ), sq_nonneg (‖S y‖ * C), sq_nonneg δ]
    rw [sub_add_cancel] at h₂
    linarith
  obtain ⟨B, hB⟩ := (hasMean_const (2 * δ)).add (hS.const_mul (C ^ 2 / δ)) δ hδ
  refine ⟨B.conv (A.map Prod.fst), fun y => ?_⟩
  simp only [sub_zero, Sample.avg_conv, Sample.avg_map, ← add_assoc]
  refine (B.norm_avg _).trans ((B.avg_mono (g := fun a => 2 * δ + C ^ 2 / δ * ‖S (y + a)‖ ^ 2) fun _ => key _).trans ?_)
  have : C ^ 2 / δ * ((N + 1 : ℕ) : ℝ)⁻¹ ≤ δ := by
    rw [mul_inv_le_iff₀ (by positivity)]; push_cast; linarith [(div_lt_iff₀ hδ).1 hN]
  linarith [(Real.le_norm_self _).trans (hB y)]

theorem IsNilsequence.hasMean (hF : IsNilsequence ω F) : HasMean F (mean F) := by
  obtain h | rfl := ne_or_eq ω 0
  · exact (hF.hasMean_zero h).hasMean
  refine ((isNilsequence_zero_iff.1 hF).mono fun G hG => ?_).hasMean
  induction hG using Submodule.span_induction with
  | mem _ h => obtain ⟨ξ, rfl⟩ := h; simpa using (hasMean_character_mul_conj ξ 0).hasMean
  | zero => exact (hasMean_const 0).hasMean
  | add _ _ _ _ h₁ h₂ => exact (h₁.add h₂).hasMean
  | smul c _ _ h => exact (h.const_mul c).hasMean

theorem HasBase.map (h : HasBase Λ 0 F) (hb : Bounded F) {φ : ℂ → ℂ} (hφ : Continuous φ) :
    HasBase Λ 0 fun y => φ (F y) := by
  simp only [hasBase_iff_tendsto, weyl_zero] at h ⊢
  exact (hb.comp Prod.snd).tendsto_map_sub hφ h

theorem IsNilsequence.map (hF : IsNilsequence (0 : Curvature p U) F) {φ : ℂ → ℂ} (hφ : Continuous φ) :
    IsNilsequence (0 : Curvature p U) fun y => φ (F y) :=
  ⟨hF.bounded.map hφ, fun _ => isIsotropic_zero, hF.hasBase.map hF.bounded hφ⟩

theorem IsNilsequence.exists_translates (hF : IsNilsequence ω F) (h : F ≠ 0) :
    ∃ c > 0, ∃ (N : ℕ) (t : Fin N → U), ∀ y, ∃ i, c ≤ ‖F (y + t i)‖ := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  have hc := half_pos (norm_pos_iff.2 hz)
  obtain ⟨N, t, ht⟩ := bohr_syndetic (hasBase_iff.1 hF.hasBase _ hc)
  refine ⟨_, hc, N, fun i => z - t i, fun y => (ht y).imp fun i ⟨γ, hi⟩ => ?_⟩
  have := (abs_le.1 ((abs_norm_sub_norm_le _ _).trans (hi z))).1
  rw [norm_weyl, show z + (y - t i, γ).1 = y + (z - t i) by dsimp only; abel] at this
  linarith

theorem IsNilsequence.eq_zero_of_tendsto (hF : IsNilsequence ω F) (h : Tendsto F (conull U) (𝓝 0)) : F = 0 := by
  by_contra h0
  obtain ⟨c, hc, N, t, ht⟩ := hF.exists_translates h0
  obtain ⟨y, hy⟩ := (eventually_all.2 fun i => Metric.tendsto_nhds.1 (h.comp (tendsto_add_conull (t i))) c hc).exists
  obtain ⟨i, hi⟩ := ht y
  exact hi.not_gt (by simpa using hy i)

theorem IsNilsequence.exists_partition (hF : IsNilsequence ω F) (h : F ≠ 0) :
    ∃ (n : ℕ) (α : Fin n → U → ℂ), (∀ r, IsNilsequence ω (α r)) ∧ ∀ y, ∑ r, α r y * conj (α r y) = 1 := by
  obtain ⟨c, hc, N, t, ht⟩ := hF.exists_translates h
  let S (y : U) : ℝ := ∑ i, ‖F (y + t i)‖ ^ 2
  have hS (y) : ∑ i, F (y + t i) * conj (F (y + t i)) = S y := by simp [S, Complex.mul_conj']
  have hle (y) : c ^ 2 ≤ S y := (ht y).elim fun i hi => (pow_le_pow_left₀ hc.le hi 2).trans
    (Finset.single_le_sum (f := fun i => ‖F (y + t i)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hφ : Continuous fun z : ℂ => (((√(max (c ^ 2) z.re))⁻¹ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (.inv₀ (by fun_prop) fun _ => by positivity)
  have := (IsNilsequence.sum (s := .univ) fun i _ => (hF.translate (t i)).mul_star (hF.translate (t i))).map hφ
  simp only [hS, Complex.ofReal_re, max_eq_right (hle _)] at this
  refine ⟨N, _, fun i => this.zero_mul (hF.translate (t i)), fun y => ?_⟩
  have h0 : 0 < S y := (pow_pos hc 2).trans_le (hle y)
  simp only [map_mul, mul_mul_mul_comm _ (F _), ← Finset.mul_sum, hS, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← mul_inv, Real.mul_self_sqrt h0.le, inv_mul_cancel₀ h0.ne', Complex.ofReal_one]

structure IsKernel (Λ : Submodule ℚ (Dual ℚ_[p] U)) (K : U → ℂ) : Prop where
  nil : IsNilsequence (0 : Curvature p U) K
  hasBase : HasBase Λ 0 K
  hasMean : HasMean (fun y => ‖K y‖) 1

theorem IsNilsequence.exists_kernel_at (hF : IsNilsequence (0 : Curvature p U) F) (h : HasBase Λ 0 F) (z : U)
    {ε : ℝ} (hε : 0 < ε) : ∃ K, IsKernel Λ K ∧ ‖F z‖ ≤ ‖mean fun y => K y * F y‖ + ε := by
  let k (y : U) : ℝ := max 0 (ε - ‖F z - F y‖)
  have hk (y) : 0 ≤ k y := le_max_left _ _
  have hφ : Continuous fun w : ℂ => ((max 0 (ε - ‖F z - w‖) : ℝ) : ℂ) := by fun_prop
  have hn : IsNilsequence (0 : Curvature p U) fun y => k y := hF.map hφ
  obtain ⟨m, hm⟩ : ∃ m, HasMean k m := ⟨_, hn.hasMean.map Complex.reCLM⟩
  have hm0 : 0 < m := ((hasMean_const 0).le hm hk).lt_of_ne fun h0 => by
    have := congrFun (hn.eq_zero_of_tendsto
      (hm.congr (fun y => (Complex.norm_of_nonneg (hk y)).symm) h0.symm).tendsto_conull) z
    simp [k, hε.not_ge] at this
  have h1 : HasMean (fun y => m⁻¹ * k y) 1 := inv_mul_cancel₀ hm0.ne' ▸ hm.const_mul m⁻¹
  have hnorm (y) := Complex.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hm0.le) (hk y))
  have hK : IsKernel Λ fun y => (m⁻¹ * k y : ℝ) :=
    ⟨by simpa only [Complex.ofReal_mul] using hn.const_mul _,
      by simpa only [Complex.ofReal_mul] using (h.map hF.bounded hφ).const_mul _, by simpa only [hnorm]⟩
  have := (((h1.map Complex.ofRealCLM).const_mul (F z)).sub (hK.nil.zero_mul hF).hasMean).norm_le
    (h1.const_mul ε) fun y => by
      rw [Complex.ofRealCLM_apply, mul_comm _ (F y), ← sub_mul, norm_mul, hnorm]
      obtain hy | hy := le_total ‖F z - F y‖ ε
      · exact mul_le_mul_of_nonneg_right hy (by positivity)
      · simp [k, hy]
  refine ⟨_, hK, ?_⟩
  rw [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, mul_one] at this
  linarith [(norm_sub_norm_le _ _).trans this]

end MainClauses.AnabelianReciprocity.Forms.Theta.Nil
