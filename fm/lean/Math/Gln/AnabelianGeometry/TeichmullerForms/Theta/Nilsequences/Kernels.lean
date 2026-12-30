import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.Components

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Nil
open Filter Topology Module Siegel ComplexConjugate MeasureTheory
open scoped BigOperators TensorProduct

variable {p : ℕ} [Fact p.Prime] {U V W X Y I : Type*} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]
  [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [NormedAddCommGroup W] [NormedSpace ℚ_[p] W]
  {ω η : Curvature p U} {F G : U → ℂ} {Λ : Submodule ℚ (Dual ℚ_[p] U)} {ε : ℝ}

theorem IsNilsequence.exists_countable_base (hF : IsNilsequence ω F) :
    ∃ Λ : Submodule ℚ (Dual ℚ_[p] U), (Λ : Set (Dual ℚ_[p] U)).Countable ∧ HasBase Λ ω F := by
  choose s hs using fun n : ℕ => (mem_iInf_finite _).1 (hasBase_iff.1 hF.hasBase (1 / (n + 1)) Nat.one_div_pos_of_nat)
  refine ⟨_, countable_span (Set.countable_iUnion fun n => (s n).countable_toSet), hasBase_iff.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine mem_of_superset (Filter.le_def.1 ?_ _ (hs n)) fun _ h y => (h y).trans hn.le
  exact le_iInf₂ fun ξ hξ => le_iInf fun _ => iInf₂_le ξ (Submodule.subset_span (Set.mem_iUnion.2 ⟨n, hξ⟩))

theorem IsNilsequence.exists_kernel (hF : IsNilsequence (0 : Curvature p U) F) (h : HasBase Λ 0 F) (hε : 0 < ε) :
    ∃ K, IsKernel Λ K ∧ supNorm F ≤ ‖mean fun y => K y * F y‖ + ε := by
  obtain ⟨z, hz⟩ := exists_lt_of_lt_ciSup (sub_lt_self (supNorm F) (half_pos hε))
  obtain ⟨K, hK, h⟩ := hF.exists_kernel_at h z (half_pos hε)
  exact ⟨K, hK, by linarith⟩

theorem norm_twist_character_le [Fintype I] (a : I → ℂ) (ξ : I → Dual ℚ_[p] U) (z : AddChar (Dual ℚ_[p] U) ℂ)
    (hz : ∀ ξ, ‖z ξ‖ = 1) {C : ℝ} (h : ∀ y, ‖∑ i, a i * character (ξ i) y‖ ≤ C) : ‖∑ i, z (ξ i) * a i‖ ≤ C := by
  classical
  refine norm_twist_le a ξ z hz fun n ζ => HasMean.norm_le
    (f := fun y => (∑ i, a i * character (ξ i) y) ^ n * conj (character ζ y)) ?_ (hasMean_const _) fun y => ?_
  · refine (HasMean.sum (s := .univ) fun (f : Fin n → I) _ =>
      (hasMean_character_mul_conj (∑ k, ξ (f k)) ζ).const_mul (∏ k, a (f k))).congr (fun y => ?_) ?_
    · simp only [Fintype.sum_pow, Finset.sum_mul, Finset.prod_mul_distrib, character, LinearMap.sum_apply, addChar_sum,
        mul_assoc]
    · simp only [Finset.sum_filter, mul_ite, mul_one, mul_zero]
  · simpa using pow_le_pow_left₀ (norm_nonneg _) (h y) n

theorem exists_character_near (z : AddChar (Dual ℚ_[p] U) ℂ) (hz : ∀ ξ, ‖z ξ‖ = 1) (s : Finset (Dual ℚ_[p] U))
    (hε : 0 < ε) : ∃ y, ∀ ξ ∈ s, ‖z (-ξ) * character ξ y - 1‖ ≤ ε := by
  by_contra! h
  have key {w : ℂ} (hw : ‖w‖ = 1) : ‖w + 1‖ ≤ 2 - ‖w - 1‖ ^ 2 / 4 := by
    have := parallelogram_law_with_norm ℝ w 1
    rw [hw, norm_one] at this
    nlinarith [sq_nonneg (‖w + 1‖ - 2)]
  have := norm_twist_character_le (I := s ⊕ s) (Sum.elim (fun ξ => z (-ξ.1)) 1) (Sum.elim (·.1) 0) z hz
    (C := 2 * s.card - ε ^ 2 / 4) fun y => ?_
  · have h2 : 2 * (s.card : ℝ) ≤ 2 * s.card - ε ^ 2 / 4 := by
      simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← AddChar.map_add_eq_mul, add_neg_cancel,
        Pi.zero_apply, Pi.one_apply, AddChar.map_zero_eq_one, mul_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, nsmul_eq_mul, ← two_mul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast] using this
    linarith [pow_pos hε 2]
  obtain ⟨ξ, hξ, hlt⟩ := h y
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Pi.one_apply, zero_character, mul_one,
    ← Finset.sum_add_distrib]
  refine (norm_sum_le_of_le _ fun ζ _ => key (by rw [norm_mul, hz, norm_character, one_mul])).trans ?_
  rw [Finset.sum_sub_distrib]
  refine sub_le_sub (by simp [mul_comm])
    (le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ ⟨ξ, hξ⟩)))
  gcongr

theorem exists_filter_near (w : Dual ℚ_[p] U →ₗ[ℚ] ℚ_[p]) : ∃ l : Filter (U × Dual ℚ (Dual ℚ_[p] U)), l.NeBot ∧
    ∀ ξ, Tendsto (fun n => (n.2 ξ : ℝ)) l (𝓝 0) ∧ ∀ᶠ n in l, n.2 ξ ∈ awayInt p ∧ ‖ξ n.1 - w ξ - n.2 ξ‖ ≤ 1 := by
  classical
  choose y hy using fun q : Finset (Dual ℚ_[p] U) × ℕ =>
    exists_character_near ((stdChar p).compAddMonoidHom w.toAddMonoidHom) (fun _ => norm_stdChar_eq_one _) q.1
      (Nat.one_div_pos_of_nat (n := q.2))
  obtain ⟨γ, hγ⟩ := exists_lift (l := atTop ×ˢ atTop) (fun q => LinearMap.applyₗ' ℚ (y q) - w) fun ξ => by
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ?_ (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_snd))
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop {ξ})] with q hq
    have := hy q ξ (hq (Finset.mem_singleton_self ξ))
    rwa [AddChar.compAddMonoidHom_apply, character, ← AddChar.map_add_eq_mul, map_neg, neg_add_eq_sub] at this
  refine ⟨map (fun q => (y q.2, γ q)) (atTop.curry (atTop ×ˢ atTop)), NeBot.map ?_ _, hγ⟩
  rw [← frequently_true_iff_neBot, frequently_curry_iff]
  exact .of_forall fun _ => .of_forall fun _ => trivial

theorem IsIsotropic.exists_frequently (hω : IsIsotropic ω) {v : Dual ℚ (Dual ℚ_[p] U)} (hv : ∀ ξ ∈ Λ, v ξ = 0)
    {P : U × Dual ℚ (Dual ℚ_[p] U) → Prop} (hP : ∀ᶠ n in bohr ⊤, P n) (x : ℚ_[p]) :
    ∃ C, ∀ a, C < ‖contract v ω a‖ → ∃ᶠ n in bohr Λ, P n ∧ stdChar p (contract n.2 ω a) = stdChar p x := by
  choose l hl h using fun t : ℚ_[p] => exists_filter_near (v.smulRight t)
  simp only [LinearMap.smulRight_apply, Rat.smul_def] at h
  have h₁ : Tendsto id ((𝓝 0).bind l) (bohr ⊤) := tendsto_bohr.2 fun ξ _ =>
    ⟨fun u hu => (mem_bind' (m := l)).2 (univ_mem' fun t => (h t ξ).1 hu), eventually_bind.2 <| by
      filter_upwards [((continuous_const_mul (v ξ : ℚ_[p])).tendsto 0).norm.eventually_le_const (u := 1) (by simp)]
        with t ht
      refine (h t ξ).2.mono fun n hn => ⟨hn.1, ?_⟩
      have := (Padic.nonarchimedean _ _).trans (max_le hn.2 ht)
      rwa [sub_right_comm, sub_add_cancel] at this⟩
  have h₂ (t) : Tendsto id (l t) (bohr Λ) := tendsto_bohr.2 fun ξ hξ => by simpa [hv ξ hξ] using h t ξ
  have h₃ (t a) (η : Curvature p U) :
      Tendsto (fun n => Nil.value n.1 a η - contract v η a * t - contract n.2 η a) (l t) (𝓝 0) := by
    induction η using TensorProduct.inductionOn with
    | tmul ξ ζ =>
      have : Tendsto (fun n => ξ n.1 - v ξ * t - n.2 ξ) (l t) (𝓝 0) := tendsto_of_rat_mul fun r =>
        (h t (r • ξ)).2.mono fun n hn => by simpa [mul_sub, Rat.smul_def, mul_assoc] using hn.2
      simpa [sub_mul, Rat.smul_def, mul_right_comm _ t] using this.mul_const (ζ a)
    | add _ _ h₁ h₂ => simpa [add_sub_add_comm, add_mul] using h₁.add h₂
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1 (eventually_bind.1 (h₁.eventually hP))
  refine ⟨‖x‖ / δ, fun a ha => (h₂ (-x / contract v ω a)).frequently (Eventually.frequently ?_)⟩
  have h0 : 0 < ‖contract v ω a‖ := lt_of_le_of_lt (by positivity) ha
  refine (hd (by simpa using (div_lt_comm₀ hδ h0).1 ha)).and ?_
  filter_upwards [(h₃ (-x / contract v ω a) a ω).norm.eventually_le_const (u := 1) (by simp)] with n hn
  rw [hω.value, mul_div_cancel₀ _ (norm_pos_iff.1 h0), zero_sub, neg_neg] at hn
  exact (stdChar_eq_of_norm_sub_le hn).symm

theorem IsNilsequence.exists_decay (hF : IsNilsequence ω F) (h0 : F ≠ 0) (h : ¬ support ω ≤ Λ) :
    ∃ ξ : Dual ℚ_[p] U, ξ ≠ 0 ∧ ∀ ε > 0, ∃ C, ∀ a, C < ‖ξ a‖ → ∀ K, IsKernel Λ K →
      ‖mean fun y => K y * (F (y + a) * conj (F y))‖ ≤ ε := by
  have hω := hF.isotropic h0
  obtain ⟨_, ⟨γ, rfl⟩, hγ⟩ := Set.not_subset.1 h
  obtain ⟨v, hv, hΛ⟩ := Submodule.exists_le_ker_of_notMem hγ
  refine ⟨contract v ω, fun hc => hv ?_, fun ε hε => ?_⟩
  · rw [LinearMap.flip_apply, ← contract_comm, hω.comm, map_neg, hc, neg_zero, map_zero]
  obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm ℚ_[p]
  have hc : 0 < ‖1 - stdChar p x‖ := norm_sub_pos_iff.2 (Ne.symm (mt stdChar_eq_one_iff_norm_le.1 hx.not_ge))
  obtain ⟨B, hB⟩ := hF.bounded
  obtain ⟨δ, hδ, hd⟩ := exists_pos_mul_lt (mul_pos hc hε) (B * B + 2 * B)
  refine (hω.exists_frequently (fun _ h => hΛ h) (hasBase_iff.1 hF.hasBase δ hδ) x).imp fun C hC a ha K hK => ?_
  obtain ⟨n, ⟨h₁, h₂⟩, h₃⟩ := ((hC a ha).and_eventually (hasBase_iff.1 hK.hasBase δ hδ)).exists
  have hm := (hK.nil.zero_mul ((hF.translate a).mul_star hF)).hasMean
  have := ((hm.translate n.1).sub (hm.const_mul (stdChar p x))).norm_le
    ((hasMean_const (δ * (B * B))).add (hK.hasMean.const_mul (1 * (δ * B + B * δ)))) fun y => ?_
  · rw [← one_sub_mul, norm_mul] at this
    exact le_of_mul_le_mul_left (by linarith) hc
  have he := weyl_mul ω (-ω) (fun y => F (y + a)) (fun y => conj (F y)) n y
  rw [add_neg_cancel, weyl_zero, weyl_star, weyl_translate, h₂] at he
  have hs {w : ℂ} {r : ℝ} (h : ‖w‖ ≤ r) : ‖conj w‖ ≤ r := by rwa [Complex.norm_conj]
  refine le_of_eq_of_le (congrArg _ ?_) (norm_add_le_of_le
    (norm_mul_le_of_le (h₃ y) (norm_mul_le_of_le (hB (y + n.1 + a)) (hs (hB (y + n.1)))))
    (norm_mul_le_of_le (norm_mul_le_of_le (norm_stdChar_eq_one x).le (norm_add_le_of_le
      (norm_mul_le_of_le (h₁ (y + a)) (hs ((norm_weyl ω F n y).trans_le (hB _))))
      (norm_mul_le_of_le (hB (y + a)) (hs (h₁ y))))) (le_refl ‖K y‖)))
  rw [weyl_zero, map_sub]
  linear_combination K y * he

end MainClauses.AnabelianReciprocity.Forms.Theta.Nil
