import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LogarithmicDerivatives.SimplePoleForms

namespace AbsoluteGrothendieck.CrossedProductTowers.LogarithmicDerivatives
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial
noncomputable section
variable {k : Type} [NormedField k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]

theorem co_poly {g : RatFunc k} {m : ℕ} (h : ∀ α : k, g ∈ cutFin (X - C α) (irreducible_X_sub_C α).prime)
    (hd : g = 0 ∨ g.intDegree ≤ m) : ∃ q : k[X], q.natDegree ≤ m ∧ g = algebraMap k[X] (RatFunc k) q := by
  have h1 : g.denom = 1 := by
    by_contra hne
    have h2 : g.denom.degree ≠ 0 := fun h0 => hne ((RatFunc.monic_denom g).degree_le_zero_iff_eq_one.1 h0.le)
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ h2
    exact h α (dvd_iff_isRoot.2 hα)
  have h3 : g = algebraMap k[X] (RatFunc k) g.num := by
    conv_lhs => rw [← RatFunc.num_div_denom g, h1, map_one, div_one]
  refine ⟨g.num, ?_, h3⟩
  rcases hd with rfl | hd
  · simp
  · rw [h3, RatFunc.intDegree_polynomial] at hd
    exact_mod_cast hd

theorem inftyValuation_le_exp_iff_intDegree_le [DecidableEq (RatFunc k)] (g : RatFunc k) (m : ℤ) :
    RatFunc.inftyValuation k g ≤ WithZero.exp m ↔ g = 0 ∨ g.intDegree ≤ m := by
  by_cases h : g = 0
  · simp [h]
  · rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_nonzero _ h, WithZero.exp_le_exp]
    simp [h]

theorem inftyValuation_C_mul_TT_le_exp [DecidableEq (RatFunc k)] (m : ℕ) (c α : k) :
    RatFunc.inftyValuation k (RatFunc.C c * TT m α) ≤ WithZero.exp (m : ℤ) := by
  rw [map_mul]
  have h1 : RatFunc.inftyValuation k (RatFunc.C c) ≤ 1 := by
    by_cases hc : c = 0
    · simp [hc]
    · exact (RatFunc.inftyValuation.C k hc).le
  refine (mul_le_of_le_one_left' h1).trans (Valuation.map_add_le _ ?_ ?_)
  · rw [inftyValuation_le_exp_iff_intDegree_le, X_sub_C_eq_algebraMap_polynomial, RatFunc.intDegree_inv, RatFunc.intDegree_polynomial]
    right
    omega
  · rw [inftyValuation_le_exp_iff_intDegree_le, RatFunc.intDegree_polynomial]
    exact Or.inr (by exact_mod_cast co_tau_deg m α)

theorem co_TT_norm {CC : Type} [NormedField CC] (ψ : RatFunc k →+* CC) (hψ : ∀ c : k, ‖ψ (RatFunc.C c)‖ = ‖c‖)
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ c : k, δ ≤ ‖ψ RatFunc.X - ψ (RatFunc.C c)‖) (m : ℕ) (α : k) :
    ‖ψ (TT m α)‖ * max 1 ‖α‖ ^ m ≤ max 1 ‖ψ RatFunc.X‖ ^ (m + 1) / δ := by
  have h0 : 0 < ‖ψ RatFunc.X - ψ (RatFunc.C α)‖ := hδ.trans_le (h α)
  have hu : (1 : ℝ) ≤ max 1 ‖ψ RatFunc.X‖ ^ (m + 1) := one_le_pow₀ (le_max_left _ _)
  unfold TT tau
  split_ifs with ha
  · rw [map_zero, add_zero, map_inv₀, map_sub, norm_inv, max_eq_left ha, one_pow, mul_one, inv_eq_one_div]
    exact div_le_div₀ (by positivity) hu hδ (h α)
  push Not at ha
  have ha0 : α ≠ 0 := by rintro rfl; norm_num at ha
  set u := ψ RatFunc.X
  set a := ψ (RatFunc.C α) with hadef
  have hna : ‖a‖ = ‖α‖ := hψ α
  have ha1 : a ≠ 0 := by rw [← norm_ne_zero_iff, hna]; positivity
  have hua : u - a ≠ 0 := norm_pos_iff.1 h0
  have h1 : ψ ((RatFunc.X - RatFunc.C α)⁻¹ + algebraMap k[X] (RatFunc k)
      (C α⁻¹ * ∑ j ∈ Finset.range (m + 1), (C α⁻¹ * X) ^ j)) = (a⁻¹ * u) ^ (m + 1) / (u - a) := by
    simp only [map_add, map_inv₀, map_sub, map_mul, map_sum, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    have h2 := geom_sum_mul (a⁻¹ * u) (m + 1)
    rw [eq_div_iff hua, add_mul, inv_mul_cancel₀ hua, ← hadef]
    have h3 : a⁻¹ * a = 1 := inv_mul_cancel₀ ha1
    show 1 + (a⁻¹ * ∑ i ∈ Finset.range (m + 1), (a⁻¹ * u) ^ i) * (u - a) = _
    linear_combination h2 - (∑ i ∈ Finset.range (m + 1), (a⁻¹ * u) ^ i) * h3
  rw [h1, norm_div, norm_pow, norm_mul, norm_inv, hna, max_eq_right ha.le, div_mul_eq_mul_div]
  refine div_le_div₀ (by positivity) ?_ hδ (h α)
  have h3 : (‖α‖⁻¹ * ‖u‖) ^ (m + 1) * ‖α‖ ^ m = ‖α‖⁻¹ * ‖u‖ ^ (m + 1) := by
    have h4 : ‖α‖⁻¹ ^ m * ‖α‖ ^ m = 1 := by rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
    rw [mul_pow, pow_succ ‖α‖⁻¹]
    linear_combination (‖α‖⁻¹ * ‖u‖ ^ (m + 1)) * h4
  rw [h3]
  exact (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ ha.le)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)

theorem core : Core k M := by
  classical
  intro S
  obtain ⟨b, hb⟩ := exists_integral_basis_regularOffInfinity (k := k) (F := M)
  obtain ⟨K, m, hK, hm⟩ := exists_uniform_constants_of_monotone_finite Finset.univ (fun i K m => (∀ Q : Place k M, ¬ LiesOverInfty Q →
      ‖vl Q (b i)‖ ≤ K * max 1 ‖al Q‖ ^ m) ∧ ∀ m', m ≤ m' → ∀ Q : Place k M, LiesOverInfty Q →
      b i / algebraMap (RatFunc k) M RatFunc.X ^ m' ∈ Q.1)
    (fun i K K' m m' a1 a2 a3 h => ⟨fun Q hQ => co_mono a1 a2 a3 (h.1 Q hQ), fun m2 h2 => h.2 m2 (a3.trans h2)⟩)
    fun i => by
      obtain ⟨K, m, h1, h2⟩ := exists_norm_vl_le_mul_max_pow (co_bInt hb i)
      obtain ⟨m1, h3⟩ := exists_div_X_pow_mem_of_liesOverInfty (k := k) (b i)
      exact ⟨K, max m m1, h1, fun Q hQ => co_mono h1 le_rfl (le_max_left _ _) (h2 Q hQ),
        fun m' h => h3 m' ((le_max_right _ _).trans h)⟩
  let sp : M → Finset (Place k M) := fun f => 
    (ord_finite (k := k) f).toFinset.filter fun Q : Place k M => ¬ LiesOverInfty (k := k) Q
  have hsp : ∀ (f : M) (Q : Place k M), Q ∈ sp f ↔ ord Q f ≠ 0 ∧ ¬ LiesOverInfty Q := fun f Q => by simp [sp]
  let η : M → M := fun f => dx k M f / f - ∑ Q ∈ sp f, (ord Q f : k) • om b m Q
  let G : Set M := Set.range (fun x : Fin (m + 1) × _ => (RatFunc.X ^ (x.1 : ℕ) : RatFunc k) • b.traceDual x.2) ∪
    om b m '' (S.filter fun Q : Place k M => ¬ LiesOverInfty Q : Finset (Place k M))
  have hη : ∀ f, f ≠ 0 → (∀ P : Place k M, ¬ LiesOverInfty P → 0 ≤ formOrder₂ P (η f)) ∧ η f ∈ Submodule.span k G := by
    intro f hf
    have h1 := fun α => co_loc m hb hf (α := α) (sp f) (fun Q hQ => ((hsp f Q).1 hQ).2)
      fun Q hQ h0 => (hsp f Q).2 ⟨h0, not_liesOverInfty_of_liesOver hQ⟩
    refine ⟨fun P hP => co_reg hb (h1 _) (liesOver_X_sub_C_al_of_not_liesOverInfty hP), ?_⟩
    rw [co_expand b (η f)]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨q, hq, h2⟩ := co_poly (m := m) (fun α => h1 α i) (by
      rw [← inftyValuation_le_exp_iff_intDegree_le, mul_sub, map_sub, Finset.mul_sum, map_sum, ← mul_div_assoc]
      refine Valuation.map_sub_le _ ?_ (Valuation.map_sum_le _ fun Q _ => ?_)
      · rw [inftyValuation_le_exp_iff_intDegree_le]
        exact ((trA (b i) f hf).2 m ((hm i (Finset.mem_univ _)).2 m le_rfl)).imp id fun h => by omega
      · rw [mul_smul_comm, LinearMap.map_smul_of_tower, om, co_tr_sum, RatFunc.smul_eq_C_mul, ← mul_assoc, ← map_mul]
        exact inftyValuation_C_mul_TT_le_exp m _ _)
    rw [h2, q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hq), map_sum, Finset.sum_smul]
    refine Submodule.sum_mem _ fun j hj => ?_
    rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, ← RatFunc.smul_eq_C_mul, smul_assoc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨(⟨j, Finset.mem_range.1 hj⟩, i), rfl⟩))
  refine ⟨Submodule.span k G, fun f => η f + ∑ Q ∈ (sp f).filter (· ∈ S), (ord Q f : k) • om b m Q,
    FiniteDimensional.span_of_finite k ((Set.finite_range _).union ((Finset.finite_toSet _).image _)),
    fun h hh P hP => ?_, fun f hf => ⟨add_mem (hη f hf).2 (Submodule.sum_mem _ fun Q hQ => ?_), fun P hPS hP => ?_⟩,
    fun CC _ _ φ hφ ⟨δ, hδ, hd⟩ => ?_⟩
  · induction hh using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨⟨j, i⟩, rfl⟩ | ⟨Q, hQ, rfl⟩
      · have : 0 ≤ formOrder₂ P ((RatFunc.X ^ (j : ℕ) : RatFunc k) • b.traceDual i) := by
          refine co_reg hb (fun l => ?_) (liesOver_X_sub_C_al_of_not_liesOverInfty hP)
          rw [mul_smul_comm, map_smul, Module.Basis.trace_mul_traceDual, smul_eq_mul, ← RatFunc.algebraMap_X]
          refine mul_mem (pow_mem (cutFin_algebraMap _ _) _) ?_
          split_ifs
          exacts [one_mem _, zero_mem _]
        exact ⟨le_trans (by omega) this, fun _ => this⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hQ
        have h3 := ordw_om_ge_neg_one_and_resF_om_eq_ite m hb h2 hP
        exact ⟨h3.1, fun h4 => h3.2.1 fun h5 => h4 (h5 ▸ h1)⟩
    | zero => simp [ordw_zero_eq_zero]
    | add x y _ _ hx hy => exact ⟨co_ge_add P (by omega) hx.1 hy.1, fun h => co_ge_add P le_rfl (hx.2 h) (hy.2 h)⟩
    | smul c x _ hx => exact ⟨co_ge_smul P (by omega) c hx.1, fun h => co_ge_smul P le_rfl c (hx.2 h)⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hQ
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨Q,
      Finset.mem_coe.2 (Finset.mem_filter.2 ⟨h2, ((hsp f Q).1 h1).2⟩), rfl⟩))
  · let r : M →ₗ[k] k := ⟨⟨placeResidue P, resF_add_eq P⟩, resF_smul_eq P⟩
    show r _ = _
    rw [map_add, map_sum]
    have h1 : r (η f) = 0 := dlog_resF_eq_zero_of_isRegularAt P ((regular_iff P _).2 ((hη f hf).1 P hP))
    rw [h1, zero_add, Finset.sum_eq_single P]
    · rw [map_smul]
      show _ * placeResidue P _ = _
      rw [(ordw_om_ge_neg_one_and_resF_om_eq_ite m hb hP hP).2.2, if_pos rfl, mul_one]
    · intro Q hQ hne
      rw [map_smul]
      show _ * placeResidue P _ = _
      rw [(ordw_om_ge_neg_one_and_resF_om_eq_ite m hb ((hsp f Q).1 (Finset.mem_filter.1 hQ).1).2 hP).2.2, if_neg hne.symm, mul_zero]
    · intro h
      have : ord P f = 0 := by
        by_contra h0
        exact h (Finset.mem_filter.2 ⟨(hsp f P).2 ⟨h0, hP⟩, hPS⟩)
      simp [this]
  · let ψ : RatFunc k →+* CC := φ.comp (algebraMap (RatFunc k) M)
    have hψC : ∀ c, ψ (RatFunc.C c) = φ (algebraMap k M c) := fun c => by
      rw [IsScalarTower.algebraMap_apply k (RatFunc k) M]; rfl
    have hT := co_TT_norm ψ (fun c => by rw [hψC, hφ]) hδ (fun c => by rw [hψC]; exact hd c) m
    refine ⟨∑ i, K * (max 1 ‖ψ RatFunc.X‖ ^ (m + 1) / δ) * ‖φ (b.traceDual i)‖, fun f ε hf hε h => ?_⟩
    have h1 : dx k M f / f - (η f + ∑ Q ∈ (sp f).filter (· ∈ S), (ord Q f : k) • om b m Q) =
        ∑ Q ∈ (sp f).filter (· ∉ S), (ord Q f : k) • om b m Q := by
      simp only [η]
      rw [← Finset.sum_filter_add_sum_filter_not (sp f) (· ∈ S)]
      ring
    rw [h1, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun Q hQ => ?_
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hQ
    have h4 := ((hsp f Q).1 h2).2
    rw [Algebra.smul_def, map_mul, norm_mul, hφ, mul_comm]
    refine mul_le_mul ?_ (h Q h3 h4) (norm_nonneg _) (by positivity)
    rw [om, map_sum]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [Algebra.smul_def, map_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    show ‖ψ _‖ ≤ _
    rw [map_mul, norm_mul, hψC, hφ]
    calc _ ≤ K * max 1 ‖al Q‖ ^ m * ‖ψ (TT m (al Q))‖ :=
          mul_le_mul_of_nonneg_right ((hm i (Finset.mem_univ _)).1 Q h4) (norm_nonneg _)
      _ = K * (‖ψ (TT m (al Q))‖ * max 1 ‖al Q‖ ^ m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hT _) hK

end
end AbsoluteGrothendieck.CrossedProductTowers.LogarithmicDerivatives
