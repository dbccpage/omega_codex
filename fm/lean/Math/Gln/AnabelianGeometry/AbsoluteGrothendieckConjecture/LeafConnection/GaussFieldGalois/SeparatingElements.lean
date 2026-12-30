import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.GaussFieldGalois.MovedElements
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.GaussFieldGalois

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.TA AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem gl_cpt (C : Set (padicInertiaSubgroup p)) (hC : IsClosed C) (h : ∀ σ ∈ C, σ ∉ cyclotomicCharKer p) :
    ∀ᶠ ν : ℕ in atTop, ∀ σ ∈ C, ¬ cyclotomicCongrOne p ν σ := by
  obtain ⟨a, ha, h1⟩ := hC.isCompact.exists_forall_le'
    (f := fun σ : padicInertiaSubgroup p => ‖((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) - 1‖)
    (inertiaCyclotomicChar_cont.sub continuous_const).norm.continuousOn (a := 0) fun σ hσ =>
      norm_pos_iff.2 (sub_ne_zero.2 fun e => h σ hσ (MonoidHom.mem_ker.2 (Units.ext e)))
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p ha
  filter_upwards [eventually_ge_atTop k] with ν hν σ hσ hc
  exact absurd ((h1 σ hσ).trans (cyclotomicCongrOne_mono hν hc)) (not_le.2 hk)

theorem gl_cl_of_ker (ν : ℕ) {σ : padicInertiaSubgroup p} (h : σ ∈ cyclotomicCharKer p) : cyclotomicCongrOne p ν σ := by
  unfold cyclotomicCongrOne
  rw [MonoidHom.mem_ker.1 h, Units.val_one, sub_self, norm_zero]
  positivity

theorem gl_approx (U : Subgroup (padicInertiaSubgroup p)) (hU : IsOpen (U : Set (padicInertiaSubgroup p))) (x : ℂ_[p])
    (hx : ∀ σ ∈ U ⊓ cyclotomicCharKer p, σ • x = x) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (k : ℕ) (y : ℂ_[p]), (∀ σ ∈ U, cyclotomicCongrOne p k σ → σ • y = y) ∧ ‖x - y‖ ≤ δ := by
  have hp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < (p : ℝ) ^ 3 := pow_pos (by exact_mod_cast hp.pos) 3
  have hε : 0 < δ / (p : ℝ) ^ 3 := div_pos hδ hp0
  obtain ⟨k, hk⟩ := (gl_cpt ((U : Set (padicInertiaSubgroup p)) ∩ {σ | δ / (p : ℝ) ^ 3 ≤ ‖σ • x - x‖})
    ((U.isClosed_of_isOpen hU).inter (isClosed_le continuous_const
      (((continuous_padicAbsGalois_orbit x).comp continuous_subtype_val).sub continuous_const).norm)) (by
      rintro σ ⟨h1, h2⟩ h3
      have h4 : δ / (p : ℝ) ^ 3 ≤ ‖σ • x - x‖ := h2
      rw [hx σ ⟨h1, h3⟩, sub_self, norm_zero] at h4
      exact absurd hε (not_lt.2 h4))).exists
  obtain ⟨y, hy, hxy⟩ := AbsoluteGrothendieck.ConstantClassPlane.AxLemma₂.ax_lemma_isometry_group p ℂ_[p] (U ⊓ cyclotomicCongrSubgroup k : Subgroup (padicInertiaSubgroup p)) hp
    (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).norm_p (fun σ c => norm_inertia_smul (σ : padicInertiaSubgroup p) c) (by
      intro c ε hε
      obtain ⟨y, hy, hc⟩ := completedMaxUnramified_dense c ε hε
      obtain ⟨q, h0, h1, h2⟩ := (gl_isAlg _ _).2 hy
      exact ⟨y, (gl_isAlg _ _).1 ⟨q, h0, fun n σ => completedMaxUnramified_fix (σ : padicInertiaSubgroup p) _ (h1 n), h2⟩, hc⟩)
    x (δ / (p : ℝ) ^ 3) fun σ => by
      by_contra hn
      exact hk σ ⟨σ.2.1, (not_le.1 hn).le⟩ σ.2.2
  refine ⟨k, y, fun σ h1 h2 => hy ⟨σ, h1, h2⟩, ?_⟩
  rwa [mul_div_cancel₀ _ hp0.ne'] at hxy

theorem gl_separatedWeight (hp3 : 3 ≤ p) (U : Subgroup (padicInertiaSubgroup p)) [hN : U.Normal] (hU : IsOpen (U : Set (padicInertiaSubgroup p)))
    (η : ℝ) (hη : 0 < η) : ∀ᶠ ν : ℕ in atTop, ∀ τ, cyclotomicCongrOne p ν τ → τ ∉ U →
      ∃ x : ℂ_[p], (∀ σ ∈ U, cyclotomicCongrOne p ν σ → σ • x = x) ∧ ‖x‖ ≤ (p : ℝ) ^ η ∧ 1 ≤ ‖τ • x - x‖ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have : Finite (padicInertiaSubgroup p ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  suffices h : ∀ c : padicInertiaSubgroup p ⧸ U, ∀ᶠ ν : ℕ in atTop, ∀ τ, c.out⁻¹ * τ ∈ U → cyclotomicCongrOne p ν τ → τ ∉ U →
      ∃ x : ℂ_[p], (∀ σ ∈ U, cyclotomicCongrOne p ν σ → σ • x = x) ∧ ‖x‖ ≤ (p : ℝ) ^ η ∧ 1 ≤ ‖τ • x - x‖ by
    filter_upwards [eventually_all.2 h] with ν hν τ
    exact hν (τ : padicInertiaSubgroup p ⧸ U) τ (QuotientGroup.eq.1 (QuotientGroup.out_eq' _))
  intro c
  by_cases hn : ∃ n ∈ cyclotomicCharKer p, c.out⁻¹ * n ∈ U
  · obtain ⟨n, hn0, hn⟩ := hn
    have hu : ∀ τ, c.out⁻¹ * τ ∈ U → n⁻¹ * τ ∈ U := fun τ h => by
      convert U.mul_mem (U.inv_mem hn) h using 1
      group
    by_cases hnU : n ∈ U
    · exact Eventually.of_forall fun ν τ h1 _ h3 => absurd (by simpa using U.mul_mem hnU (hu τ h1)) h3
    obtain ⟨x, hx, hx1, hx2⟩ := exists_fixed_moved_by_cyclotomicCharKer hp3 U hU η hη n hn0 hnU
    obtain ⟨k, y, hy, hxy⟩ := gl_approx U hU x hx (1 / 2) one_half_pos
    filter_upwards [eventually_ge_atTop k] with ν hν τ h1 h2 _
    refine ⟨y, fun σ a b => hy σ a (cyclotomicCongrOne_mono hν b), ?_, ?_⟩
    · have e : y = x + -(x - y) := by ring
      rw [e]
      refine gl_add_le hx1 ?_
      rw [norm_neg]
      exact hxy.trans (le_trans (by norm_num) (Real.one_le_rpow hp1.le hη.le))
    · have hc : cyclotomicCongrOne p ν (n⁻¹ * τ) :=
        (cyclotomicCongrSubgroup ν).mul_mem ((cyclotomicCongrSubgroup ν).inv_mem (gl_cl_of_ker ν hn0)) h2
      have e : τ • y = n • y := by
        rw [← mul_inv_cancel_left n τ, inertia_mul_smul₂, hy _ (hu τ h1) (cyclotomicCongrOne_mono hν hc)]
      rw [e]
      by_contra hlt
      have e2 : n • x - x = (n • y - y) + (n • (x - y) + -(x - y)) := by rw [inertia_smul_sub₂]; ring
      have h5 : ‖n • (x - y) + -(x - y)‖ ≤ 1 / 2 :=
        gl_add_le (by rwa [norm_inertia_smul]) (by rwa [norm_neg])
      have h6 := IsUltrametricDist.norm_add_le_max (n • y - y) (n • (x - y) + -(x - y))
      rw [← e2] at h6
      exact absurd (hx2.trans h6) (not_le.2 (max_lt (not_le.1 hlt) (h5.trans_lt (by norm_num))))
  · filter_upwards [gl_cpt {τ | c.out⁻¹ * τ ∈ U}
      ((U.isClosed_of_isOpen hU).preimage (continuous_const_mul _)) fun σ h1 h2 => hn ⟨σ, h2, h1⟩]
      with ν hν τ h1 h2
    exact absurd h2 (hν τ h1)

theorem gl_red (i : ℕ) (Gs U : Subgroup (padicInertiaSubgroup p)) (hi : U.index ≠ 0) (c M ε : ℝ) (hc : 1 ≤ c) (hM : 0 ≤ M)
    (hs : ∀ τ ∈ Gs, τ ∉ U → ∃ x : ℂ_[p], (∀ σ ∈ Gs, σ ∈ U → σ • x = x) ∧ ‖x‖ ≤ c ∧ 1 ≤ ‖τ • x - x‖)
    (hb : ∀ (t : ℂ_[p]) (e : ℝ), (∀ σ ∈ Gs, ‖cyclotomicTwistAction i σ t - t‖ ≤ e) → ‖t‖ ≤ M * e)
    (o : ℂ_[p]) (ho : ∀ σ ∈ Gs, σ ∈ U → ‖cyclotomicTwistAction i σ o - o‖ ≤ ε) : ‖o‖ ≤ M * ε * c ^ U.index := by
  classical
  set K : Subgroup Gs := U.subgroupOf Gs with hK
  have hr : U.relIndex Gs ≤ U.index := by
    rw [← Subgroup.relIndex_top_right]
    exact Subgroup.relIndex_le_of_le_right le_top (by rwa [Subgroup.relIndex_top_right])
  have hr0 : U.relIndex Gs ≠ 0 := fun h =>
    hi (by rw [← Subgroup.relIndex_top_right]; exact Subgroup.relIndex_eq_zero_of_le_right le_top h)
  have : Finite (Gs ⧸ K) := Nat.finite_of_card_ne_zero hr0
  let _ : Fintype (Gs ⧸ K) := Fintype.ofFinite _
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (ho 1 Gs.one_mem U.one_mem)
  have hout : ∀ q : Gs ⧸ K, ((q.out : Gs) : Gs ⧸ K) = q := fun q => QuotientGroup.out_eq' q
  set q1 : Gs ⧸ K := ((1 : Gs) : Gs ⧸ K) with hq1
  have hmem1 : ∀ q : Gs ⧸ K, ((q.out : Gs) : padicInertiaSubgroup p) ∈ U ↔ q = q1 := by
    intro q
    rw [← Subgroup.mem_subgroupOf]
    conv_rhs => rw [← hout q, eq_comm, QuotientGroup.eq, inv_one, one_mul]
  set s : Gs ⧸ K → padicInertiaSubgroup p := fun q => ((q.out : Gs) : padicInertiaSubgroup p) with hsd
  have hbase : ∀ x : ℂ_[p], (∀ σ ∈ Gs, σ ∈ U → σ • x = x) →
      ‖∑ q, cyclotomicTwistAction i (s q) (o * x)‖ ≤ M * (ε * ‖x‖) := by
    intro x hx
    refine hb _ _ fun σ hσ => ?_
    set g : Gs := ⟨σ, hσ⟩
    set F : Gs ⧸ K → ℂ_[p] := fun q => cyclotomicTwistAction i (s q) (o * x) with hF
    have ht' : ∑ q, F q = ∑ q, F (g • q) :=
      (Fintype.sum_equiv (MulAction.toPerm g) (fun q => F (g • q)) F (fun q => rfl)).symm
    have e : cyclotomicTwistAction i σ (∑ q, F q) - ∑ q, F q = ∑ q, (cyclotomicTwistAction i σ (F q) - F (g • q)) := by
      rw [Finset.sum_sub_distrib, ← cyclotomicTwistAction_sum, ← ht']
    rw [e]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun q _ => ?_
    set u : Gs := ((g • q).out)⁻¹ * (g * q.out) with hudef
    have hu : u ∈ K := by
      apply QuotientGroup.eq.1
      rw [hout (g • q)]
      conv_lhs => rw [← hout q]
      exact MulAction.Quotient.smul_mk _ _ _
    have hgq : σ * s q = s (g • q) * (u : padicInertiaSubgroup p) := by
      rw [hudef, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_mul, mul_inv_cancel_left]
    simp only [hF]
    rw [← cyclotomicTwistAction_mul, hgq, cyclotomicTwistAction_mul, cyclotomicTwistAction_mul_of_fixed _ _ _ (hx _ u.2 hu), ← cyclotomicTwistAction_sub,
      norm_cyclotomicTwistAction, ← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (ho _ u.2 hu) (norm_nonneg _)
  have hx : ∀ q : Gs ⧸ K, ∃ x : ℂ_[p], (∀ σ ∈ Gs, σ ∈ U → σ • x = x) ∧ ‖x‖ ≤ c ∧
      (q ≠ q1 → 1 ≤ ‖s q • x - x‖) := by
    intro q
    by_cases h : q = q1
    · exact ⟨0, fun σ _ _ => map_zero (galoisExtendCompletion (σ : padicAbsGaloisGroup p)), by rw [norm_zero]; linarith, fun h' => absurd h h'⟩
    · obtain ⟨x, a, b, d⟩ := hs (s q) (q.out).2 fun h' => h ((hmem1 q).1 h')
      exact ⟨x, a, b, fun _ => d⟩
  choose X hX1 hX2 hX3 using hx
  have hind : ∀ T : Finset (Gs ⧸ K), ∀ x : ℂ_[p], (∀ σ ∈ Gs, σ ∈ U → σ • x = x) →
      ‖∑ q, cyclotomicTwistAction i (s q) (o * x) * ∏ a ∈ T, (s q • X a - s a • X a)‖ ≤
        M * (ε * ‖x‖) * c ^ T.card := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro x hx; simpa using hbase x hx
    | insert a T ha ih =>
      intro x hx
      have e : ∑ q, cyclotomicTwistAction i (s q) (o * x) * ∏ b ∈ insert a T, (s q • X b - s b • X b) =
          ∑ q, cyclotomicTwistAction i (s q) (o * (x * X a)) * ∏ b ∈ T, (s q • X b - s b • X b) +
          -(s a • X a) * ∑ q, cyclotomicTwistAction i (s q) (o * x) * ∏ b ∈ T, (s q • X b - s b • X b) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.prod_insert ha, ← mul_assoc o, cyclotomicTwistAction_mul_smul (s q) (o * x)]
        ring
      rw [e, Finset.card_insert_of_notMem ha, pow_succ]
      refine gl_add_le ((ih _ fun σ h1 h2 => by rw [inertia_smul_mul₂, hx σ h1 h2, hX1 a σ h1 h2]).trans ?_) ?_
      · rw [norm_mul]
        calc M * (ε * (‖x‖ * ‖X a‖)) * c ^ T.card ≤ M * (ε * (‖x‖ * c)) * c ^ T.card := by
              gcongr; exact hX2 a
          _ = _ := by ring
      · rw [norm_mul, norm_neg, norm_inertia_smul]
        calc _ ≤ c * (M * (ε * ‖x‖) * c ^ T.card) :=
              mul_le_mul (hX2 a) (ih x hx) (norm_nonneg _) (by linarith)
          _ = _ := by ring
  have h1 := hind (Finset.univ.erase q1) 1 fun σ _ _ => map_one (galoisExtendCompletion (σ : padicAbsGaloisGroup p))
  rw [Finset.sum_eq_single q1 (fun q _ hq => by
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hq, Finset.mem_univ q⟩) (sub_self _), mul_zero])
    (fun h => absurd (Finset.mem_univ _) h), norm_mul, norm_cyclotomicTwistAction, mul_one, norm_one, mul_one,
    norm_prod] at h1
  have h2 : 1 ≤ ∏ a ∈ Finset.univ.erase q1, ‖s q1 • X a - s a • X a‖ := by
    refine Finset.one_le_prod₀ fun a ha => ?_
    rw [hX1 a (s q1) (q1.out).2 ((hmem1 q1).2 rfl), norm_sub_rev]
    exact hX3 a (Finset.mem_erase.1 ha).1
  have h3 : (Finset.univ.erase q1).card ≤ U.index :=
    (Finset.card_le_univ _).trans (by rw [← Nat.card_eq_fintype_card]; exact hr)
  calc ‖o‖ ≤ _ := le_mul_of_one_le_right (norm_nonneg _) h2
    _ ≤ _ := h1
    _ ≤ M * ε * c ^ U.index := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc h3) (by positivity)

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.GaussFieldGalois
