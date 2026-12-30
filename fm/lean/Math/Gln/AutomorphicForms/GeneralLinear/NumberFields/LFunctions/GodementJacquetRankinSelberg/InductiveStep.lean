import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.Lemmas

open Matrix MeasureTheory Filter
open scoped Classical Topology

noncomputable section
namespace WeightedShifting
namespace ElementaryMatrixInduction
variable {F : Type} [NormedField F] {n j : ℕ}

theorem elem_apply (i k : ℕ) (z : F) (a b : Fin n) : elem n i k z a b = (if a = b then 1 else 0) + if a.val = i ∧ b.val = k then z else 0 := by
  simp [elem, one_apply]
theorem mul_elem (x : Mx n F) {i : ℕ} (hi : i < n) (k : ℕ) (z : F) (a b : Fin n) :
    mul x (elem n i k z) a b = x a b + if b.val = k then x a ⟨i, hi⟩ * z else 0 := by
  rw [elem, mul_add, mul_one, Pi.add_apply, Pi.add_apply, mul_apply, Finset.sum_eq_single ⟨i, hi⟩ (fun l _ hl => by simp [Fin.val_ne_of_ne hl]) (by simp)]
  simp
theorem elem_add {i k : ℕ} (hi : i < n) (h : i ≠ k) (y z : F) : mul (elem n i k y) (elem n i k z) = elem n i k (y + z) := by
  ext a b
  simp only [mul_elem _ hi, elem_apply, Fin.ext_iff, h]
  by_cases a.val = i <;> by_cases b.val = k <;> simp [*]
theorem elem_zero (i k : ℕ) : elem n i k (0 : F) = one := by
  ext a b; simp [elem]
theorem norm_elem (i k : ℕ) (z : F) : ‖elem n i k z - one‖ ≤ ‖z‖ := (norm_le_iff (norm_nonneg _)).2 fun a b => by
  simp only [elem, add_sub_cancel_left]; split_ifs <;> simp
theorem level_elem {i k : ℕ} (hi : i < n) (h : i ≠ k) {t : ℝ} {W : Mx n F → ℂ} (hW : Level t W) (x : Mx n F) {y z : F} (e : ‖y - z‖ ≤ t) :
    W (mul x (elem n i k y)) = W (mul x (elem n i k z)) := by
  rw [← hW _ ((norm_elem i k _).trans e) (mul x (elem n i k z)), mul_assoc, elem_add hi h, add_sub_cancel]
theorem det_elem (k : ℕ) (z : F) : (of (elem n 0 (k + 1) z)).det = 1 := Unipotent.det fun a b h => by
  have : ¬(a.val = 0 ∧ b.val = k + 1) := by omega
  simp [elem_apply, this]
theorem sharp_elem {k k' : ℕ} (h : k + k' + 2 = n) (z : F) : sharp (elem n 0 (k + 1) (-z)) = elem n (k' + 1) 0 z := by
  have : (of (elem n 0 (k + 1) (-z)))⁻¹ = of (elem n 0 (k + 1) z) :=
    inv_eq_right_inv (by rw [← of_mul, elem_add (by omega) (by omega), neg_add_cancel, elem_zero, of_one])
  subst h
  ext a b
  simp only [sharp, this, of_apply, elem_apply, neg_inj, eq_comm (a := a)]
  congr 1
  refine if_congr ?_ rfl rfl
  simp only [Fin.val_neg, Fin.ext_iff, Fin.val_zero]
  split_ifs <;> first | omega | simp [*]
theorem firstCol_snoc (h : j + 1 < n) (c : Fin (j + 1) → F) (z : F) :
    firstCol n (Fin.snoc c z : Fin (j + 2) → F) = mul (firstCol n c) (elem n (j + 1) 0 z) := by
  ext a b
  simp only [mul_elem _ h, firstCol, Fin.ext_iff, Fin.snoc]
  split_ifs <;> first | contradiction | omega | simp [Fin.castLT]
theorem firstCol_elem (h : j + 1 < n) (c : Fin (j + 1) → F) (z : F) :
    ∃ u, Unipotent u ∧ above u = c (Fin.last j) * z ∧ mul (firstCol n c) (elem n 0 (j + 1) z) = mul u (firstCol n c) := by
  refine ⟨one + fun a b => if b.val = j + 1 then firstCol n c a ⟨0, by omega⟩ * z else 0, fun a b hb => ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, one_apply, firstCol]
    split_ifs <;> first | omega | simp
  · unfold above
    rw [Finset.sum_eq_single ⟨j, by omega⟩ (fun a _ ha => Finset.sum_eq_zero fun b _ => ?_) (by simp),
      Finset.sum_eq_single ⟨j + 1, h⟩ (fun b _ hb => by simp [(Fin.val_ne_of_ne hb).symm]) (by simp)]
    · simp [one_apply, firstCol, Fin.last]
    · have := Fin.val_ne_of_ne ha
      simp only [Pi.add_apply, one_apply, Fin.ext_iff] at this ⊢
      split_ifs <;> first | omega | simp
  · ext a b
    rw [mul_elem _ (by omega), add_mul, one_mul, Pi.add_apply, Pi.add_apply, mul_apply, Finset.sum_eq_single ⟨j + 1, h⟩ (fun l _ hl => by simp [Fin.val_ne_of_ne hl]) (by simp)]
    congr 1
    generalize firstCol n c a _ = y
    simp only [firstCol, Fin.ext_iff]
    split_ifs <;> first | omega | simp
theorem exists_product {ν ν' : Mx n F →₀ ℂ} (h : Special ν) (h' : Special ν') : ∃ ρ, Special ρ ∧ ∀ f : Mx n F → Mx n F, (∀ a b, f (mul a b) = mul (f a) (f b)) →
    ∀ W, act (ρ.mapDomain f) W = act (ν.mapDomain f) (act (ν'.mapDomain f) W) := by
  refine ⟨∑ a ∈ ν.support, ∑ b ∈ ν'.support, Finsupp.single (mul a b) (ν a * ν' b), fun k hk => ?_, fun f hf W => ?_⟩
  · rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at hk
    obtain ⟨a, ha, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    rw [Finsupp.finsetSum_apply] at hk
    obtain ⟨b, hb, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    rw [(Finsupp.single_apply_ne_zero.1 hk).1, of_mul, det_mul, h a ha, h' b hb, _root_.mul_one]
  · rw [act_mapDomain, ← Finsupp.linearCombination_apply]
    simp only [map_sum, Finsupp.linearCombination_single, act_mapDomain]
    ext x
    simp [Finsupp.sum, right, hf, mul_assoc, _root_.mul_assoc, Finset.mul_sum]

variable [IsUltrametricDist F] [ProperSpace F] [MeasurableSpace F] [BorelSpace F] {μ : Measure F} {ψ : AddChar F ℂ} {δ : Fˣ}
theorem exists_sum (H : IsSelfDual μ ψ δ) (R : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ m : F →₀ ℂ, ∀ φ : F → ℂ, (∀ y z, ‖y - z‖ ≤ t → φ y = φ z) → (m.sum fun z a => a * φ z) = ∫ z in {z | ‖z - 0‖ ≤ R}, φ z ∂μ := by
  have := H.haar
  let r (z : F) : F := Classical.epsilon (· ∈ Metric.closedBall z t)
  have r1 z : r z ∈ Metric.closedBall z t := Classical.epsilon_spec (p := (· ∈ Metric.closedBall z t)) ⟨z, Metric.mem_closedBall_self ht.le⟩
  have r2 y z (h : y ∈ Metric.closedBall z t) : r y = r z := by simp only [r, IsUltrametricDist.closedBall_eq_of_mem h]
  have r3 : IsLocallyConstant r := (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
    filter_upwards [Metric.closedBall_mem_nhds z ht] with y hy using r2 y z hy
  have K : IsCompact {z : F | ‖z - 0‖ ≤ R} := by simpa only [Metric.closedBall, dist_eq_norm] using isCompact_closedBall (0 : F) R
  obtain ⟨S, -, hS⟩ := K.elim_nhds_subcover (fun z => Metric.closedBall z t) fun z _ => Metric.closedBall_mem_nhds z ht
  refine ⟨∑ b ∈ S.image r, Finsupp.single b (∫ z in {z | ‖z - 0‖ ≤ R}, (if b = r z then 1 else 0) ∂μ), fun φ hφ => ?_⟩
  refine (Finsupp.linearCombination_apply ℂ (v := φ) _).symm.trans ?_
  simp only [map_sum, Finsupp.linearCombination_single, smul_eq_mul, ← integral_mul_const]
  refine (integral_finsetSum _ fun b _ => (r3.comp fun y => (if b = y then (1 : ℂ) else 0) * φ b).continuous.continuousOn.integrableOn_compact K).symm.trans ?_
  refine setIntegral_congr_fun K.measurableSet fun z hz => ?_
  obtain ⟨s, hs, h⟩ := Set.mem_iUnion₂.1 (hS hz)
  have : r z ∈ S.image r := Finset.mem_image.2 ⟨s, hs, (r2 z s h).symm⟩
  simp only [Function.comp, ite_mul, _root_.one_mul, zero_mul, Finset.sum_ite_eq', this, ite_true]
  exact hφ _ _ (by simpa [dist_eq_norm] using r1 z)
omit [IsUltrametricDist F] in
theorem exists_snoc (H : IsSelfDual μ ψ δ) (m : ℕ) : ∃ e : F × (Fin m → F) ≃ᵐ (Fin (m + 1) → F),
    MeasurePreserving e (μ.prod (vec μ m)) (vec μ (m + 1)) ∧ ∀ p, e p = Fin.snoc p.2 p.1 := by
  have := H.haar
  exact ⟨_, (measurePreserving_piFinSuccAbove (fun _ => μ) (Fin.last m)).symm, fun p => by simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]⟩
theorem step (H : IsSelfDual μ ψ δ) (T : Tests n μ ψ δ) (S : Support n μ ψ⁻¹) (X : BoxIntegral n μ ψ⁻¹ δ) {j' : ℕ} (hj : j + 1 + j' + 2 = n) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ ν : Mx n F →₀ ℂ, Special ν ∧ (∀ W, Whittaker μ ψ t W → rankin μ (j + 1) (act ν W) = rankin μ j W) ∧
      ∀ W, Whittaker μ ψ⁻¹ t W → rankin μ j' (act (ν.mapDomain sharp) W) = rankin μ (j' + 1) W := by
  have := H.haar
  obtain ⟨B, hB, -⟩ := S (j' + 1) (by omega) t ht
  obtain ⟨a, ha⟩ := H.exists_large (max B (‖δ.val‖ / t))
  obtain ⟨m, hm⟩ := exists_sum H ‖a.val‖ ht.1
  have a0 : 0 < ‖a.val‖ := norm_pos_iff.2 a.ne_zero
  have d0 : 0 < ‖δ.val‖ := norm_pos_iff.2 δ.ne_zero
  refine ⟨m.mapDomain fun z => elem n 0 (j + 2) (-z), fun h hh => ?_, fun W hW => ?_, fun W hW => ?_⟩
  · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hh)
    exact det_elem _ _
  · have := H.haarVec (j + 1)
    obtain ⟨e, he, e1⟩ := exists_snoc H (j + 1)
    have k (y : F) (c : Fin (j + 1) → F) : act (m.mapDomain fun z => elem n 0 (j + 2) (-z)) W (firstCol n (Fin.snoc c y : Fin (j + 2) → F)) =
        {x | ‖x‖ ≤ ‖(δ / a).val‖}.indicator (fun _ => ((‖a.val‖ / √‖δ.val‖ : ℝ) : ℂ)) y * W (firstCol n c) := by
      have (z : F) : W (mul (firstCol n (Fin.snoc c y : Fin (j + 2) → F)) (elem n 0 (j + 2) (-z))) = ψ (z * -y) * W (firstCol n (Fin.snoc c y : Fin (j + 2) → F)) := by
        obtain ⟨u, u1, u2, u3⟩ := firstCol_elem (n := n) (by omega) (Fin.snoc c y : Fin (j + 2) → F) (-z)
        rw [u3, (hW _).left u _ u1 le_rfl, u2]; simp [mul_comm]
      rw [act_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [_root_.add_mul]),
        hm _ fun y z h => level_elem (by omega) (by omega) (hW 0).level _ (by rwa [neg_sub_neg, norm_sub_rev])]
      simp only [this, integral_mul_const, T.ball, Set.indicator_apply, Set.mem_ofPred_eq, Units.val_div_eq_div_val, norm_div, le_div_iff₀' a0, norm_mul, norm_neg]
      split_ifs with h
      · rw [firstCol_snoc (by omega), (hW 0).level _ ((norm_elem _ _ _).trans ?_)]
        · simp
        · have := (div_lt_iff₀ ht.1).1 ((le_max_right _ _).trans_lt ha)
          exact le_of_mul_le_mul_left (h.trans this.le) a0
      · simp
    unfold rankin
    rw [← he.integral_comp']
    simp only [e1, k]
    rw [integral_prod_mul _ fun c => W (firstCol n c), integral_indicator_const _ (isClosed_le continuous_norm continuous_const).measurableSet, H.ball,
      Complex.real_smul, ← Complex.ofReal_mul, Units.val_div_eq_div_val, norm_div, div_mul_div_comm, div_mul_cancel₀ _ a0.ne', Real.mul_self_sqrt d0.le, div_self d0.ne']
    simp
  · have := H.haarVec (j' + 1)
    obtain ⟨e, he, e1⟩ := exists_snoc H (j' + 1)
    obtain ⟨ε, hε, b⟩ := X (j' + 1) (by omega) t ht
    obtain ⟨_, b⟩ := b _ (H.exists_small hε).choose_spec.le
    unfold rankin
    rw [← he.integral_comp', integral_prod_symm (fun p => W (firstCol n (e p))) (he.integrable_comp_of_integrable (b W (.inl hW)).1)]
    refine integral_congr_ae (.of_forall fun c => ?_)
    beta_reduce
    rw [← Finsupp.mapDomain_comp, act_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [_root_.add_mul])]
    simp only [Function.comp, sharp_elem hj, e1]
    rw [hm _ fun y z h => level_elem (by omega) (by omega) (hW 0).level _ h]
    simp only [← firstCol_snoc (show j' + 1 < n by omega)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => hB W _ hW ?_
    refine ((le_max_left _ _).trans_lt ha).trans_le (le_trans ?_ (norm_le_pi_norm _ (Fin.last _)))
    exact le_of_lt (by simpa using hz)

end ElementaryMatrixInduction
open ElementaryMatrixInduction

theorem s_functions (h1 : St_basic) (h2 : TestFunctionProperties) (h4 : St_support) (h5 : St_transform) (h6 : St_box) (h9 : St_dual) : St_functions := by
  intro F _ _ _ _ _ μ ψ δ n H hn j j' hj t ht
  have B : Basic n μ ψ δ := h1 F μ ψ δ n H hn
  have B' : Basic n μ ψ⁻¹ δ := h1 F μ ψ⁻¹ δ n B.inv hn
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · obtain ⟨ε, hε, b⟩ := h6 F μ ψ δ n H hn j (by omega) t ht
    obtain ⟨ε', hε', b'⟩ := h6 F μ ψ⁻¹ δ n B.inv hn j' (by omega) t ht
    obtain ⟨e, he⟩ := H.exists_small (lt_min hε hε')
    obtain ⟨_, b⟩ := b e (he.le.trans (min_le_left _ _))
    obtain ⟨_, b'⟩ := b' e (he.le.trans (min_le_right _ _))
    obtain ⟨t0, tr⟩ := h5 F μ ψ δ n H hn e j j' hj
    refine ⟨_, t0, fun h hh => ?_, fun W hW => ?_, fun W hW => ?_⟩
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hh)]; simp
    · simpa using (b W (.inl hW)).2
    · simpa [tr, sharp_one] using (b' W (.inl hW)).2
  induction j generalizing j' with
  | zero => exact (show n - 2 = j' by omega) ▸ h9 F μ ψ δ n H hn (by omega) t ht Φ hΦ
  | succ j ih =>
    obtain ⟨ν, hν, m, m'⟩ := ih (j' + 1) (by omega)
    obtain ⟨t', ⟨l, l'⟩, ht'⟩ := (((B.act ν id (fun h hh => by simp [hν h hh]) ht.1).and
      (B'.act ν sharp (fun h hh => by simp [det_sharp, hν h hh]) ht.1)).and eventually_Ioo).exists
    obtain ⟨ν₁, hν₁, s, s'⟩ := step H (h2 F μ ψ δ n H hn) (h4 F μ ψ⁻¹ δ n B.inv hn) (h6 F μ ψ⁻¹ δ n B.inv hn) hj ht'
    obtain ⟨ρ, hρ, p⟩ := exists_product hν₁ hν
    have p' := p id fun _ _ => rfl
    simp only [Finsupp.mapDomain_id] at p' l
    exact ⟨ρ, hρ, fun W hW => by rw [p', s _ fun L => l L W (hW L), m W hW], fun W hW => by rw [p _ sharp_mul, s' _ fun L => l' L W (hW L), m' W hW]⟩

end WeightedShifting
