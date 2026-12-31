import Gln.ArtinConjecture.AllFields.IwahoriLevel.UnipotentIntegralEquivariance
noncomputable section
open scoped Classical Pointwise Topology
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Loc.IwahoriSchwartzHecke
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {F : Type} [NormedField F] [IsUltrametricDist F] [ProperSpace F]
  {Λ : Type} [CommRing Λ] {U : Subgroup Fˣ} {g k : GL ι F} {C : Set (GL ι F)} {ε δ : ℝ} {a : ι → Fˣ}

theorem isCompact_iwahori₆ (hU : IsTame U) : IsCompact (iwahoriSubgroupWithDiagonal ι U : Set (GL ι F)) :=
  isCompact_maxCompact.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (isOpen_iwahori₈ hU)) (iwahori_le_maxCompact hU)

def Contr (ε : ℝ) (a : ι → Fˣ) : Prop := ∀ i j, j < i → ‖(a i : F) / a j‖ ≤ ε

theorem Contr.mono (h : Contr ε a) (e : ε ≤ δ) : Contr δ a := fun i j k => (h i j k).trans e

theorem exists_contr (hU : IsTame U) (h : 0 < ε) : ∃ a : ι → Fˣ, Contr ε a := by
  obtain ⟨x, hx⟩ := hU.nontrivial
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one h hx
  obtain ⟨r, hr⟩ : ∃ r : ι → ℕ, StrictMono r := ⟨_, Fin.val_strictMono.comp (monoEquivOfFin ι rfl).symm.strictMono⟩
  refine ⟨fun i => x ^ (l * r i), fun i j k => le_trans ?_ hl.le⟩
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (Units.ne_zero _))]
  simp only [Units.val_pow_eq_pow_val, norm_pow, ← pow_add]
  exact pow_le_pow_of_le_one (norm_nonneg _) hx.le (by have := hr k; nlinarith)

theorem Contr.conj_mem (hU : IsTame U) (h : Contr 1 a) (hg : g ∈ iwahoriSubgroupWithDiagonal ι U) (hl : ∀ i j, i < j → g.val i j = 0) :
    diag a * g * (diag a)⁻¹ ∈ iwahoriSubgroupWithDiagonal ι U := by
  have key : ∀ i j, ‖(diag a * g * (diag a)⁻¹).val i j‖ ≤ ‖g.val i j‖ := fun i j => by
    rw [conj_apply, norm_mul]
    rcases lt_trichotomy i j with k | rfl | k
    · simp [hl i j k]
    · simp
    · exact mul_le_of_le_one_left (norm_nonneg _) (h i j k)
  rw [mem_iwahori_iff₇ hU] at hg ⊢
  refine ⟨fun i j => (key i j).trans (hg.1 i j), fun i j k => (key i j).trans_lt (hg.2.1 i j k), fun i => ?_⟩
  rw [conj_apply, div_self (Units.ne_zero _), one_mul]; exact hg.2.2 i

theorem Meets.exists_lower (hU : IsTame U) (h : Meets g (k : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U)) :
    ∃ b ∈ iwahoriSubgroupWithDiagonal ι U, ∃ n ∈ unip ι F, (∀ i j, i < j → b.val i j = 0) ∧ g = k * b * n := by
  obtain ⟨n, hn, e⟩ := h
  obtain ⟨c, hc, e⟩ := mk_eq.1 e
  obtain ⟨b, hb, n', hn', hl, rfl⟩ := exists_lower_mul_unip hU hc
  exact ⟨b, hb, _, unip_mul hn' (unip_inv hn), hl, by rw [eq_mul_inv_of_mul_eq e]; group⟩

theorem exists_sep (hU : IsTame U) (hC : IsCompact C) : ∃ ε > 0, ∀ a : ι → Fˣ, Contr ε a → ∀ k ∈ C, ∀ k' ∈ C, ∀ g,
    Meets g ((k * diag a : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) → Meets g ((k' * diag a : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) →
      ((k * diag a : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) = (k' * diag a : GL ι F) := by
  have hD := hC.mul (isCompact_iwahori₆ hU)
  obtain ⟨M, hM⟩ := (hD.inv.mul hD).exists_bound_of_continuousOn (E := ι → ι → F) (f := fun g i j => g.val i j)
    (Units.continuous_val (M := Matrix ι ι F)).continuousOn
  have h1 : (1 : ℝ) ≤ max M 1 := le_max_right _ _
  refine ⟨(max M 1)⁻¹, by positivity, fun a ha k hk k' hk' g h h' => ?_⟩
  have ha1 := ha.mono (inv_le_one_of_one_le₀ h1)
  obtain ⟨b, hb, n, hn, hl, rfl⟩ := h.exists_lower hU
  obtain ⟨b', hb', n', hn', hl', e⟩ := ((meets_unip hn).1 h').exists_lower hU
  have hB := hM (diag a * n' * (diag a)⁻¹) ⟨_, Set.inv_mem_inv.2 (Set.mul_mem_mul hk' (ha1.conj_mem hU hb' hl')), _,
    Set.mul_mem_mul hk (ha1.conj_mem hU hb hl), by rw [eq_inv_mul_of_mul_eq e.symm]; group⟩
  have : n' ∈ iwahoriSubgroupWithDiagonal ι U := unipotent_mem_iwahori hn' fun i j hij => by
    have : n'.val i j = (a j : F) / a i * (diag a * n' * (diag a)⁻¹).val i j := by rw [conj_apply]; field_simp
    rw [this, norm_mul]
    refine (mul_le_mul (ha j i hij) (le_trans ?_ (le_max_left M 1)) (norm_nonneg _) (by positivity)).trans inv_mul_le_one
    exact ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => (diag a * n' * (diag a)⁻¹).val i j) i)).trans hB
  exact mk_eq.2 ⟨_, mul_mem (mul_mem hb' this) (inv_mem hb), by rw [eq_mul_inv_of_mul_eq e]; group⟩

theorem integ_injective (hU : IsDeep Λ U) : Function.Injective (integ (ι := ι) Λ U) := by
  have hT := hU.toIsTame
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  set C : Set (GL ι F) := Quotient.out '' (f.support : Set (GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U)) * (iwahoriSubgroupWithDiagonal ι U : Set (GL ι F))
  obtain ⟨ε, hε, sep⟩ := exists_sep (C := C) hT ((f.support.finite_toSet.image _).isCompact.mul (isCompact_iwahori₆ hT))
  obtain ⟨a, ha⟩ := exists_contr (ι := ι) hT hε
  have supp : ∀ y, tor Λ U a f y ≠ 0 → ∃ k ∈ C, y = ((k * diag a : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) := fun y hy => by
    contrapose! hy
    refine (lin_apply (Finsupp.lapply y ∘ₗ tor Λ U a) f).trans (finsum_eq_zero_of_forall_eq_zero fun x => ?_)
    by_cases hx : f x = 0
    · rw [hx, zero_mul]
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    refine mul_eq_zero_of_right _ ?_
    rw [LinearMap.comp_apply, Finsupp.lapply_apply, tor, ← QuotientGroup.out_eq' x, hecke_single_apply₂ (fin hT hT _), if_neg]
    rintro ⟨b, hb, c, hc, rfl⟩
    exact hy (x.out * b) (Set.mul_mem_mul ⟨x, Finsupp.mem_support_iff.2 hx, rfl⟩ hb) (mk_eq.2 ⟨c, hc, by group⟩)
  have : tor Λ U a f = 0 := by
    ext y
    by_contra hy
    obtain ⟨k, hk, rfl⟩ := supp y hy
    refine hy ((integ_eq_single (meets_self _) fun y h h0 => ?_).symm.trans (by rw [integ_tor hU, hf]; rfl))
    obtain ⟨k', hk', rfl⟩ := supp y h0
    exact sep a ha k' hk' k hk _ h (meets_self _)
  have := congrArg (tor Λ U a⁻¹) this
  rwa [← Module.End.mul_apply, ← tor_mul hU, tor_eq_one hT (by simp), map_zero] at this

theorem exists_ball {P : GL ι F → Prop} (h : ∀ᶠ g in 𝓝 1, P g) :
    ∃ ε > 0, ∀ g : GL ι F, (∀ i j, ‖g.val i j - (1 : Matrix ι ι F) i j‖ ≤ ε) → P g := by
  have emb : Topology.IsEmbedding (Units.val : GL ι F → Matrix ι ι F) := by
    refine Units.isEmbedding_val_mk' (f := Inv.inv) (fun A hA => (continuousAt_matrix_inv A ?_).continuousWithinAt)
      fun u => (Matrix.coe_units_inv u).symm
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det A).1 hA).ne_zero
  have emb' : Topology.IsEmbedding (Y := ι → ι → F) fun (g : GL ι F) i j => g.val i j := emb
  rw [emb'.nhds_eq_comap] at h
  obtain ⟨ε, hε, h⟩ := (Metric.nhds_basis_closedBall.comap _).eventually_iff.1 h
  exact ⟨ε, hε, fun g hg => h ((dist_pi_le_iff hε.le).2 fun i => (dist_pi_le_iff hε.le).2 fun j => (dist_eq_norm _ _).trans_le (hg i j))⟩

theorem exists_const (hU : IsTame U) (hC : IsCompact C) {φ : GL ι F → Λ} (hφ : φ ∈ framedFlagSchwartzFunctions ι Λ U) : ∃ ε > 0, ∀ a : ι → Fˣ, Contr ε a →
    ∀ k ∈ C, ∀ g, Meets g ((k * diag a : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) → φ (g * (diag a)⁻¹) = φ k := by
  have : ∀ᶠ h in 𝓝 (1 : GL ι F), ∀ k ∈ C, φ (k * h) = φ k := by
    refine hC.eventually_forall_of_forall_eventually fun k _ => ?_
    filter_upwards [(hφ.1.comp_continuous (continuous_snd.mul continuous_fst)).eventually_eq ((1 : GL ι F), k),
      (hφ.1.comp_continuous continuous_snd).eventually_eq ((1 : GL ι F), k)] with z h h'
    exact (h.trans (congrArg φ (mul_one k))).trans h'.symm
  obtain ⟨ε, hε, H⟩ := exists_ball this
  refine ⟨ε, hε, fun a ha k hk g h => ?_⟩
  obtain ⟨b, hb, n, hn, hl, rfl⟩ := h.exists_lower hU
  obtain ⟨c, hc, t, ht, hd, rfl⟩ := exists_mul_diag hU U hb
  have e : diag a * diag t * (diag a)⁻¹ = diag t := by rw [← map_mul, mul_comm a, map_mul, mul_inv_cancel_right]
  rw [show k * diag a * (c * diag t) * n * (diag a)⁻¹ =
    k * (diag a * c * (diag a)⁻¹) * (diag a * diag t * (diag a)⁻¹) * (diag a * n * (diag a)⁻¹) by group,
    hφ.2.1 _ _ (unip_conj a hn), e, hφ.2.2.1 _ _ ht]
  refine H _ (fun i j => ?_) k hk
  rw [conj_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · have := hl i j hij
    rw [mul_diag_apply, Units.mul_left_eq_zero] at this
    simp [this, hij.ne, hε.le]
  · simp [hd, hε.le]
  · rw [Matrix.one_apply_ne hij.ne', sub_zero, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (((mem_iwahori_iff₇ hU).1 hc).1 i j)).trans (ha i j hij)

theorem integ_surj (hU : IsDeep Λ U) {φ : GL ι F → Λ} (hφ : φ ∈ framedFlagSchwartzFunctions ι Λ U) : ∃ f, integ Λ U f = φ := by
  have hT := hU.toIsTame
  obtain ⟨C, hC, hs⟩ := hφ.2.2.2
  obtain ⟨ε, hε, sep⟩ := exists_sep hT hC
  obtain ⟨δ, hδ, con⟩ := exists_const hT hC hφ
  obtain ⟨a, ha⟩ := exists_contr (ι := ι) hT (lt_min hε hδ)
  replace sep := sep a (ha.mono (min_le_left _ _))
  replace con := con a (ha.mono (min_le_right _ _))
  set S := (fun k => ((k * diag a : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U)) '' C
  have := QuotientGroup.discreteTopology (isOpen_iwahori₈ (ι := ι) hT)
  have hS : S.Finite := (hC.image (QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const))).finite_of_discrete
  obtain ⟨f, hf⟩ : ∃ f : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U →₀ Λ, ⇑f = S.indicator fun y => φ (y.out * (diag a)⁻¹) :=
    ⟨Finsupp.ofSupportFinite _ (hS.subset Set.support_indicator_subset), rfl⟩
  refine ⟨tor Λ U a⁻¹ f, funext fun g => ?_⟩
  rw [integ_tor hU, map_inv, inv_inv]
  by_cases h : ∃ k ∈ C, Meets (g * diag a) ((k * diag a : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U)
  · obtain ⟨k, hk, h⟩ := h
    rw [integ_eq_single h, hf, Set.indicator_of_mem (show _ ∈ S from ⟨k, hk, rfl⟩), con k hk _ ⟨1, unip_one, by simp⟩,
      ← con k hk _ h, mul_inv_cancel_right]
    intro y hy h0
    rw [hf] at h0
    obtain ⟨k', hk', rfl⟩ := Set.mem_of_indicator_ne_zero h0
    exact sep k' hk' k hk _ hy h
  · rw [integ_eq_zero]
    · by_contra h0
      obtain ⟨k, hk, n, hn, rfl⟩ := hs (Ne.symm h0)
      exact h ⟨k, hk, _, unip_conj' a (unip_inv hn), congrArg _ (by group)⟩
    · intro y hy
      rw [hf, Set.indicator_apply_eq_zero]
      rintro ⟨k, hk, rfl⟩
      exact (h ⟨k, hk, hy⟩).elim

theorem integ_mem (hU : IsTame U) (f : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U →₀ Λ) : integ Λ U f ∈ framedFlagSchwartzFunctions ι Λ U := by
  refine ⟨?_, fun g n hn => integ_unip f g hn, fun g t ht => by simp only [integ_apply, meets_diag (diag_mem_iwahori_of_isTame hU ht)],
    _, (f.support.finite_toSet.image Quotient.out).isCompact.mul (isCompact_iwahori₆ hU), fun g hg => ?_⟩
  · have := QuotientGroup.discreteTopology (isOpen_iwahori₈ (ι := ι) hU)
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_
    have : ∀ᶠ h in 𝓝 g, ∀ x ∈ f.support, (h * g⁻¹) • x = x := by
      refine (Filter.eventually_all_finset _).2 fun x _ => ?_
      have c : Continuous fun h : GL ι F => (h * g⁻¹) • x := by fun_prop
      simpa using ((IsLocallyConstant.iff_continuous _).2 c).eventually_eq g
    filter_upwards [this] with h hh
    have := integ_smul (h * g⁻¹) h f
    rw [Finsupp.mapDomain_congr (g := id) hh, Finsupp.mapDomain_id] at this
    simpa using this
  · by_contra h
    refine hg (integ_eq_zero fun y hy => by_contra fun h0 => h ?_)
    rw [← QuotientGroup.out_eq' y] at hy
    obtain ⟨b, hb, n, hn, -, rfl⟩ := hy.exists_lower hU
    exact Set.mul_mem_mul (Set.mul_mem_mul ⟨y, Finsupp.mem_support_iff.2 h0, rfl⟩ hb) hn

open scoped TensorProduct in
theorem exists_disc_expansion (ι : Type) [Fintype ι] [DecidableEq ι] : ∃ (n : ℕ) (a b : Fin n → MvPolynomial ι ℤ),
    ∀ w : Equiv.Perm ι, ∑ k, a k * MvPolynomial.rename w (b k) =
      if w = 1 then ∏ x ∈ (Finset.univ : Finset ι).offDiag, (MvPolynomial.X x.1 - MvPolynomial.X x.2) else 0 := by
  obtain ⟨n, a, b, h⟩ := TensorProduct.exists_sum_tmul_eq (∏ x ∈ (Finset.univ : Finset ι).offDiag,
    (MvPolynomial.X x.1 ⊗ₜ 1 - 1 ⊗ₜ MvPolynomial.X x.2) : MvPolynomial ι ℤ ⊗[ℤ] MvPolynomial ι ℤ)
  refine ⟨n, a, b, fun w => ?_⟩
  have := congrArg (Algebra.TensorProduct.productMap (AlgHom.id ℤ (MvPolynomial ι ℤ)) (MvPolynomial.rename w)) h
  simp only [map_prod, map_sum, map_sub, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, map_one, one_mul, mul_one,
    MvPolynomial.rename_X] at this
  rw [← this]
  split_ifs with hw
  · subst hw; rfl
  · obtain ⟨j, hj⟩ : ∃ j, w j ≠ j := not_forall.1 fun k => hw (Equiv.ext k)
    exact Finset.prod_eq_zero (i := (w j, j)) (by simpa using hj) (sub_self _)
end ArtinAllFields.Loc.IwahoriSchwartzHecke
