import Gln.AnabelianGeometry.Foundations.TraceFormula.NormMap.DivisorNorm
import Gln.AnabelianGeometry.Foundations.TraceFormula.GeometricSide.PicardQuotientFinite
import Gln.AnabelianGeometry.Foundations.TraceFormula.ConstantFieldExtension.Existence
noncomputable section
open Classical TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open FunctionFieldLFunctionRoots
variable {ka kb E : Type} [Field ka] [Field kb] [Field E] [Algebra ka kb] [Algebra ka E]

theorem tt_tmul (s : kb ≃ₐ[ka] kb) (c : kb) (y : E) : tt s (c ⊗ₜ y) = s c ⊗ₜ y := rfl

theorem tensorAction_mul (s t : kb ≃ₐ[ka] kb) (x : kb ⊗[ka] E) : tt (s * t) x = tt s (tt t x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul c z => rfl

theorem tensorAction_iterate (s : kb ≃ₐ[ka] kb) (i : ℕ) (x : kb ⊗[ka] E) : (tt s)^[i] x = tt (s ^ i) x := by
  induction i with
  | zero =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ← ha, ← hb]; rfl
    | tmul c z => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, pow_succ', tensorAction_mul]

variable [Finite kb]
theorem nm_tt_eq_prod {s : kb ≃ₐ[ka] kb} (hs : Subgroup.zpowers s = ⊤) (x : kb ⊗[ka] E) : nm (tt s) (Module.finrank ka kb) x = ∏ σ, tt σ x := by
  rw [nm_eq_prod_iterate, ← IsGalois.card_aut_eq_finrank, ← orderOf_eq_card_of_zpowers_eq_top hs]
  simp only [tensorAction_iterate]
  rw [prod_range_orderOf_eq_prod_zpowers s fun σ => tt σ x]
  simp [hs]

theorem exists_prod_tt_eq_one_tmul (x : kb ⊗[ka] E) : ∃ y, ∏ σ, tt σ x = 1 ⊗ₜ y := by
  have h : ∀ x : kb ⊗[ka] E, ∃ y, ∑ σ, tt σ x = 1 ⊗ₜ y := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb =>
      obtain ⟨y, hy⟩ := ha
      obtain ⟨z, hz⟩ := hb
      exact ⟨y + z, by simp only [map_add, Finset.sum_add_distrib, hy, hz, tmul_add]⟩
    | tmul c z => exact ⟨Algebra.trace ka kb c • z, by
        simp only [tt_tmul, ← sum_tmul, ← trace_eq_sum_automorphisms, Algebra.algebraMap_eq_smul_one, smul_tmul]⟩
  have h2 : ∀ τ, tt τ (∏ σ, tt σ x) = ∏ σ, tt σ x := fun τ => by
    simp only [map_prod, ← tensorAction_mul]
    exact Equiv.prod_comp (Equiv.mulLeft τ) fun σ => tt σ x
  obtain ⟨c, hc⟩ := Algebra.trace_surjective ka kb 1
  obtain ⟨y, hy⟩ := h (c ⊗ₜ 1 * ∏ σ, tt σ x)
  simp only [map_mul, h2, ← Finset.sum_mul, tt_tmul, ← sum_tmul, ← trace_eq_sum_automorphisms, hc, map_one, ← Algebra.TensorProduct.one_def, one_mul] at hy
  exact ⟨y, hy⟩

theorem tensor_norm_iff_field_norm {c : Type} [Field c] [Algebra c E] {X : Ce c E} (hX : X.IsValidConstantExtension) (φ : kb ⊗[ka] E →+* X.L) (h1 : ∀ y, φ (1 ⊗ₜ y) = algebraMap E X.L y)
    (a : kb ≃ₐ[ka] kb) (h2 : orderOf a = X.n) (h3 : ∀ x, φ (tt a x) = X.θ (φ x)) (hc : ∀ σ τ : kb ≃ₐ[ka] kb, σ * τ = τ * σ) (y : E) :
    (∃ x : kb ⊗[ka] E, ∏ σ, tt σ x = 1 ⊗ₜ y) ↔ ∃ f : X.L, Algebra.norm E f = y := by
  have h4 : ∀ i x, φ (tt (a ^ i) x) = (X.θ ^ i) (φ x) := fun i x => by
    rw [← tensorAction_iterate, AlgEquiv.coe_pow]; exact Function.Semiconj.iterate_right h3 i x
  have h5 : ∀ x, ∏ σ with σ ∈ Subgroup.zpowers a, φ (tt σ x) = algebraMap E X.L (Algebra.norm E (φ x)) := fun x => by
    rw [← prod_range_orderOf_eq_prod_zpowers a fun σ => φ (tt σ x), ← twistedNorm_eq_algebraMap_norm hX, nm_theta_eq_prod_pow, h2]; simp only [h4]
  let j : kb →+* X.L := φ.comp Algebra.TensorProduct.includeLeftRingHom
  have hj : ∀ b y, φ (b ⊗ₜ y) = j b * algebraMap E X.L y := fun b y => by
    rw [← h1, show j b = φ (b ⊗ₜ 1) from rfl, ← map_mul]; simp
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨∏ q : _ ⧸ Subgroup.zpowers a, φ (tt q.out x), (algebraMap E X.L).injective ?_⟩
    rw [← h1 y, ← hx, map_prod, map_prod, map_prod, ← Finset.prod_fiberwise (g := fun σ : kb ≃ₐ[ka] kb => (σ : _ ⧸ Subgroup.zpowers a))]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [← h5]
    refine Finset.prod_equiv (Equiv.mulLeft q.out) (fun σ => ?_) fun σ _ => by rw [← tensorAction_mul, hc]; rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft]
    rw [eq_comm, show q = _ ↔ (q.out : _ ⧸ Subgroup.zpowers a) = _ by rw [QuotientGroup.out_eq'], QuotientGroup.eq, inv_mul_cancel_left]
  · rintro ⟨f, rfl⟩
    obtain ⟨_, _, hg⟩ := isGalois_and_zpowers_eq_top hX
    obtain ⟨x, rfl⟩ : f ∈ φ.range := by
      let R : Subalgebra E X.L := { φ.range with algebraMap_mem' := fun y => ⟨_, h1 y⟩ }
      let R' := R.toIntermediateField fun z hz => R.inv_mem_of_algebraic (x := ⟨z, hz⟩) (Algebra.IsAlgebraic.isAlgebraic _)
      have : R'.fixingSubgroup = ⊥ := eq_bot_iff.2 fun g hg' => by
        obtain ⟨i, rfl⟩ : g ∈ Submonoid.powers X.θ := mem_powers_iff_mem_zpowers.2 (hg ▸ Subgroup.mem_top g)
        have : a ^ i = 1 := AlgEquiv.ext fun b => j.injective ((h4 i (b ⊗ₜ 1)).trans (hg' ⟨_, b ⊗ₜ 1, rfl⟩))
        exact orderOf_dvd_iff_pow_eq_one.1 (by rw [orderOf_frobenius_eq_degree hX, ← h2]; exact orderOf_dvd_of_pow_eq_one this)
      show f ∈ R'
      rw [← IsGalois.fixedField_fixingSubgroup R', this, IntermediateField.fixedField_bot]; trivial
    have := Fintype.ofFinite kb
    have he : ∀ σ, σ ∉ Subgroup.zpowers a → ∃ e, φ (tt σ e) = 0 ∧ ∀ τ ∈ Subgroup.zpowers a, φ (tt τ e) = 1 := fun σ h => by
      rw [← IntermediateField.fixingSubgroup_fixedField (Subgroup.zpowers a), IntermediateField.mem_fixingSubgroup_iff] at h
      push Not at h
      obtain ⟨b, hb, h⟩ := h
      have hb' : ∀ τ ∈ Subgroup.zpowers a, τ b = b := fun τ h => hb ⟨τ, h⟩
      obtain ⟨z, hz⟩ := mem_range_of_frobenius_fixed₂ hX (j b) ((h3 (b ⊗ₜ 1)).symm.trans (by rw [tt_tmul, hb' a (Subgroup.mem_zpowers a)]; rfl))
      have : ∀ τ, φ (tt τ (1 - (b ⊗ₜ 1 - 1 ⊗ₜ z) ^ (Fintype.card kb - 1))) = j (1 - (τ b - b) ^ (Fintype.card kb - 1)) := fun τ => by
        simp [tt_tmul, hj, hz]
      refine ⟨_, by rw [this, FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.2 h)]; simp, fun τ h => ?_⟩
      rw [this, hb' τ h, sub_self, zero_pow (by have := Fintype.one_lt_card (α := kb); omega)]; simp
    choose! e e0 e1 using he
    obtain ⟨z, hz⟩ := exists_prod_tt_eq_one_tmul (1 + (∏ σ with σ ∉ Subgroup.zpowers a, e σ) * (x - 1))
    refine ⟨_, hz.trans (congrArg _ ((algebraMap E X.L).injective ?_))⟩
    rw [← h1 z, ← hz, ← h5, map_prod, Finset.prod_filter (· ∈ Subgroup.zpowers a)]
    refine Finset.prod_congr rfl fun τ _ => ?_
    simp only [map_add, map_mul, map_prod, map_one, map_sub]
    split_ifs with h
    · rw [Finset.prod_eq_one fun σ hσ => e1 σ (Finset.mem_filter.1 hσ).2 τ h]; ring
    · rw [Finset.prod_eq_zero (i := τ) (by simpa using h) (e0 τ h)]; ring

theorem baseChangeNormThirdClaim_of_hasseNormPrinciple : E0 → N1 → BaseChangeNormThirdClaim := by
  intro _ hN ka K _ _ _ X Om _ _ k hX _ E _ _ _ _ _ s γ hs hw
  have := hX.1
  have := constantExtension_finite_base hX
  have := Fintype.ofFinite ka
  obtain ⟨_, hE⟩ := isFunField_algebraicClosure_of_finiteDimensional (E := E) hX.2.1
  set c := algebraicClosure ka E
  let a := FiniteField.frobeniusAlgEquivOfAlgebraic ka X.kb ^ Module.finrank ka c
  obtain ⟨Y, hY, hn, -⟩ := exists_constantExtension_of_degree hE (orderOf_pos a)
  have := hY.1
  let : Algebra ka Y.kb := ((algebraMap c Y.kb).comp (algebraMap ka c)).toAlgebra
  have : IsScalarTower ka c Y.kb := .of_algebraMap_eq fun _ => rfl
  let : Algebra ka Y.L := ((algebraMap E Y.L).comp (algebraMap ka E)).toAlgebra
  have : IsScalarTower ka E Y.L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ka Y.kb Y.L := .of_algebraMap_eq fun b => (hY.2.2.2.2.1 (algebraMap ka c b)).symm
  obtain ⟨j⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ka) (K := X.kb) (L := Y.kb) (by
    rw [← Module.finrank_mul_finrank ka c Y.kb, hY.2.2.2.1, hn, ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, orderOf_dvd_iff_pow_eq_one, pow_mul]
    exact pow_orderOf_eq_one a)
  let φ : X.kb ⊗[ka] E →ₐ[ka] Y.L := Algebra.TensorProduct.lift ((IsScalarTower.toAlgHom ka Y.kb Y.L).comp j) (IsScalarTower.toAlgHom ka E Y.L) fun _ _ => Commute.all _ _
  have hφ : ∀ b y, φ (b ⊗ₜ y) = algebraMap _ Y.L (j b) * algebraMap _ _ y := fun _ _ => rfl
  have key := tensor_norm_iff_field_norm hY (φ : _ →+* _) (fun y => by simp [hφ]) a hn.symm (fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul b z =>
      simp only [tt_tmul, RingHom.coe_coe, hφ, map_mul, AlgEquiv.commutes, hY.2.2.2.2.2.1, a, AlgEquiv.coe_pow,
        FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, map_pow, Module.natCard_eq_pow_finrank (K := ka) (V := c), Nat.card_eq_fintype_card]) fun σ τ => by
    obtain ⟨i, rfl⟩ : σ ∈ Subgroup.zpowers s := hs ▸ Subgroup.mem_top _
    obtain ⟨l, rfl⟩ : τ ∈ Subgroup.zpowers s := hs ▸ Subgroup.mem_top _
    exact zpow_mul_comm _ _ _
  simp only [← hX.2.2.2.1, nm_tt_eq_prod hs] at hw ⊢
  have hb := base_holds _ _ hE
  have hb' := base_holds _ _ hY.2.2.1
  obtain ⟨_, -⟩ := isGalois_and_zpowers_eq_top hY
  obtain ⟨D, hD⟩ := hb.2.2.2.2.1 γ γ.ne_zero
  obtain ⟨f, hf⟩ := hN c E Y ℚ 1 hY le_rfl γ D γ.ne_zero hD fun x => by
    obtain ⟨δ, y, h1, h2⟩ := hw x.1
    obtain ⟨f, rfl⟩ := (key y).1 ⟨δ, h1⟩
    have h0 : Algebra.norm E f ≠ 0 := fun h => by simpa [h] using h2.symm
    obtain ⟨F, hF⟩ := hb'.2.2.2.2.1 f (Algebra.norm_ne_zero_iff.1 h0)
    obtain ⟨A, hA⟩ := hb.2.2.2.2.1 _ h0
    obtain ⟨A', h3, h4⟩ := exists_divisorPullback_eq_divisorNormEnd hY F
    obtain rfl := divisorPullback_injective hY (h3.trans (isDivOf_unique_of_exists_unif₂ hb'.1 (isDivOf_norm_divisorNormEnd hY hF) (isDivOf_divisorPullback hY hA)))
    obtain ⟨t, ht⟩ := hb.1 x
    rw [hA x t ht, hD x t ht, valuation_unif_zpow_inj₃ ht] at h2
    exact h2 ▸ h4 x
  exact (key γ).2 ⟨f, (algebraMap E Y.L).injective (by rw [← twistedNorm_eq_algebraMap_norm hY, hf])⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
