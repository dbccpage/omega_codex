import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Derivation

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

section Subst

variable (S : W4Base p Cp G)

theorem coeff_prod_pow_eq_zero_of_degree_lt {a : Fin S.g → S.PS} (ha0 : ∀ i, constantCoeff (a i) = 0)
    (d e : Fin S.g →₀ ℕ) (hde : e.degree < d.degree) :
    coeff e (d.prod fun s n => a s ^ n) = 0 := by
  apply coeff_of_lt_order
  refine lt_of_lt_of_le (b := ((d.degree : ℕ) : ℕ∞)) (by exact_mod_cast hde) ?_
  rw [Finsupp.prod]
  refine le_trans ?_ (le_order_prod _ _)
  rw [Finsupp.degree_apply, Nat.cast_sum]
  exact Finset.sum_le_sum fun i _ => le_order_pow_of_constantCoeff_eq_zero _ (ha0 i)

theorem prod_pow_mem_integralPowerSeries {a : Fin S.g → S.PS} (ha : ∀ i, a i ∈ S.integralPowerSeries) (d : Fin S.g →₀ ℕ) :
    (d.prod fun s n => a s ^ n) ∈ S.integralPowerSeries := by
  rw [Finsupp.prod]
  exact prod_mem fun i _ => pow_mem (ha i) _

theorem coeff_subst_le {a : Fin S.g → S.PS} (ha : ∀ i, a i ∈ S.integralPowerSeries)
    (ha0 : ∀ i, constantCoeff (a i) = 0) (f : S.PS) (c : ℝ) (hc : ∀ I, ‖coeff I f‖ ≤ c)
    (e : Fin S.g →₀ ℕ) : ‖coeff e (subst a f)‖ ≤ c := by
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  have c0 : 0 ≤ c := (norm_nonneg _).trans (hc 0)
  rw [coeff_subst hs f e, finsum_eq_sum _ (coeff_subst_finite hs f e)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg c0 fun d _ => ?_
  rw [smul_eq_mul, norm_mul]
  calc ‖coeff d f‖ * ‖coeff e (d.prod fun s n => a s ^ n)‖ ≤ c * 1 :=
        mul_le_mul (hc d) (prod_pow_mem_integralPowerSeries S ha d e) (norm_nonneg _) c0
    _ = c := mul_one c

theorem radPow_const (r : ℝ) (e : Fin S.g →₀ ℕ) :
    e.prod (fun i n => (fun _ : Fin S.g => r) i ^ n) = r ^ e.degree := by
  rw [Finsupp.prod, Finsupp.degree_apply, Finset.prod_pow_eq_pow_sum]

theorem norm_coeff_subst_mul_pow_le {a : Fin S.g → S.PS} (ha0 : ∀ i, constantCoeff (a i) = 0) {r : ℝ}
    (hr0 : 0 < r) (f : S.PS) (e : Fin S.g →₀ ℕ) (b : ℝ) (hb : 0 ≤ b)
    (hT : ∀ d, ‖coeff d f‖ * ‖coeff e (d.prod fun s n => a s ^ n)‖ * r ^ e.degree ≤ b) :
    ‖coeff e (subst a f)‖ * r ^ e.degree ≤ b := by
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  have hpos : 0 < r ^ e.degree := pow_pos hr0 _
  rw [← le_div_iff₀ hpos, coeff_subst hs f e, finsum_eq_sum _ (coeff_subst_finite hs f e)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hb hpos.le)
    fun d _ => ?_
  rw [smul_eq_mul, norm_mul, le_div_iff₀ hpos]
  exact hT d

theorem norm_subst_term_mul_pow_le_ite {a : Fin S.g → S.PS} (ha : ∀ i, a i ∈ S.integralPowerSeries)
    (ha0 : ∀ i, constantCoeff (a i) = 0) {r : ℝ} (hr0 : 0 < r) (_hr1 : r ≤ 1) (f : S.PS)
    (d e : Fin S.g →₀ ℕ) :
    ‖coeff d f‖ * ‖coeff e (d.prod fun s n => a s ^ n)‖ * r ^ e.degree ≤
      if d.degree ≤ e.degree then ‖coeff d f‖ * r ^ d.degree * r ^ (e.degree - d.degree) else 0 := by
  split_ifs with hde
  · have h1 := prod_pow_mem_integralPowerSeries S ha d e
    have hpw : r ^ d.degree * r ^ (e.degree - d.degree) = r ^ e.degree := by
      rw [← pow_add, Nat.add_sub_cancel' hde]
    rw [mul_assoc ‖coeff d f‖ (r ^ d.degree), hpw]
    calc ‖coeff d f‖ * ‖coeff e (d.prod fun s n => a s ^ n)‖ * r ^ e.degree
        ≤ ‖coeff d f‖ * 1 * r ^ e.degree := by gcongr
      _ = ‖coeff d f‖ * r ^ e.degree := by rw [mul_one]
  · rw [coeff_prod_pow_eq_zero_of_degree_lt S ha0 d e (not_le.mp hde), norm_zero, mul_zero, zero_mul]

theorem subst_mem_tate_and_gaussNorm_le {a : Fin S.g → S.PS} (ha : ∀ i, a i ∈ S.integralPowerSeries)
    (ha0 : ∀ i, constantCoeff (a i) = 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f : S.PS} (hf : f ∈ tateAlgebraEqualRadius Cp S.g r) :
    subst a f ∈ tateAlgebraEqualRadius Cp S.g r ∧
      polyradiusGaussNorm (fun _ => r) (subst a f) ≤ polyradiusGaussNorm (fun _ => r) f := by
  have hfR : MvPowerSeries.IsRestricted (fun _ : Fin S.g => r) f := hf
  set M := polyradiusGaussNorm (fun _ : Fin S.g => r) f with hM
  have M0 : 0 ≤ M := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg _ f
  have hW : ∀ d : Fin S.g →₀ ℕ, ‖coeff d f‖ * r ^ d.degree ≤ M := fun d => by
    have := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.norm_coeff_mul_le_polyradiusGaussNorm hfR d
    rwa [radPow_const] at this
  have hrp : ∀ k : ℕ, r ^ k ≤ 1 := fun k => pow_le_one₀ hr0.le hr1.le
  have hT : ∀ e d : Fin S.g →₀ ℕ,
      ‖coeff d f‖ * ‖coeff e (d.prod fun s n => a s ^ n)‖ * r ^ e.degree ≤ M := by
    intro e d
    refine (norm_subst_term_mul_pow_le_ite S ha ha0 hr0 hr1.le f d e).trans ?_
    split_ifs
    · calc ‖coeff d f‖ * r ^ d.degree * r ^ (e.degree - d.degree)
          ≤ ‖coeff d f‖ * r ^ d.degree * 1 :=
            mul_le_mul_of_nonneg_left (hrp _) (mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _))
        _ ≤ M := by rw [mul_one]; exact hW d
    · exact M0
  have hw : ∀ e : Fin S.g →₀ ℕ, ‖coeff e (subst a f)‖ * r ^ e.degree ≤ M := fun e =>
    norm_coeff_subst_mul_pow_le S ha0 hr0 f e M M0 (hT e)
  refine ⟨?_, ?_⟩
  · show MvPowerSeries.IsRestricted _ _
    unfold MvPowerSeries.IsRestricted
    simp_rw [radPow_const]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have hbad : {d : Fin S.g →₀ ℕ | ¬ ‖coeff d f‖ * r ^ d.degree < ε / 2}.Finite := by
      have := hfR.eventually (gt_mem_nhds hε2)
      rw [Filter.eventually_cofinite] at this
      simpa only [radPow_const] using this
    set D := hbad.toFinset.sup Finsupp.degree
    obtain ⟨K, hK⟩ : ∃ K : ℕ, M * r ^ K < ε / 2 := by
      have ht : Tendsto (fun k : ℕ => M * r ^ k) atTop (𝓝 (M * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul M
      rw [mul_zero] at ht
      exact (ht.eventually (gt_mem_nhds hε2)).exists
    have hfin : {e : Fin S.g →₀ ℕ | e.degree ≤ D + K}.Finite := Finsupp.finite_of_degree_le _
    refine Filter.eventually_cofinite.mpr (hfin.subset fun e he => ?_)
    simp only [Set.mem_ofPred_eq] at he ⊢
    by_contra hlarge
    apply he
    have hle : ‖coeff e (subst a f)‖ * r ^ e.degree ≤ ε / 2 := by
      refine norm_coeff_subst_mul_pow_le S ha0 hr0 f e (ε / 2) hε2.le fun d => ?_
      refine (norm_subst_term_mul_pow_le_ite S ha ha0 hr0 hr1.le f d e).trans ?_
      split_ifs with hde
      · by_cases hd : ‖coeff d f‖ * r ^ d.degree < ε / 2
        · calc ‖coeff d f‖ * r ^ d.degree * r ^ (e.degree - d.degree)
              ≤ ‖coeff d f‖ * r ^ d.degree * 1 :=
                mul_le_mul_of_nonneg_left (hrp _)
                  (mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _))
            _ ≤ ε / 2 := by rw [mul_one]; exact hd.le
        · have hdD : d.degree ≤ D := Finset.le_sup (f := Finsupp.degree) (hbad.mem_toFinset.mpr hd)
          have hK' : K ≤ e.degree - d.degree := by omega
          calc ‖coeff d f‖ * r ^ d.degree * r ^ (e.degree - d.degree)
              ≤ M * r ^ K :=
                mul_le_mul (hW d) (pow_le_pow_of_le_one hr0.le hr1.le hK')
                  (pow_nonneg hr0.le _) M0
            _ ≤ ε / 2 := hK.le
      · exact hε2.le
    have hnn : 0 ≤ ‖coeff e (subst a f)‖ * r ^ e.degree :=
      mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith
  · refine AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_le_of_forall_le M0 fun e => ?_
    rw [radPow_const]
    exact hw e

end Subst

section Act

variable {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L)

def actedVariables (σ : G) : Fin S.g → S.PS := fun i => Y.act σ (X i)

theorem X_mem_integralPowerSeries₂ (i : Fin S.g) : (X i : S.PS) ∈ S.integralPowerSeries := by
  intro I
  rw [coeff_X]
  split_ifs <;> simp

theorem actedVariables_eq (σ : G) (i : Fin S.g) :
    actedVariables Y σ i = (L.actR σ ⟨X i, X_mem_integralPowerSeries₂ i⟩ : S.PS) :=
  Y.act_int σ ⟨X i, X_mem_integralPowerSeries₂ i⟩

theorem actedVariables_int (σ : G) (i : Fin S.g) : actedVariables Y σ i ∈ S.integralPowerSeries := by
  rw [actedVariables_eq]
  exact (L.actR σ _).2

theorem actedVariables_const (σ : G) (i : Fin S.g) : constantCoeff (actedVariables Y σ i) = 0 := by
  rw [actedVariables_eq]
  exact L.actR_X σ _ (by simp)

theorem hasSubst_actedVariables (σ : G) : HasSubst (actedVariables Y σ) :=
  hasSubst_of_constantCoeff_zero (actedVariables_const Y σ)

theorem act_eq_subst_actedVariables (σ : G) (f : S.PS) :
    Y.act σ f = subst (actedVariables Y σ) (MvPowerSeries.map (MulSemiringAction.toRingHom G Cp σ) f) := by
  rw [Y.act_subst σ f]
  rfl

theorem powerSeries_act_mul (σ : G) (f h : S.PS) : Y.act σ (f * h) = Y.act σ f * Y.act σ h := by
  rw [act_eq_subst_actedVariables, act_eq_subst_actedVariables, act_eq_subst_actedVariables, map_mul, subst_mul (hasSubst_actedVariables Y σ)]

theorem powerSeries_act_add (σ : G) (f h : S.PS) : Y.act σ (f + h) = Y.act σ f + Y.act σ h := by
  rw [act_eq_subst_actedVariables, act_eq_subst_actedVariables, act_eq_subst_actedVariables, map_add, subst_add (hasSubst_actedVariables Y σ)]

theorem powerSeries_act_C (σ : G) (a : Cp) : Y.act σ (C a) = C (σ • a) := by
  rw [act_eq_subst_actedVariables, map_C, subst_C]
  rfl

theorem powerSeries_act_one (f : S.PS) : Y.act 1 f = f := by
  rw [act_eq_subst_actedVariables]
  have h1 : actedVariables Y 1 = X := by
    funext i
    rw [actedVariables_eq, map_one]
    rfl
  have h2 : MvPowerSeries.map (MulSemiringAction.toRingHom G Cp 1) f = f := by
    ext I
    simp [coeff_map]
  rw [h1, h2, subst_self]
  rfl

theorem powerSeries_act_act (σ τ : G) (f : S.PS) : Y.act σ (Y.act τ f) = Y.act (σ * τ) f := by
  rw [act_eq_subst_actedVariables Y τ, act_eq_subst_actedVariables Y σ, map_subst (hasSubst_actedVariables Y τ),
    subst_comp_subst_apply ((hasSubst_actedVariables Y τ).map _) (hasSubst_actedVariables Y σ), act_eq_subst_actedVariables Y (σ * τ)]
  congr 1
  · funext i
    rw [← act_eq_subst_actedVariables Y σ, actedVariables_eq Y τ i, Y.act_int σ, actedVariables_eq Y (σ * τ) i, map_mul]
    rfl
  · ext I
    simp [coeff_map, mul_smul]

def seriesActionAut (σ : G) : RingAut S.PS where
  toFun := Y.act σ
  invFun := Y.act σ⁻¹
  left_inv f := by
    show Y.act σ⁻¹ (Y.act σ f) = f
    rw [powerSeries_act_act, inv_mul_cancel, powerSeries_act_one]
  right_inv f := by
    show Y.act σ (Y.act σ⁻¹ f) = f
    rw [powerSeries_act_act, mul_inv_cancel, powerSeries_act_one]
  map_mul' := powerSeries_act_mul Y σ
  map_add' := powerSeries_act_add Y σ

def seriesActionHom : G →* RingAut S.PS where
  toFun := seriesActionAut Y
  map_one' := RingEquiv.ext fun f => powerSeries_act_one Y f
  map_mul' σ τ := RingEquiv.ext fun f => (powerSeries_act_act Y σ τ f).symm

theorem seriesActionHom_apply (σ : G) (f : S.PS) : seriesActionHom Y σ f = Y.act σ f := rfl

theorem seriesActionHom_thm : actionIsRingAutHom S L Y := ⟨seriesActionHom Y, fun _ _ => rfl⟩

theorem constantCoeff_act (σ : G) (f : S.PS) :
    constantCoeff (Y.act σ f) = σ • constantCoeff f := by
  have hf : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  have h0 : constantCoeff (Y.act σ (f - C (constantCoeff f))) = 0 := by
    rw [act_eq_subst_actedVariables]
    refine constantCoeff_subst_eq_zero (hasSubst_actedVariables Y σ) (actedVariables_const Y σ) ?_
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      map_sub, constantCoeff_C, sub_self, map_zero]
  conv_lhs => rw [hf]
  rw [powerSeries_act_add, powerSeries_act_C, map_add, constantCoeff_C, h0, add_zero]

theorem map_mem_tate_and_gaussNorm_eq (σ : G) {r : ℝ} {f : S.PS} (hf : f ∈ tateAlgebraEqualRadius Cp S.g r) :
    MvPowerSeries.map (MulSemiringAction.toRingHom G Cp σ) f ∈ tateAlgebraEqualRadius Cp S.g r ∧
      polyradiusGaussNorm (fun _ => r) (MvPowerSeries.map (MulSemiringAction.toRingHom G Cp σ) f) =
        polyradiusGaussNorm (fun _ => r) f := by
  have hw : ∀ t : Fin S.g →₀ ℕ,
      ‖coeff t (MvPowerSeries.map (MulSemiringAction.toRingHom G Cp σ) f)‖ = ‖coeff t f‖ := by
    intro t
    rw [coeff_map, MulSemiringAction.toRingHom_apply, S.isom]
  refine ⟨?_, ?_⟩
  · show MvPowerSeries.IsRestricted _ _
    unfold MvPowerSeries.IsRestricted
    simp_rw [hw]
    exact hf
  · unfold polyradiusGaussNorm MvPowerSeries.gaussNorm
    simp_rw [hw]

theorem act_tate_le (σ : G) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {f : S.PS}
    (hf : f ∈ tateAlgebraEqualRadius Cp S.g r) :
    Y.act σ f ∈ tateAlgebraEqualRadius Cp S.g r ∧
      polyradiusGaussNorm (fun _ => r) (Y.act σ f) ≤ polyradiusGaussNorm (fun _ => r) f := by
  obtain ⟨hm, hg⟩ := map_mem_tate_and_gaussNorm_eq (S := S) σ hf
  rw [act_eq_subst_actedVariables]
  obtain ⟨h1, h2⟩ := subst_mem_tate_and_gaussNorm_le S (actedVariables_int Y σ) (actedVariables_const Y σ) hr0 hr1 hm
  exact ⟨h1, h2.trans hg.le⟩

theorem pos_and_lt_one_of_mem_admissibleNormRadii {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) : 0 < r ∧ r < 1 := by
  obtain ⟨h1, h2, -⟩ := hr
  refine ⟨lt_of_lt_of_le (Real.rpow_pos_of_pos ?_ _) h1, h2⟩
  exact_mod_cast (Fact.out : p.Prime).pos

theorem star_thm : leafActionSetting S L Y := by
  intro act' hact
  refine ⟨fun σ a => S.isom σ a, fun a => S.orbit_cont a, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ a f
    rw [hact, hact, powerSeries_act_mul, powerSeries_act_C]
    rfl
  · intro σ f
    rw [hact, constantCoeff_act]
    rfl
  · intro σ f c hc I
    rw [hact, act_eq_subst_actedVariables]
    refine coeff_subst_le S (actedVariables_int Y σ) (actedVariables_const Y σ) _ c (fun J => ?_) I
    rw [coeff_map, MulSemiringAction.toRingHom_apply, S.isom]
    exact hc J
  · intro r hr σ f hf
    obtain ⟨hr0, hr1⟩ := pos_and_lt_one_of_mem_admissibleNormRadii hr
    rw [hact]
    obtain ⟨h1, h2⟩ := act_tate_le Y σ hr0 hr1 hf
    refine ⟨h1, le_antisymm h2 ?_⟩
    have h3 := (act_tate_le Y σ⁻¹ hr0 hr1 h1).2
    rwa [powerSeries_act_act, inv_mul_cancel, powerSeries_act_one] at h3
  · intro r hr f hf
    obtain ⟨hr0, hr1⟩ := pos_and_lt_one_of_mem_admissibleNormRadii hr
    have h := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateVectorFieldBound_thm (C' := Cp) (g := S.g) Y.gc Y.gc_int (fun _ => r)
      (fun _ => ⟨hr0, hr1⟩) f hf
    refine ⟨h.1, ?_⟩
    have h2 := h.2 (1 / r) (by positivity) (fun _ => le_rfl)
    calc polyradiusGaussNorm (fun _ => r) (vectorFieldDerivation Y.gc f) ≤ 1 / r * polyradiusGaussNorm (fun _ => r) f := h2
      _ = polyradiusGaussNorm (fun _ => r) f / r := by ring

theorem invAll_thm : invarianceAllOpenSubgroups S L Y := by
  intro hN hta hT hINV act' hact H hH H' hH' ε hε
  have hopen : IsOpen ((H'.map H.subtype : Subgroup G) : Set G) := by
    rw [Subgroup.coe_map]
    exact hH.isOpenMap_subtype_val _ hH'
  obtain ⟨ε', hε'1, hε'⟩ := hINV p Cp G S hN hta L hT (H'.map H.subtype) hopen ε hε
  refine ⟨ε', hε'1, fun κ hκ f hf hfσ I hI => ?_⟩
  obtain ⟨π, hπK, hπ0, hπ1, -⟩ := S.K'_discrete
  have hκ0 : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ‖π‖ ^ n < ‖κ‖⁻¹ :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hπ1).eventually
      (gt_mem_nhds (inv_pos.mpr hκ0))).exists
  set la : Cp := π ^ n with hla
  have hlaK : la ∈ S.K' := pow_mem hπK n
  have hla_norm : ‖la‖ = ‖π‖ ^ n := norm_pow π n
  have hla0 : 0 < ‖la‖ := by rw [hla_norm]; exact pow_pos hπ0 n
  have hla_ne : la ≠ 0 := norm_pos_iff.mp hla0
  have hlaκ : ‖la‖ * ‖κ‖ ≤ 1 := by
    rw [hla_norm]
    have := mul_lt_mul_of_pos_right hn hκ0
    rw [inv_mul_cancel₀ hκ0.ne'] at this
    exact this.le
  have hf1 : C la * f ∈ S.integralPowerSeries := by
    intro J
    rw [coeff_C_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hf J) hla0.le).trans hlaκ
  have hg : C κ⁻¹ * f ∈ S.integralPowerSeries := by
    intro J
    rw [coeff_C_mul, norm_mul, norm_inv]
    calc ‖κ‖⁻¹ * ‖coeff J f‖ ≤ ‖κ‖⁻¹ * ‖κ‖ := mul_le_mul_of_nonneg_left (hf J) (by positivity)
      _ = 1 := inv_mul_cancel₀ hκ0.ne'
  have key := hε' (la * κ) (mul_ne_zero hla_ne hκ)
    (by rw [norm_mul]; exact hlaκ) ⟨C la * f, hf1⟩
    ⟨⟨C κ⁻¹ * f, hg⟩, by
      show C la * f = C (la * κ) * (C κ⁻¹ * f)
      rw [← mul_assoc, ← map_mul, mul_inv_cancel_right₀ hκ]⟩
    (by
      intro σ hσ J
      obtain ⟨τ, hτ, rfl⟩ := Subgroup.mem_map.mp hσ
      rw [← Y.act_int, powerSeries_act_mul, powerSeries_act_C, S.K'_fix _ la hlaK, ← mul_sub, coeff_C_mul,
        norm_mul, norm_mul]
      have h1 := hfσ τ hτ J
      rw [MonoidHom.comp_apply, hact] at h1
      calc ‖la‖ * ‖coeff J (Y.act (H.subtype τ) f - f)‖ ≤ ‖la‖ * (ε * ‖κ‖) :=
            mul_le_mul_of_nonneg_left h1 hla0.le
        _ = ε * (‖la‖ * ‖κ‖) := by ring)
    I hI
  change ‖coeff I (C la * f)‖ ≤ ε' * ‖la * κ‖ at key
  rw [coeff_C_mul, norm_mul, norm_mul] at key
  have : ‖la‖ * ‖coeff I f‖ ≤ ‖la‖ * (ε' * ‖κ‖) := by linarith
  exact le_of_mul_le_mul_left this hla0

end Act

theorem shrink_thm (S : W4Base p Cp G) (cs : Cp) : twistFactorNearOne S cs := by
  intro hcs
  have hcs0 : 0 < ‖cs‖ := norm_pos_iff.mpr hcs
  have hp0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
  have hinv : ∀ u : ℤ_[p]ˣ, ‖((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ = ‖(u : ℤ_[p]) - 1‖ := by
    intro u
    have : ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) - 1 = ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (1 - u) := by
      rw [mul_sub, mul_one, Units.inv_mul]
    rw [this, norm_mul, PadicInt.norm_units, one_mul, norm_sub_rev]
  have hchiInv : Continuous fun σ : G => (((S.chi σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by
    have : (fun σ : G => (((S.chi σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) =
        (fun σ : G => ((S.chi σ⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) := by
      funext σ
      rw [map_inv]
    rw [this]
    exact S.chi_cont.comp continuous_inv
  have hden : ∀ σ : G, σ • cs ≠ 0 := fun σ h => by
    have := S.isom σ cs
    rw [h, norm_zero] at this
    exact hcs (norm_eq_zero.mp this.symm)
  refine ⟨?_, ?_, ?_⟩
  · unfold connectionTwistFactor
    exact ((S.ι_cont.comp hchiInv).mul continuous_const).div (S.orbit_cont cs) hden
  · simp [connectionTwistFactor, hcs]
  · obtain ⟨δ, hδ, hδι⟩ := Metric.continuousAt_iff.mp (S.ι_cont.continuousAt (x := 0)) _ hp0
    let H : Subgroup G :=
      { carrier := {σ | ‖((S.chi σ : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ < δ ∧ ‖σ • cs - cs‖ < ‖cs‖ * (p : ℝ)⁻¹}
        one_mem' := by
          simp only [Set.mem_ofPred_eq, map_one, Units.val_one, sub_self, norm_zero, one_smul]
          exact ⟨hδ, mul_pos hcs0 hp0⟩
        mul_mem' := by
          intro σ τ hσ hτ
          simp only [Set.mem_ofPred_eq] at hσ hτ ⊢
          refine ⟨?_, ?_⟩
          · rw [map_mul, Units.val_mul]
            have : ((S.chi σ : ℤ_[p]ˣ) : ℤ_[p]) * ((S.chi τ : ℤ_[p]ˣ) : ℤ_[p]) - 1 =
                ((S.chi σ : ℤ_[p]ˣ) : ℤ_[p]) * (((S.chi τ : ℤ_[p]ˣ) : ℤ_[p]) - 1) +
                  (((S.chi σ : ℤ_[p]ˣ) : ℤ_[p]) - 1) := by ring
            rw [this]
            refine lt_of_le_of_lt (PadicInt.nonarchimedean _ _) (max_lt ?_ hσ.1)
            rw [norm_mul, PadicInt.norm_units, one_mul]
            exact hτ.1
          · have : (σ * τ) • cs - cs = σ • (τ • cs - cs) + (σ • cs - cs) := by
              rw [smul_sub, mul_smul]
              ring
            rw [this]
            refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hσ.2)
            rw [S.isom]
            exact hτ.2
        inv_mem' := by
          intro σ hσ
          simp only [Set.mem_ofPred_eq] at hσ ⊢
          refine ⟨?_, ?_⟩
          · rw [map_inv, hinv]
            exact hσ.1
          · have : ‖σ⁻¹ • cs - cs‖ = ‖σ • cs - cs‖ := by
              rw [← S.isom σ, smul_sub, smul_inv_smul, norm_sub_rev]
            rw [this]
            exact hσ.2 }
    refine ⟨H, ?_, ?_⟩
    · show IsOpen {σ : G | ‖((S.chi σ : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ < δ ∧ ‖σ • cs - cs‖ < ‖cs‖ * (p : ℝ)⁻¹}
      exact (isOpen_lt (continuous_norm.comp (S.chi_cont.sub continuous_const)) continuous_const).inter
        (isOpen_lt (continuous_norm.comp ((S.orbit_cont cs).sub continuous_const)) continuous_const)
    · intro σ hσ
      obtain ⟨h1, h2⟩ := hσ
      set u : Cp := S.ι (((S.chi σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) with hu
      have hu1 : ‖u - 1‖ < (p : ℝ)⁻¹ := by
        have hd : dist ((((S.chi σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) - 1) 0 < δ := by
          rw [dist_zero_right, hinv]
          exact h1
        have := hδι hd
        rwa [dist_eq_norm, map_zero, sub_zero, map_sub, map_one] at this
      have hσcs : ‖σ • cs‖ = ‖cs‖ := S.isom σ cs
      have heq : connectionTwistFactor S cs σ - 1 = ((u - 1) * cs + (cs - σ • cs)) / (σ • cs) := by
        unfold connectionTwistFactor
        rw [← hu]
        field_simp [hden σ]
        ring
      rw [heq, norm_div, hσcs, div_le_iff₀ hcs0]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]
        nlinarith [norm_nonneg (u - 1)]
      · rw [norm_sub_rev]
        linarith

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem
