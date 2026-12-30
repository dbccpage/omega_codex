import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.NewformZetaIntegrals.MatrixZetaIntegrals

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Polynomial

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.GodementJacquet (Mx TsF ex0 muM)
open GeneralLinearForms.LocalZetaFunction (LocalMatrixIntegral restrictToDetValuation TA ConjTransposeFourierTransform IsSimpleVector HasLevelAlong HasScalarZetaCoefficients Rep aJ Chr eulerPolynomial₃ qe)
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row IR TruncatedCornerCharacter)
open GeneralLinearForms.SpinorDefinitions (kv od TranslatedInnerProduct)
open GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral (norm_matrix_le_iff_entries)
namespace Ops

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {m n : ℕ}

theorem heckeAct_apply (ν : GL (Fin n) (kv v) →₀ ℂ) (φ : G k n → ℂ) (g) : aJ v ν φ g = ν.sum fun y c => c * φ (g * finitePlaceEmbedding v y) := by
  rw [aJ, act, Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
theorem heckeAct_eq_sum_support (ν : GL (Fin n) (kv v) →₀ ℂ) (φ : G k n → ℂ) : aJ v ν φ = ∑ y ∈ ν.support, ν y • R v y φ := by
  funext g; simp [heckeAct_apply, Finsupp.sum, R]
def RightTranslationMap₃ (x : GL (Fin n) (kv v)) : (G k n → ℂ) →ₗ[ℂ] G k n → ℂ := LinearMap.funLeft ℂ ℂ (· * finitePlaceEmbedding v x)
theorem order_det_and_norm_det_of_mem_integralGL {κ : GL (Fin n) (kv v)} (h : κ ∈ KO v n) : od κ.val.det = 0 ∧ ‖κ.val.det‖ = 1 := by
  have : od κ.val.det = 0 := by simp [od, IntegralOperatorLevel₂.valued_det_maximalCompact_eq_one v κ h]
  exact ⟨this, by simp [norm_eq_zpow_neg_order₂ (det_val_ne_zero κ), this]⟩

variable [AdeleTopologyProperties k] {F : CuspEigenformOfRank k m} {L : Loc F v} (B : L.Base)
instance : L.μ.IsAddHaarMeasure := L.haar
theorem p0 (l : ℕ) : L.ϖ.val ^ l ≠ 0 := pow_ne_zero _ L.ϖ.ne_zero
theorem TA_eq_sum_eulP_coeff (Ψ r φ) : TA v L.μ L.β Ψ r φ = ∑ i ∈ Finset.range (L.β.card + 1), ((eulerPolynomial₃ L.β).coeff i * qe v (m + 1) 0 (-(i : ℤ))) • L.T Ψ (r - i) φ := rfl
theorem neg (Ψ r φ) (h : ∀ x, Ψ x ≠ 0 → ‖x‖ ≤ 1) (hr : r < 0) : L.T Ψ r φ = 0 := by rw [Loc.T, cut_neg h hr, PoleOrderIdentity.io0]
theorem operator_eq_zero_of_neg (l r φ) (hr : r < 0) : L.T (L.LevelIndicator₂ l) r φ = 0 := neg _ _ _ (fun _ h => (ite_ne_right_iff.1 h).1.1) hr
theorem vol (l) : ∃ r > (0 : ℝ), L.vol l = r := let ⟨V, h, e⟩ := exists_pos_integral_eq_volume (m := m) L.μ (p0 l); ⟨V, h, e _ _⟩
theorem vol_ne_zero₂ (l) : L.vol l ≠ 0 := let ⟨_, h, e⟩ := vol (L := L) l; e ▸ ofReal_ne_zero.2 h.ne'
theorem mv (Ψ φ r) (g : GL (Fin (m + 1)) (kv v)) :
    L.T (fun x => Ψ (of.symm (g⁻¹.val * of x))) r φ = (‖g.val.det‖ ^ (m + 1) : ℝ) • R v g (L.T Ψ (r - od g.val.det) φ) ∧
    L.T (fun x => Ψ (of.symm (of x * g⁻¹.val))) r φ = (‖g.val.det‖ ^ (m + 1) : ℝ) • L.T Ψ (r - od g.val.det) (R v g φ) :=
  ⟨funext fun h => (move L.μ _ Ψ φ r g h).1, funext fun h => (move L.μ _ Ψ φ r g h).2⟩

theorem fin (Ψ) (hΨ : Ψ ∈ TsF (kv v) (m + 1)) (φ) (h : F.V φ) : ∀ᶠ r in cofinite, TA v L.μ L.β Ψ r φ = 0 := by
  obtain rfl | h := h
  · exact .of_forall fun r => by simp [TA, LocalGammaSpanEigenrelation.ioZ]
  obtain ⟨g, P, Q, hg, hR, e⟩ := L.eq
  obtain ⟨o, ho⟩ := s_WhittakerRays_St_o0 k v F.f F.eigen
  obtain ⟨P₁, Q₁, σ, p, q₁, ord, hs⟩ := s_LocalZetaFunction_seriesQuotientWithOrders k v L.μ F.f o g φ h ho hg
  obtain ⟨e₁, hi⟩ := s_LocalZetaFunction_St_o2s k v L.μ F.f o L.β ho (fun z hz => ord z hz ▸
    mult (fun z hz => (L.roots.2 z hz).1) hR.1 p (LocalLevelPolarisation.rational_representation_cross_mul_eq (q1 v) hR ⟨q₁, σ, hs⟩) e hz) φ h Ψ hΨ
  obtain ⟨e₀, lo⟩ := (s_LocalZetaFunction_St_ser k v _ L.μ _ (finitePlaceEmbedding v) 0 1 0 one_ne_zero (fun _ _ _ => rfl) (by simp) Ψ hΨ).1
  refine (Set.finite_Icc e₀ e₁).subset fun r hr => ⟨not_lt.1 fun c => hr (Finset.sum_eq_zero fun i _ => ?_), not_lt.1 fun c => hr (hi r c)⟩
  rw [lo _ (by omega), PoleOrderIdentity.io0, smul_zero]
theorem hasFiniteSupport_smul_zetaOperator {Ψ} (hΨ : Ψ ∈ TsF (kv v) (m + 1)) {φ} (h : F.V φ) (a : ℤ → ℂ) : Function.HasFiniteSupport fun r => a r • TA v L.μ L.β Ψ r φ :=
  Set.Finite.subset (fin Ψ hΨ φ h) fun _ hr => right_ne_zero_of_smul hr

include B
theorem p1 (l : ℕ) : ‖L.ϖ.val ^ l‖ ≤ 1 := B.pow l ▸ inv_le_one_of_one_le₀ (one_le_pow₀ B.q1.le)
theorem tsI (l) : L.LevelIndicator₂ l ∈ TsF (kv v) (m + 1) := (ft1 L.μ L.dif.2 (p0 l) (p1 B l)).1
theorem lin (Ψ) (hΨ : Ψ ∈ TsF (kv v) (m + 1)) (Ψ') (hΨ' : Ψ' ∈ TsF (kv v) (m + 1)) (φ φ' r) (b : ℂ) (h : F.V φ) (h' : F.V φ') : L.T Ψ r φ ∈ spn {v} φ ∧
    L.T (b • Ψ + Ψ') r φ = b • L.T Ψ r φ + L.T Ψ' r φ ∧ L.T Ψ r (b • φ + φ') = b • L.T Ψ r φ + L.T Ψ r φ' := by
  obtain ⟨l, a, a'⟩ := ((B.lev φ h).and (B.lev φ' h')).exists
  obtain ⟨ν, -, e⟩ := s_LocalZetaFunction_truncatedOperatorFiniteSum k v _ L.μ _ r (p0 l) Ψ hΨ
  exact ⟨(B.mem _ _).2 ⟨ν, funext fun g => (e _ _ φ a g).trans (heckeAct_apply ..).symm⟩, integral_cutD_smul_add L.μ (p0 l) r hΨ hΨ' a b,
    LocalGammaSpanEigenrelation.integralOperator_linear_of_level s_LocalZetaFunction_truncatedOperatorFiniteSum L.μ _ Ψ hΨ r φ φ' b _ _ (p0 l) (p0 l) a a'⟩
theorem zetaOperator_mem_span {Ψ} (hΨ : Ψ ∈ TsF (kv v) (m + 1)) {φ} (h : F.V φ) (r) : TA v L.μ L.β Ψ r φ ∈ spn {v} φ :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (lin B Ψ hΨ Ψ hΨ φ φ _ 0 h h).1
theorem V_R {φ} (h : F.V φ) (x) : F.V (R v x φ) := let ⟨_, s, u⟩ := B.sub; (u _).1 ((s φ ((u φ).2 h)).2 x)

theorem Il_biinvariant (l : ℕ) (κ : GL (Fin (m + 1)) (kv v)) (h : κ ∈ KO v (m + 1)) (h' : Row v (L.ϖ.val ^ l) κ.val) (x : Mx (m + 1) (kv v)) :
    L.LevelIndicator₂ l (of.symm (κ⁻¹.val * of x)) = L.LevelIndicator₂ l x ∧ L.LevelIndicator₂ l (of.symm (of x * κ.val)) = L.LevelIndicator₂ l x := by
  obtain ⟨H, hH⟩ := B.grp l
  have a : ∀ κ ∈ H, ‖(of.symm κ.val : Mx (m + 1) (kv v))‖ ≤ 1 ∧ Row v (L.ϖ.val ^ l) (of.symm κ.val) := fun κ h =>
    ⟨(norm_matrix_le_iff_entries _ _ zero_le_one).2 fun a b => (((adelicAnalysis_aux_three_holds k _).ko v κ).1 ((hH κ).1 h).1 a b).1, ((hH κ).1 h).2⟩
  have b := (hH κ).2 ⟨h, h'⟩
  unfold Loc.LevelIndicator₂ IR
  refine ⟨if_congr ⟨fun c => ?_, fun c => ?_⟩ rfl rfl, if_congr ⟨fun c => ?_, fun c => ?_⟩ rfl rfl⟩
  · simpa only [Equiv.apply_symm_apply, Units.mul_inv_cancel_left, Equiv.symm_apply_apply] using integral_lastRow_mul (a _ b) c
  · simpa only [Equiv.apply_symm_apply] using integral_lastRow_mul (a _ (H.inv_mem b)) c
  swap
  · simpa only [Equiv.apply_symm_apply] using integral_lastRow_mul c (a _ b)
  · simpa only [Equiv.apply_symm_apply, Units.mul_inv_cancel_right, Equiv.symm_apply_apply] using integral_lastRow_mul c (a _ (H.inv_mem b))
theorem fix (l r φ) : Fix v l (L.T (L.LevelIndicator₂ l) r φ) := (B.fix _ _).2 fun κ h h' g => by
  have := congrFun (mv (L := L) (L.LevelIndicator₂ l) φ r κ).1 g
  simp only [(Il_biinvariant B l κ h h' _).1, order_det_and_norm_det_of_mem_integralGL h, one_pow, one_smul, sub_zero] at this
  exact this.symm
theorem mean (l) (t : kv v) (t0 : t ≠ 0) : ∃ ν : GL (Fin (m + 1)) (kv v) →₀ ℂ, (∀ κ ∈ ν.support, κ ∈ KO v (m + 1) ∧ Row v (L.ϖ.val ^ l) κ.val) ∧
    (ν.sum fun _ b => b) = 1 ∧ ∀ φ, HasLevelAlong v (finitePlaceEmbedding v) t φ → L.e l φ = aJ v ν φ := by
  obtain ⟨ν, s, e⟩ := LocalLevelBoundWhittakerSum.fsum' adelic_analysis_basis_statement numberFieldPlaces_residueCard_holds s_GodementJacquet_St_lcF _ L.μ t 0 t0 _ (tsI B l)
  have a : ∀ φ, HasLevelAlong v (finitePlaceEmbedding v) t φ → L.e l φ = aJ v ((L.vol l)⁻¹ • ν) φ := fun φ h => funext fun g => by
    rw [heckeAct_apply, Finsupp.sum_smul_index' fun _ => zero_mul _, Loc.e, Pi.smul_apply, Loc.T, e _ _ φ h, Finsupp.smul_sum]
    simp only [smul_mul_assoc]
  refine ⟨_, fun κ h => ?_, ?_, a⟩
  · have := s κ (Finsupp.support_smul h)
    have c := (ite_ne_right_iff.1 this.2).1
    exact ⟨mem_integralGL_of_norm_le_one₂ c.1 (by simpa using this.1), c.2⟩
  · have := congrFun (a 1 fun _ _ _ => rfl) 1
    simp only [heckeAct_apply, Pi.one_apply, mul_one] at this
    exact this.symm.trans (inv_mul_cancel₀ (vol_ne_zero₂ l))
theorem right (l Ψ) (hΨ : Ψ ∈ TsF (kv v) (m + 1)) (i : ∀ κ ∈ KO v (m + 1), Row v (L.ϖ.val ^ l) κ.val → ∀ x, Ψ (of.symm (of x * κ.val)) = Ψ x)
    (r φ) (h : F.V φ) : L.T Ψ r φ = L.T Ψ r (L.e l φ) := by
  obtain ⟨l', a⟩ := (B.lev φ h).exists
  obtain ⟨ν, s, o, e⟩ := mean B l _ (p0 (L := L) l')
  obtain ⟨U, -, u⟩ := B.sub
  have : ∀ S ⊆ ν.support, L.T Ψ r (∑ y ∈ S, ν y • R v y φ) = (∑ y ∈ S, ν y) • L.T Ψ r φ := fun S hS => by
    induction S using Finset.induction_on with
    | empty => simp [Loc.T, LocalGammaSpanEigenrelation.ioZ]
    | insert y S hy ih =>
      obtain ⟨c, c'⟩ := s y (hS (Finset.mem_insert_self ..))
      have := (mv (L := L) Ψ φ r y).2
      simp only [← i y c c' (of.symm (_ * y⁻¹.val)), Equiv.apply_symm_apply, Units.inv_mul_cancel_right, Equiv.symm_apply_apply, order_det_and_norm_det_of_mem_integralGL c, one_pow, one_smul, sub_zero] at this
      rw [Finset.sum_insert hy, Finset.sum_insert hy, (lin B Ψ hΨ Ψ hΨ _ _ r _ (V_R B h y) ((u _).1 (U.sum_mem fun z _ => U.smul_mem _ ((u _).2 (V_R B h z))))).2.2,
        ih ((Finset.subset_insert ..).trans hS), add_smul, ← this]
  rw [e φ a, heckeAct_eq_sum_support, this _ le_rfl, show ∑ y ∈ ν.support, ν y = 1 from o, one_smul]
theorem proj (l φ) : Fix v l (L.e l φ) ∧ (Fix v l φ → L.e l φ = φ) := by
  obtain ⟨U, u⟩ := B.fix_sub l
  obtain ⟨ν, s, o, e⟩ := mean B l _ (p0 (L := L) l)
  refine ⟨(u _).1 (U.smul_mem _ ((u _).2 (fix B _ _ _))), fun h => ?_⟩
  rw [e φ (B.fix_lev l φ h).1, heckeAct_eq_sum_support, Finset.sum_congr rfl fun y hy => by rw [show R v y φ = φ from funext ((B.fix l φ).1 h y (s y hy).1 (s y hy).2)],
    ← Finset.sum_smul, show ∑ y ∈ ν.support, ν y = 1 from o, one_smul]
end Ops

open Ops in
theorem s_ops (base : St_base) : St_ops := fun k _ _ _ m F v L => by
  have B := base k m F v L
  refine ⟨lin B, fin, mv, fun l => ?_, mean B, right B, fun l r φ => ⟨fix B l r φ, operator_eq_zero_of_neg l r φ⟩, proj B, neg, fun Ψ hΨ Ψ' hΨ' φ φ' X b h h' => ⟨?_, ?_, ?_⟩,
    fun Ψ hΨ φ h X X0 g => ⟨⟨comp_homeomorph_mem_testFunctions hΨ (hL g⁻¹), comp_homeomorph_mem_testFunctions hΨ (hR g⁻¹)⟩, ?_⟩, fun l φ h => ⟨fun r => ⟨zetaOperator_mem_span B (tsI B l) h r, ?_⟩, ?_, fun N hN X => ?_⟩⟩
  · obtain ⟨a, b, c⟩ := ft1 (m := m) L.μ L.dif.2 (p0 l) (p1 B l)
    exact ⟨a, b, c, vol l⟩
  · exact finsum_induction (· ∈ spn {v} φ) (zero_mem _) (fun _ _ => add_mem) fun r => Submodule.smul_mem _ _ (zetaOperator_mem_span B hΨ h r)
  · rw [Loc.Y, Loc.Y, Loc.Y, smul_finsum' _ (hasFiniteSupport_smul_zetaOperator hΨ h _), ← finsum_add_distrib (by simpa only [smul_smul] using hasFiniteSupport_smul_zetaOperator hΨ h _) (hasFiniteSupport_smul_zetaOperator hΨ' h _)]
    simp only [TA_eq_sum_eulP_coeff, (lin B Ψ hΨ Ψ' hΨ' φ φ' _ b h h').2.1, smul_add, Finset.sum_add_distrib, smul_comm _ b, ← Finset.smul_sum]
  · rw [Loc.Y, Loc.Y, Loc.Y, smul_finsum' _ (hasFiniteSupport_smul_zetaOperator hΨ h _), ← finsum_add_distrib (by simpa only [smul_smul] using hasFiniteSupport_smul_zetaOperator hΨ h _) (hasFiniteSupport_smul_zetaOperator hΨ h' _)]
    simp only [TA_eq_sum_eulP_coeff, (lin B Ψ hΨ Ψ' hΨ' φ φ' _ b h h').2.2, smul_add, Finset.sum_add_distrib, smul_comm _ b, ← Finset.smul_sum]
  · have s0 : (√(q v) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (one_pos.trans B.q1)).ne'
    have c : ∀ f : ℤ → G k (m + 1) → ℂ, ∑ᶠ r : ℤ, ((√(q v) : ℂ) ^ (m + 2) * X) ^ r • (‖g.val.det‖ ^ (m + 1) : ℝ) • f (r - od g.val.det) =
        (X / (√(q v) : ℂ) ^ m) ^ od g.val.det • ∑ᶠ r : ℤ, ((√(q v) : ℂ) ^ (m + 2) * X) ^ r • f r := fun f => by
      rw [← finsum_comp_equiv (Equiv.addRight (od g.val.det)), smul_finsum]
      refine finsum_congr fun r => ?_
      rw [Equiv.coe_addRight, add_sub_cancel_right, ← Complex.coe_smul, smul_smul, smul_smul, zpow_add₀ (mul_ne_zero (pow_ne_zero _ s0) X0), norm_eq_zpow_neg_order₂ (det_val_ne_zero g), mul_assoc, mul_comm]
      congr 2
      rw [← zpow_natCast _ (m + 1), ← _root_.zpow_mul, neg_mul_comm, mul_comm (od _), _root_.zpow_mul, ofReal_zpow, ← mul_zpow, ← Real.sq_sqrt (zero_le_one.trans B.q1.le), Real.sqrt_sq (Real.sqrt_nonneg _)]
      congr 1
      rw [_root_.zpow_neg, zpow_natCast]
      push_cast
      field_simp
      ring
    constructor
    · rw [show R v g (L.Y Ψ X φ) = _ from map_finsum (RightTranslationMap₃ g) (hasFiniteSupport_smul_zetaOperator hΨ h _)]
      simp only [map_smul]
      rw [← c]
      refine finsum_congr fun r => ?_
      simp only [TA_eq_sum_eulP_coeff, (mv Ψ φ _ g).1, map_sum, map_smul, Finset.smul_sum, smul_comm (‖g.val.det‖ ^ (m + 1) : ℝ), sub_right_comm _ _ (od _)]
      rfl
    · rw [Loc.Y, Loc.Y, ← c]
      simp only [TA_eq_sum_eulP_coeff, (mv Ψ φ _ g).2, Finset.smul_sum, smul_comm (‖g.val.det‖ ^ (m + 1) : ℝ), sub_right_comm _ _ (od _)]
  · obtain ⟨U, u⟩ := B.fix_sub l
    exact (u _).1 (U.sum_mem fun _ _ => U.smul_mem _ ((u _).2 (fix B _ _ _)))
  · rw [TA_eq_sum_eulP_coeff, Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => by rw [operator_eq_zero_of_neg _ _ _ (by omega), smul_zero], Polynomial.coeff_zero_eq_eval_zero,
      PoleOrderIdentity.eulerPolynomial_eval_zero, Loc.e, smul_inv_smul₀ (vol_ne_zero₂ l)]
    simp [qe]
  · rw [Loc.NormalizedLevelZetaSeries, Loc.Y, finsum_eq_sum_of_support_subset _ (s := (Finset.range (N + 1)).map Nat.castEmbedding) fun r hr => ?_, Finset.sum_map, Finset.smul_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [smul_smul, Nat.castEmbedding_apply, zpow_natCast]
      congr 1; ring
    have hr := right_ne_zero_of_smul hr
    have a : 0 ≤ r := not_lt.1 fun c => hr (Finset.sum_eq_zero fun i _ => smul_eq_zero_of_right _ (operator_eq_zero_of_neg _ _ _ (by omega)))
    have b : r ≤ N := not_lt.1 fun c => hr (hN r c)
    exact Finset.mem_map.2 ⟨r.toNat, Finset.mem_range.2 (by omega), by simpa⟩

end GeneralLinearForms.Newforms
