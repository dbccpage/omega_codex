import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ClassesOfZeros.CoordinatesAtZero
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.Nonpersistence.EigensectionMultiplication
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.NonzeroMultiplier
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.ClassesOfZeros.BlockLimit
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Statement


namespace AbsoluteGrothendieck.W82.Cm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' : ModAtEveryPrime X}

theorem clu_of_eqv_of_fine_depth_zero_atEveryPrime (hcl : ClassesOfPointAtEveryPrime p) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (hk : s.k = 0) {μ C : ℝ}
    (hf : s.Fine μ C) {x x' : z'.G.CC} (hx : z'.Cl x) (e : Eqv z'.β x x') {κ : z.G.CC} (h : s.Clu x κ) :
    s.Clu x' κ := by
  obtain ⟨κ0, hn, h2⟩ := cm_par_atEveryPrime s h
  obtain ⟨κ1, hn1, hd⟩ := hf.2.2.2.1 x hx
  have hx' := cm_cl_atEveryPrime hcl z' e hx
  obtain ⟨a, rfl⟩ := e
  have h3 : Eqv z.β κ0 (κ0 + z.β (s.π a)) := ⟨_, rfl⟩
  refine clu_of_eqv_of_depth_zero_atEveryPrime s hk (clu_of_norm_sub_le_atEveryPrime s hf hx' (cm_cl_atEveryPrime hcl z h3 hn.1) ?_) (eqv_beta_trans₂_atEveryPrime z (eqv_beta_symm₂_atEveryPrime z h3) h2)
  rw [show x + z'.β a - s.φ (κ0 + z.β (s.π a)) = (x - s.φ κ0) + (z'.β a - s.φ (z.β (s.π a))) by rw [map_add]; ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((hn.2 κ1 hn1.1).trans hd) (step_beta_atEveryPrime s hf.1.le hf.2.2.1 a))

open Classical in
theorem cm_one_atEveryPrime (hcl : ClassesOfPointAtEveryPrime p) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (hk : s.k = 0) {μ C : ℝ}
    (hf : s.Fine μ C) {κ : z.G.CC} (h1 : z.m κ = 1) {x x' : z'.G.CC} (hx : z'.Cl x) (hx' : z'.Cl x')
    (h : s.Clu x κ) (h' : s.Clu x' κ) : Eqv z'.β x' x ∧ z'.m x = 1 := by
  obtain ⟨XX, hX⟩ := (hcl X M' z').2.2.2.1
  obtain ⟨y, hy, e⟩ := hX.2.2 x hx
  obtain ⟨y', hy', e'⟩ := hX.2.2 x' hx'
  have hs := (hf.2.2.2.2.1 XX hX κ (by unfold PtAtEveryPrime.Cl; rw [h1]; exact one_pos)).1
  have m1 : y ∈ XX.filter fun x' => s.Clu x' κ :=
    Finset.mem_filter.mpr ⟨hy, clu_of_eqv_of_fine_depth_zero_atEveryPrime hcl s hk hf hx (eqv_beta_symm₂_atEveryPrime z' e) h⟩
  have m2 : y' ∈ XX.filter fun x' => s.Clu x' κ :=
    Finset.mem_filter.mpr ⟨hy', clu_of_eqv_of_fine_depth_zero_atEveryPrime hcl s hk hf hx' (eqv_beta_symm₂_atEveryPrime z' e') h'⟩
  have h3 : 0 < z'.m y := hX.1 y hy
  have h4 : 0 < z'.m y' := hX.1 y' hy'
  have h5 := Finset.single_le_sum (f := fun w => z'.m w) (fun _ _ => Nat.zero_le _) m1
  refine ⟨?_, by rw [(cm_m_atEveryPrime hcl z' e).1]; omega⟩
  by_cases hne : y = y'
  · exact eqv_beta_trans₂_atEveryPrime z' (eqv_beta_symm₂_atEveryPrime z' e') (hne ▸ e)
  · have h2 := Finset.sum_le_sum_of_subset (f := fun w => z'.m w)
      (Finset.insert_subset m1 (Finset.singleton_subset_iff.mpr m2))
    rw [Finset.sum_pair hne] at h2
    omega

theorem cm_kill_atEveryPrime (h : InAtEveryPrime p) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (hk : s.k = 0) {μ C : ℝ} (hf : s.Fine μ C)
    {κ : z.G.CC} (h1 : z.m κ = 1) {x : z'.G.CC} (hx : z'.Cl x) (hc : s.Clu x κ)
    (L : (Fin M'.R → z'.G.CC) →ₗ[z'.G.CC] z'.G.CC) {w : Fin M'.R → PowerSeries z'.G.CC} (hw : w ∈ z'.K x)
    (h0 : w ≠ 0) (hL : L (W72.ev0 w) = 0) {v : Fin M'.R → z'.G.CC} (hv : v ∈ Submodule.span z'.G.CC
      {v : Fin M'.R → z'.G.CC | ∃ x', s.Clu x' κ ∧ ∃ w' ∈ z'.K x', v = W72.ev0 w'}) : L v = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker L)).mpr ?_ hv
  rintro _ ⟨x', a1, w', a2, rfl⟩
  change L _ = 0
  by_cases hw' : w' = 0
  · rw [hw', show W72.ev0 (0 : Fin M'.R → PowerSeries z'.G.CC) = 0 from funext fun r => map_zero _, map_zero]
  have hfd := ((h.h.cl X M' z').2.2.2.2.2.2.1 x').1
  have hx' : z'.Cl x' := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨w', a2⟩, fun e => hw' (congrArg Subtype.val e)⟩
  obtain ⟨⟨a, ha⟩, hm⟩ := cm_one_atEveryPrime h.h.cl s hk hf h1 hx hx' hc a1
  have a3 := ConstantClassPlane.Top.scaledExp_smul_mem_eigenspace_atEveryPrime z' h.h.fn h.h.cl x' a a2
  rw [← ha] at a3
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨w, hw⟩ : z'.K x) fun e => h0 (congrArg Subtype.val e)).mp hm
    ⟨_, a3⟩
  have a4 : c • w = es (z'.β a) • w' := congrArg Subtype.val hc
  have a5 : W72.ev0 w' = c • W72.ev0 w := funext fun r => by
    have := congrArg PowerSeries.constantCoeff (congrFun a4 r)
    simp only [Pi.smul_apply, smul_eq_mul, map_mul] at this
    rw [show PowerSeries.constantCoeff (es (z'.β a)) = 1 by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [es], one_mul] at this
    simpa [W72.ev0] using this.symm
  rw [a5, map_smul, hL, smul_zero]

theorem cuspGenerator_conj_of_base_atEveryPrime {c : Fin X.n} {t y : X.F} {U : Subgroup X.F} {z : PtAtEveryPrime M} (hB : BaseAtEveryPrime A c t y U M z) {f : X.F}
    (hf : f ∈ U) : IsCuspGeneratorAtLevelAtEveryPrime M c (f * t) (f * y * f⁻¹) U := by
  obtain ⟨⟨b1, b2, b3, -, -⟩, -, b4, -⟩ := hB
  refine ⟨b1, b2, ?_, (b4 f hf).1, (b4 f hf).2⟩
  ext a
  rw [show f * t * X.x c * (f * t)⁻¹ = f * (t * X.x c * t⁻¹) * f⁻¹ by group, Subgroup.mem_inf, cyc_conj_iff,
    cyc_conj_iff (y := t * X.x c * t⁻¹), b3, Subgroup.mem_inf]
  refine and_congr_right fun _ => ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have := Subgroup.mul_mem _ (Subgroup.mul_mem _ hf h1) (Subgroup.inv_mem _ hf)
    rwa [show f * (f⁻¹ * a * f) * f⁻¹ = a by group] at this
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hf) h1) hf

theorem cm_y_ne_atEveryPrime (h : InAtEveryPrime p) {c : Fin X.n} {t y : X.F} {U : Subgroup X.F} (hY : IsCuspGeneratorAtLevelAtEveryPrime M c t y U) :
    y ≠ 1 ∧ y ∈ Cusp X.x := by
  refine ⟨fun e => ?_, c, t, (hY.2.2.1 ▸ self_cyc y : y ∈ Cyc (t * X.x c * t⁻¹) ⊓ U).1⟩
  obtain ⟨k, hk, h1⟩ := exists_pow_mem_of_isOpen₄_atEveryPrime hY.1 (t * X.x c * t⁻¹)
  have h2 : (t * X.x c * t⁻¹) ^ k ∈ Cyc y := hY.2.2.1 ▸ ⟨Subgroup.pow_mem _ (self_cyc _) k, h1⟩
  have h3 : Cyc y ≤ ⊥ := by
    rw [e, Cyc, Subgroup.zpowers_one_eq_bot]
    exact Subgroup.topologicalClosure_minimal _ le_rfl (by simp)
  exact (h.cen X c t _ (self_cyc _) (conj_ne_one_of_ne_one_atEveryPrime (cuspElement_ne_one_atEveryPrime X c))).1 k hk (h3 h2)

theorem ept_eq_ept_at_zero_atEveryPrime (h : InAtEveryPrime p) (hef : PointFormValueAtZeroAtEveryPrime p) (T : PreAtEveryPrime A) (z : PtAtEveryPrime M) (hz : z.Alg A) {g : Fin (M.d + 1) → T.KK}
    (hg : OmZAtEveryPrime T.toPre0AtEveryPrime z g) (h0 : g ≠ 0) {io : T.KK →+* z.G.CC} {q q' : z.G.De → X.F}
    (hq : IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io q) (hq' : IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io q') (h1 : ∑ j, z.G.θ j * io (g j) = 0)
    (j k : Fin (M.d + 1)) : EptAtEveryPrime z q j k = EptAtEveryPrime z q' j k := by
  have := (h.h.gal X A T.toPre0AtEveryPrime M.V M.ex.1).1
  obtain ⟨Dx, hD, -⟩ := (h.h.om X A T M.V M.ex.1).2
  rw [((((hef X A T M).2 z g io q hz hg hq).2 h1 h0).2 Dx hD).2,
    ((((hef X A T M).2 z g io q' hz hg hq').2 h1 h0).2 Dx hD).2]

end

end AbsoluteGrothendieck.W82.Cm
