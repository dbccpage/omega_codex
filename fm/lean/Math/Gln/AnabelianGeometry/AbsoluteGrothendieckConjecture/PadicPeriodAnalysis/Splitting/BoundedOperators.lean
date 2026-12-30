import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.SectionSpace

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries Filter Topology

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g n : ℕ}

def matrixColumn (M : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')) (j : Fin n) :
    Fin n → MvPowerSeries (Fin g) C' :=
  fun i => M i j

theorem matrixColumn_mem {e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')} {r : ℝ}
    (he : ∀ i j, e i j ∈ tateAlgebraEqualRadius C' g r) (hee : e * e = e) (j : Fin n) :
    matrixColumn e j ∈ idempotentBundleSections e r := by
  refine ⟨fun i => he i j, funext fun i => ?_⟩
  have := congrFun (congrFun hee i) j
  rw [Matrix.mul_apply] at this
  rw [Matrix.mulVec, dotProduct]
  exact this

theorem section_eq_sum_smul_matrixColumn {e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')} {r : ℝ}
    {w : Fin n → MvPowerSeries (Fin g) C'} (hw : w ∈ idempotentBundleSections e r) :
    w = ∑ j, w j • matrixColumn e j := by
  conv_lhs => rw [← hw.2]
  funext i
  rw [Finset.sum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, matrixColumn, mul_comm]

section bundle

variable {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}

def derivationBoundAtRadius (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')) (r : ℝ) :
    Prop :=
  ∀ f ∈ tateAlgebraEqualRadius C' g r, d f ∈ tateAlgebraEqualRadius C' g r ∧
    polyradiusGaussNorm (fun _ : Fin g => r) (d f) ≤ polyradiusGaussNorm (fun _ : Fin g => r) f / r

theorem derivationBoundAtRadius_of_star {G : Type*} [Group G] [TopologicalSpace G]
    {actC : G →* RingAut C'} {act' : G →* RingAut (MvPowerSeries (Fin g) C')}
    (hS : isPolydiscActionSetting p actC act' d) {r : ℝ} (hrad : r ∈ admissibleNormRadii C' p) : derivationBoundAtRadius d r :=
  hS.2.2.2.2.2.2 r hrad

theorem derivation_powerSeries_C_eq_zero (a : C') : d (MvPowerSeries.C a : MvPowerSeries (Fin g) C') = 0 := by
  rw [MvPowerSeries.c_eq_algebraMap]
  exact d.map_algebraMap a

theorem act_mvPowerSeries_C {G : Type*} [Group G] [TopologicalSpace G]
    {actC : G →* RingAut C'} {act' : G →* RingAut (MvPowerSeries (Fin g) C')}
    (hS : isPolydiscActionSetting p actC act' d) (σ : G) (a : C') :
    act' σ (MvPowerSeries.C a) = MvPowerSeries.C (actC σ a) := by
  have h := hS.2.2.1 σ a 1
  rwa [mul_one, map_one, mul_one] at h

variable (B : polydiscConnectionBundle p C' g act d)

theorem connection_smul_of_mem_sections {r : ℝ} (hrad : r ∈ admissibleNormRadii C' p) (a : C')
    {w : Fin B.n → MvPowerSeries (Fin g) C'} (hw : w ∈ idempotentBundleSections (B.e r) r) :
    B.na (a • w) = a • B.na w := by
  rw [← Csmul_eq, B.nabla_leibniz r hrad _ (C_mem_tateAlgebraEqualRadius₇ r a) w hw, derivation_powerSeries_C_eq_zero, zero_smul, zero_add,
    Csmul_eq]

theorem exists_vectorGaussNorm_connection_le {r : ℝ} (hr : 0 < r) (hrad : r ∈ admissibleNormRadii C' p) (hd : derivationBoundAtRadius d r) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ w ∈ idempotentBundleSections (B.e r) r, vectorGaussNorm r (B.na w) ≤ c * vectorGaussNorm r w := by
  set col := matrixColumn (B.e r)
  have hcol : ∀ j, col j ∈ idempotentBundleSections (B.e r) r := matrixColumn_mem (B.e_mem r hrad) (B.e_idem r hrad)
  set a : Fin B.n → ℝ := fun j => vectorGaussNorm r (col j) / r + vectorGaussNorm r (B.na (col j))
  have ha0 : ∀ j, 0 ≤ a j := fun j =>
    add_nonneg (div_nonneg (vectorGaussNorm_nonneg₄ r _) hr.le) (vectorGaussNorm_nonneg₄ r _)
  have hc0 : 0 ≤ ∑ j, a j := Finset.sum_nonneg fun j _ => ha0 j
  refine ⟨∑ j, a j, hc0, fun w hw => ?_⟩
  have hwn := vectorGaussNorm_nonneg₄ r w
  have hdec : B.na w = ∑ j, (d (w j) • col j + w j • B.na (col j)) := by
    conv_lhs => rw [section_eq_sum_smul_matrixColumn hw]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => B.nabla_leibniz r hrad _ (hw.1 j) _ (hcol j)
  rw [hdec]
  refine vnorm_sum_le hr _ _ (fun j _ i => ?_) (mul_nonneg hc0 hwn) fun j _ => ?_
  · exact (tateAlgebraEqualRadius C' g r).add_mem ((tateAlgebraEqualRadius C' g r).mul_mem (hd _ (hw.1 j)).1 ((hcol j).1 i))
      ((tateAlgebraEqualRadius C' g r).mul_mem (hw.1 j) ((B.connectionMem r hrad _ (hcol j)).1 i))
  have hgw : polyradiusGaussNorm (fun _ : Fin g => r) (w j) ≤ vectorGaussNorm r w := gauss_le_vnorm r w j
  have h1 : vectorGaussNorm r (d (w j) • col j) ≤ vectorGaussNorm r w * (vectorGaussNorm r (col j) / r) := by
    refine (vnorm_fsmul_le hr (hd _ (hw.1 j)).1 (hcol j).1).trans ?_
    calc polyradiusGaussNorm (fun _ : Fin g => r) (d (w j)) * vectorGaussNorm r (col j)
        ≤ (vectorGaussNorm r w / r) * vectorGaussNorm r (col j) :=
          mul_le_mul_of_nonneg_right ((hd _ (hw.1 j)).2.trans
            (div_le_div_of_nonneg_right hgw hr.le)) (vectorGaussNorm_nonneg₄ r _)
      _ = vectorGaussNorm r w * (vectorGaussNorm r (col j) / r) := by ring
  have h2 : vectorGaussNorm r (w j • B.na (col j)) ≤ vectorGaussNorm r w * vectorGaussNorm r (B.na (col j)) :=
    (vnorm_fsmul_le hr (hw.1 j) (B.connectionMem r hrad _ (hcol j)).1).trans
      (mul_le_mul_of_nonneg_right hgw (vectorGaussNorm_nonneg₄ r _))
  have hsum : vectorGaussNorm r (d (w j) • col j + w j • B.na (col j)) ≤ vectorGaussNorm r w * a j := by
    refine (vnorm_add_le hr (fun i => (tateAlgebraEqualRadius C' g r).mul_mem (hd _ (hw.1 j)).1
      ((hcol j).1 i)) (fun i => (tateAlgebraEqualRadius C' g r).mul_mem (hw.1 j)
        ((B.connectionMem r hrad _ (hcol j)).1 i))).trans (max_le ?_ ?_)
    · exact h1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (vectorGaussNorm_nonneg₄ r _)) hwn)
    · exact h2.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (div_nonneg (vectorGaussNorm_nonneg₄ r _) hr.le)) hwn)
  refine hsum.trans ?_
  rw [mul_comm (∑ j, a j)]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => ha0 j) (Finset.mem_univ j)) hwn

variable {r : ℝ} (hr : 0 < r) (hrad : r ∈ admissibleNormRadii C' p) (hd : derivationBoundAtRadius d r)

def connectionLinearMap : bundleSectionSpace B hr →ₗ[C'] bundleSectionSpace B hr where
  toFun w := normedSections.mk hr (B.na w.vec) (B.connectionMem r hrad _ w.vec_mem)
  map_add' v w := normedSections.ext (by simp only [normedSections.vec_mk, normedSections.vec_add, map_add])
  map_smul' a w := normedSections.ext (by
    simp only [normedSections.vec_mk, normedSections.vec_smul, RingHom.id_apply]
    exact connection_smul_of_mem_sections B hrad a w.vec_mem)

def connectionContinuousLinearMap : bundleSectionSpace B hr →L[C'] bundleSectionSpace B hr :=
  (connectionLinearMap B hr hrad).mkContinuous (Classical.choose (exists_vectorGaussNorm_connection_le B hr hrad hd)) fun w =>
    (Classical.choose_spec (exists_vectorGaussNorm_connection_le B hr hrad hd)).2 w.vec w.vec_mem

@[simp] theorem connectionContinuousLinearMap_vec (w : bundleSectionSpace B hr) : (connectionContinuousLinearMap B hr hrad hd w).vec = B.na w.vec :=
  rfl

theorem connectionContinuousLinearMap_pow_vec (k : ℕ) (w : bundleSectionSpace B hr) :
    ((connectionContinuousLinearMap B hr hrad hd ^ k) w).vec = connectionIterate B k w.vec := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ContinuousLinearMap.mul_apply, ih, connectionContinuousLinearMap_vec, connectionIterate, connectionIterate,
      Function.iterate_succ_apply]

def shiftedConnectionOperator (x : C') : bundleSectionSpace B hr →L[C'] bundleSectionSpace B hr :=
  connectionContinuousLinearMap B hr hrad hd - x • 1

@[simp] theorem shiftedConnectionOperator_vec (x : C') (w : bundleSectionSpace B hr) :
    (shiftedConnectionOperator B hr hrad hd x w).vec = shiftedConnection B x w.vec := by
  simp only [shiftedConnectionOperator, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, normedSections.vec_sub, normedSections.vec_smul, connectionContinuousLinearMap_vec, shiftedConnection,
    Csmul_eq]

theorem shiftedConnectionOperator_pow_vec (x : C') (k : ℕ) (w : bundleSectionSpace B hr) :
    ((shiftedConnectionOperator B hr hrad hd x ^ k) w).vec = (shiftedConnection B x)^[k] w.vec := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ContinuousLinearMap.mul_apply, ih, shiftedConnectionOperator_vec, Function.iterate_succ_apply]

def normalizedShiftedConnectionOperator (x la' : C') : bundleSectionSpace B hr →L[C'] bundleSectionSpace B hr :=
  la'⁻¹ • shiftedConnectionOperator B hr hrad hd x

@[simp] theorem normalizedShiftedConnectionOperator_vec (x la' : C') (w : bundleSectionSpace B hr) :
    (normalizedShiftedConnectionOperator B hr hrad hd x la' w).vec = normalizedShiftedConnection B x la' w.vec := by
  simp only [normalizedShiftedConnectionOperator, ContinuousLinearMap.smul_apply, normedSections.vec_smul, shiftedConnectionOperator_vec, normalizedShiftedConnection,
    Csmul_eq]

theorem normalizedShiftedConnectionOperator_pow_vec (x la' : C') (k : ℕ) (w : bundleSectionSpace B hr) :
    ((normalizedShiftedConnectionOperator B hr hrad hd x la' ^ k) w).vec = (normalizedShiftedConnection B x la')^[k] w.vec := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ContinuousLinearMap.mul_apply, ih, normalizedShiftedConnectionOperator_vec, Function.iterate_succ_apply]

theorem sectionsOfGrowthLe_iff (x : C') (t : ℝ) (w : bundleSectionSpace B hr) :
    w.vec ∈ sectionsOfGrowthLe B x t r ↔ ∀ s : ℝ, t < s → ∃ K : ℝ, ∀ k : ℕ,
      ‖(shiftedConnectionOperator B hr hrad hd x ^ k) w‖ ≤ K * s ^ k := by
  simp only [sectionsOfGrowthLe, Set.mem_setOf_eq, normedSections.norm_def, shiftedConnectionOperator_pow_vec]
  exact ⟨fun h => h.2, fun h => ⟨w.vec_mem, h⟩⟩

def sectionActionHom (σ : G) : bundleSectionSpace B hr →+ bundleSectionSpace B hr where
  toFun w := normedSections.mk hr (B.ρ σ w.vec) (B.ρ_mem r hrad σ _ w.vec_mem)
  map_zero' := normedSections.ext (by simp only [normedSections.vec_mk, normedSections.vec_zero, map_zero])
  map_add' v w := normedSections.ext (by simp only [normedSections.vec_mk, normedSections.vec_add, map_add])

@[simp] theorem sectionActionHom_vec (σ : G) (w : bundleSectionSpace B hr) :
    (sectionActionHom B hr hrad σ w).vec = B.ρ σ w.vec :=
  rfl

theorem sectionActionHom_bound (σ : G) : ∃ K : ℝ, ∀ w : bundleSectionSpace B hr, ‖sectionActionHom B hr hrad σ w‖ ≤ K * ‖w‖ :=
  (B.ρ_bdd r hrad σ).imp fun _ hK w => hK w.vec w.vec_mem

theorem sectionActionHom_continuous (σ : G) : Continuous (sectionActionHom B hr hrad σ) := by
  obtain ⟨K, hK⟩ := sectionActionHom_bound B hr hrad σ
  exact AddMonoidHomClass.continuous_of_bound _ K hK

theorem sectionActionHom_smul (σ : G) {a b : C'}
    (hab : act σ (MvPowerSeries.C a) = MvPowerSeries.C b) (w : bundleSectionSpace B hr) :
    sectionActionHom B hr hrad σ (a • w) = b • sectionActionHom B hr hrad σ w :=
  normedSections.ext (by
    simp only [sectionActionHom_vec, normedSections.vec_smul]
    rw [← Csmul_eq, B.ρ_semi r hrad σ _ (C_mem_tateAlgebraEqualRadius₇ r a) _ w.vec_mem, hab, Csmul_eq])

theorem sectionActionHom_naL (σ : G) (w : bundleSectionSpace B hr) :
    sectionActionHom B hr hrad σ (connectionContinuousLinearMap B hr hrad hd w) =
      B.v σ • connectionContinuousLinearMap B hr hrad hd (sectionActionHom B hr hrad σ w) :=
  normedSections.ext (by
    simp only [sectionActionHom_vec, connectionContinuousLinearMap_vec, normedSections.vec_smul]
    rw [B.rho_nabla r hrad σ _ w.vec_mem, Csmul_eq])

end bundle

section restr

variable {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}
  (B : polydiscConnectionBundle p C' g act d) {r r' : ℝ}

theorem sec_restr (hr' : 0 < r') (hrad : r ∈ admissibleNormRadii C' p)
    (hrad' : r' ∈ admissibleNormRadii C' p) (hle : r' ≤ r) {w : Fin B.n → MvPowerSeries (Fin g) C'}
    (hw : w ∈ idempotentBundleSections (B.e r) r) : w ∈ idempotentBundleSections (B.e r') r' := by
  refine ⟨(vnorm_restr hr' hle hw.1).1, ?_⟩
  rw [← hw.2, Matrix.mulVec_mulVec, (B.idempotent_compat r hrad r' hrad' hle).2]

end restr

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
