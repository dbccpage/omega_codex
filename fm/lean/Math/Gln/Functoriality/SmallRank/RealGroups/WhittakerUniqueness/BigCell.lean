import Gln.Functoriality.SmallRank.RealGroups.WhittakerUniqueness.Intertwiners
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient
section
open Set Filter Topology MeasureTheory NormedSpace
open scoped Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalHarmonicAnalysis.RealWhittakerUniqueness
open SymplecticTransfer IntertwinerWhittakerLemmas
open Matrix
variable {n : ℕ} {u u' v v' s M : Mx n}
theorem Uni.lt (h : Uni u) {i j : Fin n} (e : j < i) : u i j = 0 := h.up e
def rj (M : Mx n) : Mx n := M.submatrix id Fin.rev
theorem rj_mul_left (u M : Mx n) : rj (u * M) = u * rj M := rfl
def OO (M : Mx n) : Prop := ∀ j, IsUnit (bl j (rj M)).det
theorem mul_mem_bigCell (h : Uni u) (hs : Mon s Fin.revPerm) (h' : Uni u') : OO (u * s * u') := fun j => by
  rw [Matrix.mul_assoc, rj_mul_left, block_mul_of_upper h.up, det_mul]
  refine (isUnit_det_block_of_upper h.up h.det j).mul ?_
  rw [det_of_lowerTriangular _ fun a b (e : a < b) => ?_, isUnit_iff_ne_zero]
  · refine Finset.prod_ne_zero_iff.2 fun a _ => ?_
    rw [bl_apply₂]; split_ifs
    · simpa [rj, hs.row, h'.dg] using hs.2 a
    · simp
  · rw [bl_apply₂, one_apply_ne e.ne]; split_ifs
    · simp [rj, hs.row, h'.lt (show b.rev < a.rev from Fin.rev_lt_rev.2 e)]
    · rfl
theorem rev_of {σ} (h : Uni u) (hs : Mon s σ) (h' : Uni u') (o : OO (u * s * u')) : σ = Fin.revPerm := by
  have le : ∀ a, (σ a : ℕ) ≤ a.rev := fun a => by
    by_contra! c
    have := o a
    rw [Matrix.mul_assoc, rj_mul_left, block_mul_of_upper h.up, det_mul] at this
    refine (isUnit_of_mul_isUnit_right this).ne_zero (det_eq_zero_of_row_eq_zero a fun b => ?_)
    rw [bl_apply₂]; split_ifs with p
    · simp [rj, hs.row, h'.lt (show b.rev < σ a from (Fin.rev_le_rev.2 p.2).trans_lt c)]
    · exact one_apply_ne (by rintro rfl; simp at p)
  have := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun a _ => le a).1
    ((Equiv.sum_comp σ fun a => (a : ℕ)).trans (Equiv.sum_comp Fin.revPerm fun a : Fin n => (a : ℕ)).symm)
  exact Equiv.ext fun a => Fin.ext (this a (Finset.mem_univ a))
theorem asc {σ : Equiv.Perm (Fin n)} (h : σ ≠ Fin.revPerm) : ∃ a0 a1 : Fin n, (a1 : ℕ) = a0 + 1 ∧ σ a0 < σ a1 := by
  by_contra! H
  refine h (Equiv.ext fun a => ?_)
  have : StrictAnti σ := by
    cases n with
    | zero => exact fun a => a.elim0
    | succ n =>
      exact Fin.strictAnti_iff_succ_lt.2 fun i => lt_of_le_of_ne (H i.castSucc i.succ (by simp))
        (σ.injective.ne (Fin.castSucc_lt_succ (i := i)).ne')
  simpa using (this.comp Fin.rev_strictAnti).apply_eq (x := a.rev)
def zi (j : Fin n) (M : Mx n) : Mx n := (bl j (rj M))⁻¹
def nu1 (M : Mx n) : Mx n := of fun j a => zi j M j a / zi j M j j
def nu2 (M : Mx n) : Mx n := of fun a b => zi b.rev M a.rev b.rev / zi b.rev M b.rev b.rev
theorem leftUnipotentFactor_eq_inv (h : Uni u) (hs : Mon s Fin.revPerm) (h' : Uni u') :
    nu1 (u * s * u') = u⁻¹ ∧ ∀ j, zi j (u * s * u') j j ≠ 0 := by
  have k : ∀ j a, u⁻¹ j a = s j j.rev * zi j (u * s * u') j a := fun j a => by
    have e : u⁻¹ j ᵥ* bl j (rj (u * s * u')) = s j j.rev • Pi.single j 1 := funext fun b => by
      have : (u⁻¹ * rj (u * s * u')) j b = s j j.rev * u' j.rev b.rev := by
        rw [← rj_mul_left, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ h.det]; exact hs.row _ _ _
      by_cases p : j ≤ b
      · rw [vecMul, dotProduct]
        refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) (this.trans ?_)
        · by_cases q : j ≤ c
          · simp [bl_apply₂, p, q]
          · simp [h.inv.lt (not_le.1 q)]
        · simp [h' _ _ (Fin.rev_le_rev.2 p), one_apply, Pi.single_apply, eq_comm]
      · simp [vecMul, dotProduct, bl_apply₂, p, one_apply, h.inv.lt (not_le.1 p), (not_le.1 p).ne]
    have := congrFun (congrArg (· ᵥ* zi j (u * s * u')) e) a
    simpa [zi, mul_nonsing_inv _ (mul_mem_bigCell h hs h' j), smul_vecMul] using this
  have k1 := fun j => (k j j).symm.trans (h.inv.dg j)
  exact ⟨ext fun j a => by
    rw [k, nu1, of_apply, div_eq_iff (right_ne_zero_of_mul_eq_one (k1 j)), mul_right_comm, k1, one_mul],
    fun j => right_ne_zero_of_mul_eq_one (k1 j)⟩
theorem rightUnipotentFactor_eq_inv (h : Uni u) (hs : Mon s Fin.revPerm) (h' : Uni u') : nu2 (u * s * u') = u'⁻¹ := by
  have k : ∀ j a : Fin n, u'⁻¹ a.rev j.rev = s j j.rev * zi j (u * s * u') a j := fun j a => by
    have e : bl j (rj (u * s * u')) *ᵥ (fun a => u'⁻¹ a.rev j.rev) = s j j.rev • Pi.single j 1 := funext fun b => by
      have : ∑ c, rj (u * s * u') b c * u'⁻¹ c.rev j.rev = u b j * s j j.rev := by
        refine Eq.trans (Equiv.sum_comp Fin.revPerm fun c => (u * s * u') b c * u'⁻¹ c j.rev) ?_
        rw [← mul_apply, mul_nonsing_inv_cancel_right _ _ h'.det]; exact hs.col _ _ _
      by_cases p : j ≤ b
      · rw [mulVec, dotProduct]
        refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) (this.trans ?_)
        · by_cases q : j ≤ c
          · simp [bl_apply₂, p, q]
          · simp [h'.inv.lt (show j.rev < c.rev from Fin.rev_lt_rev.2 (not_le.1 q))]
        · simp [h _ _ p, one_apply, Pi.single_apply]
      · simp [mulVec, dotProduct, bl_apply₂, p, one_apply,
          h'.inv.lt (show j.rev < b.rev from Fin.rev_lt_rev.2 (not_le.1 p)), (not_le.1 p).ne]
    have := congrFun (congrArg (zi j (u * s * u') *ᵥ ·) e) a
    simpa [zi, nonsing_inv_mul _ (mul_mem_bigCell h hs h' j), mulVec_smul] using this
  have k1 := fun j => (k j j).symm.trans (h'.inv.dg j.rev)
  ext a b
  have := k b.rev a.rev
  rw [Fin.rev_rev, Fin.rev_rev] at this
  have k2 := k1 b.rev
  rw [Fin.rev_rev] at k2
  rw [this, nu2, of_apply, div_eq_iff (right_ne_zero_of_mul_eq_one k2), mul_right_comm, k2, one_mul]
end LocalHarmonicAnalysis.RealWhittakerUniqueness
end
end
section
open Set Filter Topology MeasureTheory NormedSpace
open scoped Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalHarmonicAnalysis.RealWhittakerUniqueness
open SymplecticTransfer IntertwinerWhittakerLemmas
open scoped NNReal ENNReal ComplexConjugate
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedRing A] [NormedAlgebra ℝ A]
  [FiniteDimensional ℝ A] (L : LG G A)
def IsFiniteOrderDistribution (T : (G → ℂ) →ₗ[ℂ] ℂ) : Prop := ∃ (I : Type) (_ : Fintype I) (w : I → List (L.g × L.g)), ∀ K, IsCompact K →
  ∃ C : ℝ, ∀ f ∈ SmoothTestFunctions L, (∀ g ∉ K, f g = 0) → ∀ B : ℝ, (∀ i g, ‖dw L (w i) f g‖ ≤ B) → ‖T f‖ ≤ C * B
def dag (a : G → ℂ) (g : G) : ℂ := conj (a g⁻¹)
variable {L} {E : URep G} {P P' : (G → ℂ) →ₗ[ℂ] E.E}
theorem IsContinuousCompactSupport₂.conj {a : G → ℂ} (h : IsContinuousCompactSupport₂ a) : IsContinuousCompactSupport₂ fun g => conj (a g) :=
  ⟨Complex.continuous_conj.comp h.1, h.2.comp_left (g := conj) (map_zero _)⟩
theorem IsContinuousCompactSupport₂.dag {a : G → ℂ} (h : IsContinuousCompactSupport₂ a) : IsContinuousCompactSupport₂ (dag a) :=
  IsContinuousCompactSupport₂.conj (a := fun g => a g⁻¹) ⟨h.1.comp continuous_inv, h.2.comp_homeomorph (Homeomorph.inv G)⟩
theorem ulim {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (U : Ultrafilter ℕ) (z : ℕ → Y) (R : ℝ)
    (h : ∀ n, ‖z n‖ ≤ R) : ∃ l : Y →L[ℂ] ℂ, ∀ x, Tendsto (fun n => ⟪z n, x⟫_ℂ) U (𝓝 (l x)) := by
  have b : ∀ x n, ‖⟪z n, x⟫_ℂ‖ ≤ R * ‖x‖ := fun x n =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h n) (norm_nonneg _))
  have : ∀ x, ∃ c, Tendsto (fun n => ⟪z n, x⟫_ℂ) U (𝓝 c) := fun x =>
    let ⟨c, _, hc⟩ := (isCompact_closedBall (0 : ℂ) (R * ‖x‖)).ultrafilter_le_nhds (U.map fun n => ⟪z n, x⟫_ℂ)
      (le_principal_iff.2 (mem_map.2 (Eventually.of_forall fun n => mem_closedBall_zero_iff.2 (b x n))))
    ⟨c, hc⟩
  choose l hl using this
  exact ⟨LinearMap.mkContinuous
    { toFun := l
      map_add' := fun x y => tendsto_nhds_unique (hl _) (by simpa only [inner_add_right] using (hl x).add (hl y))
      map_smul' := fun c x => tendsto_nhds_unique (hl _) (by simpa [inner_smul_right] using (hl x).const_mul c) }
    R fun x => le_of_tendsto' (hl x).norm (b x), hl⟩
variable (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
structure IsIntertwinerDistribution (L : LG G A) (P P' : (G → ℂ) →ₗ[ℂ] E.E) (T : (G → ℂ) →ₗ[ℂ] ℂ) : Prop where
  fo : IsFiniteOrderDistribution L T
  ic : IC L T
  eig : ∀ f ∈ SmoothTestFunctions L, ∀ f' ∈ SmoothTestFunctions L, ∀ c : ℂ, P f' = c • P f → T f' = c * T f
  t2 : ∀ a ∈ SmoothTestFunctions L, ∀ b, IsContinuousCompactSupport₂ b → ∫ h, conj (b h) * T (fun g => a (g * h)) ∂μ = ⟪P' b, P a⟫_ℂ
  t3 : ∀ a ∈ SmoothTestFunctions L, ∀ c, IsContinuousCompactSupport₂ c → ∫ k, c k * T (fun g => a (k⁻¹ * g)) ∂μ = ⟪P' (dag a), P c⟫_ℂ
theorem exT (hG : Graph L) (hP : IsBoundedIntertwiner P) (hP' : IsBoundedIntertwiner P') : ∃ T, IsIntertwinerDistribution μ L P P' T := by
  obtain ⟨d, X, ε, c, e0, c0, hs⟩ := exists_lintegral_cube_le_mul_lintegral hG μ
  obtain ⟨I, _, w, K, c', c0', h1, h2⟩ := par e0 hP hP' X
  obtain ⟨b, K0, k0, b1, b2, b3, b4⟩ := approx μ
  obtain ⟨K1, k1, h1⟩ := h1 K0 k0
  obtain ⟨C, hC⟩ := hP'.bd K1 k1
  let U := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  choose l hl using fun i => ulim U (fun n => P' (K i fun g => b n g)) (C * (c' * c).toReal) fun n =>
    hC _ _ ((h2 _ (b1 n)).1 i).1.1 (h1 _ (fun g hg => by simp [b2 n g hg]) i) fun g => by
      rw [← toReal_enorm]
      refine ENNReal.toReal_mono (ENNReal.mul_lt_top c0' c0).ne ((((h2 _ (b1 n)).1 i).2 g).trans (mul_le_mul_right ?_ _))
      simpa only [b3, mul_one] using hs (fun g => ‖(b n g : ℂ)‖ₑ) (b1 n).1.enorm.measurable g
  let T0 : SmoothTestFunctions L →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∑ i, l i (P (dw L (w i) f))
      map_add' := fun f g => by simp [dw_add_of_mem_Tst _ f.2 g.2, Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [dw_const_smul, Finset.mul_sum] }
  obtain ⟨T, hT⟩ := T0.exists_extend
  have eT : ∀ f ∈ SmoothTestFunctions L, T f = ∑ i, l i (P (dw L (w i) f)) := fun f hf => DFunLike.congr_fun hT ⟨f, hf⟩
  have lim : ∀ f ∈ SmoothTestFunctions L, Tendsto (fun n => ⟪P' fun g => b n g, P f⟫_ℂ) U (𝓝 (T f)) := fun f hf => by
    simp only [(h2 _ (b1 _)).2 f hf, eT f hf]; exact tendsto_finsetSum _ fun i _ => hl i _
  have ti : ∀ (M : Type) [TopologicalSpace M] [LocallyCompactSpace M] [MeasurableSpace M]
      [BorelSpace M] [SecondCountableTopology M] (f : M → G → ℂ), Fam L f → (Continuous fun m => T (f m)) ∧
      ∀ (ν : Measure M) (c : M → ℂ) (C : Set M), Integrable c ν → IsCompact C → (∀ m ∉ C, c m = 0) →
        Tendsto (fun n => ⟪P' fun g => b n g, ∫ m, c m • P (f m) ∂ν⟫_ℂ) U (𝓝 (∫ m, c m • T (f m) ∂ν)) :=
      fun M _ _ _ _ _ f hf => by
    have ct := fun i => hP.bd.cont (hf.2 (w i))
    simp only [eT _ (hf.1 _)]
    refine ⟨continuous_finsetSum _ fun i _ => (l i).continuous.comp (ct i), fun ν c C a e z => ?_⟩
    have k : ∀ l : I → E.E →L[ℂ] ℂ, ∫ m, c m • ∑ i, l i (P (dw L (w i) (f m))) ∂ν =
        ∑ i, l i (∫ m, c m • P (dw L (w i) (f m)) ∂ν) := fun l => by
      simp only [Finset.smul_sum, ← ContinuousLinearMap.map_smul]
      rw [integral_finsetSum _ fun i _ => (l i).integrable_comp (int_w a e z (ct i))]
      exact Finset.sum_congr rfl fun i _ => (l i).integral_comp_comm (int_w a e z (ct i))
    rw [k]
    refine (tendsto_finsetSum _ fun i _ => hl i _).congr fun n => ?_
    rw [← integral_inner (int_w (φ := fun m => P (f m)) a e z (hP.bd.cont (hf.2 [])))]
    refine (k fun i => innerSL ℂ (P' (K i fun g => b n g))).symm.trans (integral_congr_ae (.of_forall fun m => ?_))
    simp only [inner_smul_right, dw, (h2 _ (b1 _)).2 _ (hf.1 m)]; rfl
  have ap : ∀ a, IsContinuousCompactSupport₂ a → ∀ y, Tendsto (fun n => ⟪∫ h, a h • E.ρ h⁻¹ (P' fun g => b n g) ∂μ, y⟫_ℂ) U (𝓝 ⟪P' a, y⟫_ℂ) :=
    fun a ha y => by
    simp only [hP'.cv μ ha (b1 _)]
    simpa using ((b4 _ _ (hP'.bd.cont (ha.cfL.comp continuous_inv))).mono_left hU).inner (tendsto_const_nhds (x := y))
  refine ⟨T, ⟨I, inferInstance, w, fun K hK => ?_⟩, fun M _ _ _ _ _ f hf => ⟨(ti M f hf).1, fun ν c C a e z t => ?_⟩,
    fun f hf f' hf' c e => tendsto_nhds_unique (lim _ hf') (by simpa only [e, inner_smul_right] using (lim _ hf).const_mul c),
    fun a ha b hb => ?_, fun a ha c hc => ?_⟩
  · obtain ⟨C, hC⟩ := hP.bd K hK
    refine ⟨∑ i, ‖l i‖ * C, fun f hf z B hB => ?_⟩
    rw [eT f hf, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => ((l i).le_opNorm _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC _ _ (dw_mem_Tst _ hf).1.cont (dw_eq_zero_of_notMem_closed hK.isClosed _ z) (hB i)) (norm_nonneg _)
  · refine tendsto_nhds_unique (lim _ t) ?_
    rw [(hP.bd.int (f := f) (hf.2 []) a e z).2]; exact (ti M f hf).2 ν c C a e z
  · refine tendsto_nhds_unique ((ti G _ (smoothTest_family_right_translate ha)).2 μ _ _ (hb.conj.int μ) hb.conj.2 hb.conj.off) ((ap b hb _).congr fun n => ?_)
    simp only [hP.rt _ (isContinuousCompactSupport_of_smoothTest ha)]
    rw [adj (hb.conj.int μ) hb.conj.2 hb.conj.off continuous_id']
    simp
  · refine tendsto_nhds_unique ((ti G _ ((smoothTest_family_left_translate ha).comp continuous_inv)).2 μ _ _ (hc.int μ) hc.2 hc.off)
      ((ap _ (isContinuousCompactSupport_of_smoothTest ha).dag _).congr fun n => ?_)
    have := haar_inv_of_right μ
    rw [← hP.cv μ (isContinuousCompactSupport_of_smoothTest ha) hc, adj ((isContinuousCompactSupport_of_smoothTest ha).int μ) ha.2 (isContinuousCompactSupport_of_smoothTest ha).off continuous_inv, ← integral_inv_eq_self]
    simp [dag]
variable {μ} {T : (G → ℂ) →ₗ[ℂ] ℂ}
theorem IsIntertwinerDistribution.rt (D : IsIntertwinerDistribution μ L P P' T) {u : G} {c : ℂ} (h : ∀ b, IsContinuousCompactSupport₂ b → P' (fun g => b (u * g)) = c • P' b)
    (c1 : conj c * c = 1) {a} (ha : a ∈ SmoothTestFunctions L) : T (fun g => a (g * u)) = c * T a := by
  obtain ⟨b, -, -, b1, -, -, b4⟩ := approx μ
  have ct := (D.ic G _ (smoothTest_family_right_translate ha)).1
  have h1 := b4 _ _ ct
  have h2 := (b4 _ _ (ct.comp (continuous_const_mul u))).const_mul (conj c)
  simp only [mul_one, Function.comp] at h1 h2
  have := tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  · rw [this, ← mul_assoc, mul_comm c, c1, one_mul]
  have e1 := D.t2 a ha _ (b1 n)
  have e2 := D.t2 a ha _ ((b1 n).cfL.cc u⁻¹)
  have e3 := h _ ((b1 n).cfL.cc u⁻¹)
  simp only [inv_mul_cancel_left] at e3
  rw [← integral_mul_left_eq_self _ u] at e2
  rw [e3, inner_smul_left, ← e2] at e1
  simpa using e1.symm
end LocalHarmonicAnalysis.RealWhittakerUniqueness
end
end
section
open Set Filter Topology MeasureTheory NormedSpace
open scoped Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalHarmonicAnalysis.RealWhittakerUniqueness
open SymplecticTransfer IntertwinerWhittakerLemmas
open scoped NNReal ENNReal ComplexConjugate ContDiff
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedRing A] [NormedAlgebra ℝ A]
  [FiniteDimensional ℝ A] (L : LG G A)
def Good (S : (G → ℂ) →ₗ[ℂ] ℂ) (O : Set G) : Prop := ∀ f ∈ SmoothTestFunctions L, tsupport f ⊆ O → S f = 0
variable {L} {S : (G → ℂ) →ₗ[ℂ] ℂ} {f h x : G → ℂ} {U : Set G}
theorem glue (hf : f ∈ SmoothTestFunctions L) (H : ∀ g ∈ tsupport f, ∃ O ∈ 𝓝 g, Good L S O) : S f = 0 := by
  have : ∀ g : tsupport f, ∃ β : A → ℝ, ContDiff ℝ ∞ β ∧ (∀ a, 0 ≤ β a) ∧ β (L.r g) = 1 ∧
      Good L S (L.r ⁻¹' tsupport β) := fun g => by
    obtain ⟨O, o1, o2⟩ := H g g.2
    rw [L.emb.nhds_eq_comap] at o1
    obtain ⟨s, s1, s2⟩ := o1
    obtain ⟨β, b1, -, b2, b3, b4⟩ := exists_contDiff_tsupport_subset (n := ⊤) s1
    exact ⟨β, b2, fun a => (b3 ⟨a, rfl⟩).1, b4, fun f hf e => o2 f hf (e.trans ((preimage_mono b1).trans s2))⟩
  choose β b1 b2 b3 b4 using this
  obtain ⟨t, ht⟩ := hf.2.isCompact.elim_finite_subcover (fun g => {y | 0 < β g (L.r y)})
    (fun g => isOpen_lt continuous_const ((b1 g).continuous.comp L.emb.continuous))
    fun g hg => mem_iUnion.2 ⟨⟨g, hg⟩, by simp [b3 ⟨g, hg⟩]⟩
  have p : ∀ y ∈ tsupport f, ∑ g ∈ t, β g (L.r y) ≠ 0 := fun y hy => by
    obtain ⟨g, h1, h2⟩ := mem_iUnion₂.1 (ht hy)
    exact (Finset.sum_pos' (fun g _ => b2 g _) ⟨g, h1, h2⟩).ne'
  have e : f = ∑ g ∈ t, fun y => ((β g (L.r y) / ∑ g ∈ t, β g (L.r y) : ℝ) : ℂ) * f y := funext fun y => by
    rw [Finset.sum_apply, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_div]
    by_cases o : y ∈ tsupport f
    · simp [div_self (p y o)]
    · simp [image_eq_zero_of_notMem_tsupport o]
  rw [e, map_sum]
  refine Finset.sum_eq_zero fun g _ => b4 g _ (mul_mem_smoothTestFunctions hf fun y hy => smAt_of_contDiffAt
    (F := fun a => ((β g a / ∑ g ∈ t, β g a : ℝ) : ℂ)) (Complex.ofRealCLM.contDiff.contDiffAt.comp _
      ((b1 g).contDiffAt.div (ContDiff.sum fun g _ => b1 g).contDiffAt (p y hy)))) ?_
  exact closure_minimal (fun y (hy : _ ≠ _) => subset_tsupport _ fun o => hy (by simp [show β g (L.r y) = 0 from o]))
    ((isClosed_tsupport _).preimage L.emb.continuous)
theorem flowDeriv_comp_mul {g} (hx : IsSmoothViaAt L.r x g) {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) (s : ℝ) (X Y) :
    dd L X Y (fun y => φ (s * x y)) g = s * (fderiv ℝ φ (s * x g) 1 * (dd L X Y x g).re) +
      s * (fderiv ℝ φ (s * x g) Complex.I * (dd L X Y x g).im) := by
  have := ((hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 ((hx.hd X Y).const_mul (s : ℂ))).deriv
  rw [twoSidedFlow_zero] at this
  refine this.trans ?_
  rw [show (s : ℂ) * dd L X Y x g = (s * (dd L X Y x g).re) • (1 : ℂ) + (s * (dd L X Y x g).im) • Complex.I by
    simp [Complex.ext_iff], map_add, map_smul, map_smul]
  simp; ring
theorem isSmoothViaAt_comp_mul {g} (hx : IsSmoothViaAt L.r x g) {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) (s : ℝ) : IsSmoothViaAt L.r (fun y => φ (s * x y)) g :=
  ((smAt_const_fun _).mul hx).comp hφ.contDiffAt
theorem scale_bd (hx : ∀ g ∈ U, IsSmoothViaAt L.r x g) (w) : ∀ {φ : ℂ → ℂ} {h}, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    h ∈ SmoothTestFunctions L → tsupport h ⊆ U → ∃ C : ℝ, ∀ s : ℝ, 1 ≤ s → ∀ g,
      ‖dw L w (fun y => φ (s * x y) * h y) g‖ ≤ C * s ^ w.length := by
  induction w with
  | nil =>
    intro φ h a b c _
    obtain ⟨B, hB⟩ := a.continuous.bounded_above_of_compact_support b
    obtain ⟨B', hB'⟩ := c.1.cont.bounded_above_of_compact_support c.2
    exact ⟨B * B', fun s _ g => by
      simpa [dw] using mul_le_mul (hB _) (hB' g) (norm_nonneg _) ((norm_nonneg _).trans (hB 0))⟩
  | cons p w ih =>
    intro φ h a b c e
    have k : ∀ v : ℂ, ContDiff ℝ ∞ (fun z => fderiv ℝ φ z v) ∧ HasCompactSupport fun z => fderiv ℝ φ z v := fun v =>
      ⟨(a.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const, b.fderiv_apply ℝ v⟩
    have t1 := mul_mem_smoothTestFunctions (u := fun y => ((dd L p.1 p.2 x y).re : ℂ)) c fun z hz => ((hx z (e hz)).dd _ _).comp
      (u := fun z : ℂ => (z.re : ℂ)) (Complex.ofRealCLM.comp Complex.reCLM).contDiff.contDiffAt
    have t2 := mul_mem_smoothTestFunctions (u := fun y => ((dd L p.1 p.2 x y).im : ℂ)) c fun z hz => ((hx z (e hz)).dd _ _).comp
      (u := fun z : ℂ => (z.im : ℂ)) (Complex.ofRealCLM.comp Complex.imCLM).contDiff.contDiffAt
    have e1 := (tsupport_mul_subset_right (f := fun y => ((dd L p.1 p.2 x y).re : ℂ)) (g := h)).trans e
    have e2 := (tsupport_mul_subset_right (f := fun y => ((dd L p.1 p.2 x y).im : ℂ)) (g := h)).trans e
    have e3 := (tsupport_dd_subset (L := L) (f := h) p.1 p.2).trans e
    obtain ⟨C1, h1⟩ := ih (k 1).1 (k 1).2 t1 e1
    obtain ⟨C2, h2⟩ := ih (k Complex.I).1 (k _).2 t2 e2
    obtain ⟨C3, h3⟩ := ih a b (dd_mem_Tst c p.1 p.2) e3
    refine ⟨C1 + C2 + C3, fun s hs g => ?_⟩
    have q : dd L p.1 p.2 (fun y => φ (s * x y) * h y) =
        (s : ℂ) • (fun y => fderiv ℝ φ (s * x y) 1 * (((dd L p.1 p.2 x y).re : ℂ) * h y)) +
        (s : ℂ) • (fun y => fderiv ℝ φ (s * x y) Complex.I * (((dd L p.1 p.2 x y).im : ℂ) * h y)) +
        fun y => φ (s * x y) * dd L p.1 p.2 h y := by
      rw [dd_mul_of_tsupport c.1 fun z hz => isSmoothViaAt_comp_mul (hx z (e hz)) a s]
      funext y
      by_cases o : y ∈ tsupport h
      · simp only [flowDeriv_comp_mul (hx y (e o)) a, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      · simp [image_eq_zero_of_notMem_tsupport o]
    have m1 := mul_mem_smoothTestFunctions t1 fun z hz => isSmoothViaAt_comp_mul (hx z (e1 hz)) (k 1).1 s
    have m2 := mul_mem_smoothTestFunctions t2 fun z hz => isSmoothViaAt_comp_mul (hx z (e2 hz)) (k Complex.I).1 s
    have m3 := mul_mem_smoothTestFunctions (dd_mem_Tst c p.1 p.2) fun z hz => isSmoothViaAt_comp_mul (hx z (e3 hz)) a s
    rw [dw, q, dw_add_of_mem_Tst _ (add_mem (Submodule.smul_mem _ _ m1) (Submodule.smul_mem _ _ m2)) m3,
      dw_add_of_mem_Tst _ (Submodule.smul_mem _ _ m1) (Submodule.smul_mem _ _ m2), dw_const_smul, dw_const_smul]
    refine norm_add₃_le.trans ?_
    simp only [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hs), List.length_cons,
      pow_succ]
    have := mul_le_mul_of_nonneg_left (h1 s hs g) (zero_le_one.trans hs)
    have := mul_le_mul_of_nonneg_left (h2 s hs g) (zero_le_one.trans hs)
    have := (h3 s hs g).trans (le_mul_of_one_le_right ((norm_nonneg _).trans (h3 s hs g)) hs)
    linarith
theorem pow_kill (fo : IsFiniteOrderDistribution L S) (hx : ∀ g ∈ U, IsSmoothViaAt L.r x g) (H : ∀ g ∈ U, x g ≠ 0 → ∃ O ∈ 𝓝 g, Good L S O) :
    ∃ k : ℕ, ∀ h ∈ SmoothTestFunctions L, tsupport h ⊆ U → S (fun y => x y ^ k * h y) = 0 := by
  obtain ⟨I, _, w, hw⟩ := fo
  set k := Finset.univ.sup fun i => (w i).length
  refine ⟨k + 1, fun h c e => ?_⟩
  obtain ⟨C, hC⟩ := hw _ c.2
  let η : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ : ℂ → ℂ := fun z => η z * z ^ (k + 1)
  have a : ContDiff ℝ ∞ φ := (Complex.ofRealCLM.contDiff.comp η.contDiff).mul (contDiff_id.pow _)
  have b : HasCompactSupport φ := (η.hasCompactSupport.comp_left (g := Complex.ofReal) rfl).mul_right
  choose B hB using fun i => scale_bd hx (w i) a b c e
  have t0 := mul_mem_smoothTestFunctions (u := fun y => x y ^ (k + 1)) c fun z hz => (hx z (e hz)).comp (u := (· ^ (k + 1))) (by fun_prop)
  have key : ∀ s : ℝ, 1 ≤ s → ‖S (fun y => x y ^ (k + 1) * h y)‖ * s ≤ C * ∑ i, |B i| := fun s hs => by
    have s0 : 0 < s := one_pos.trans_le hs
    have m := mul_mem_smoothTestFunctions c fun z hz => isSmoothViaAt_comp_mul (hx z (e hz)) a s
    have z : S ((s : ℂ) ^ (k + 1) • (fun y => x y ^ (k + 1) * h y) - fun y => φ (s * x y) * h y) = 0 := by
      refine glue (sub_mem (Submodule.smul_mem _ _ t0) m) fun g hg => ?_
      have gh : g ∈ tsupport h := closure_mono (fun y (hy : _ ≠ _) (o : h y = 0) => hy (by simp [o])) hg
      refine H g (e gh) fun o => ?_
      refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hg
      have : ContinuousAt (fun y => (s : ℂ) * x y) g := continuousAt_const.mul ((hx g (e gh)).cont L.emb.continuous)
      filter_upwards [this (show Metric.closedBall 0 1 ∈ 𝓝 _ by simpa [o] using Metric.closedBall_mem_nhds _ one_pos)]
        with y hy
      simp [φ, η.one_of_mem_closedBall hy, mul_pow, mul_assoc]
    rw [map_sub, sub_eq_zero, map_smul] at z
    have := hC _ m (fun g hg => by simp [image_eq_zero_of_notMem_tsupport hg]) ((∑ i, |B i|) * s ^ k) fun i g =>
      (hB i s hs g).trans (mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |B i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i))) (pow_le_pow_right₀ hs (Finset.le_sup (f := fun i => (w i).length)
          (Finset.mem_univ i))) (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    rw [← z, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg s0.le] at this
    exact le_of_mul_le_mul_right (by rw [pow_succ] at this; linarith) (pow_pos s0 k)
  by_contra n0
  have p := norm_pos_iff.2 n0
  obtain ⟨s, s1, s2⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((tendsto_id.const_mul_atTop p).eventually_gt_atTop
    (C * ∑ i, |B i|))).exists
  exact (key s s1).not_gt s2
theorem hyper (fo : IsFiniteOrderDistribution L S) (hx : ∀ g ∈ U, IsSmoothViaAt L.r x g) (H : ∀ g ∈ U, x g ≠ 0 → ∃ O ∈ 𝓝 g, Good L S O) {Y : L.g}
    (hY : ∀ g ∈ U, dd L Y 0 x g ≠ 0) {D : (G → ℂ) → G → ℂ} (eq : ∀ f ∈ SmoothTestFunctions L, S (dd L Y 0 f) = S (D f))
    (hD : ∀ h ∈ SmoothTestFunctions L, tsupport h ⊆ U → D h ∈ SmoothTestFunctions L ∧ tsupport (D h) ⊆ U ∧
      ∀ k : ℕ, D (fun y => x y ^ k * h y) = fun y => x y ^ k * D h y) : Good L S U := by
  obtain ⟨k, hk⟩ := pow_kill fo hx H
  induction k with
  | zero => exact fun h c e => by simpa using hk h c e
  | succ k ih =>
    refine ih fun h c e => ?_
    have sp : ∀ j : ℕ, ∀ z ∈ U, IsSmoothViaAt L.r (fun y => x y ^ j) z := fun j z hz => (hx z hz).comp (u := (· ^ j)) (by fun_prop)
    have c' := mul_mem_smoothTestFunctions (u := fun y => (dd L Y 0 x y)⁻¹) c fun z hz => ((hx z (e hz)).dd _ _).comp
      (contDiffAt_inv ℝ (hY z (e hz)))
    have e' := (tsupport_mul_subset_right (f := fun y => (dd L Y 0 x y)⁻¹) (g := h)).trans e
    obtain ⟨d1, d2, d3⟩ := hD _ c' e'
    have := eq _ (mul_mem_smoothTestFunctions c' fun z hz => sp (k + 1) z (e' hz))
    rw [d3, hk _ d1 d2, dd_mul_of_tsupport c'.1 fun z hz => sp (k + 1) z (e' hz),
      show (fun g => _ + _) = ((k + 1 : ℕ) : ℂ) • (fun y => x y ^ k * h y) + fun y => x y ^ (k + 1) *
        dd L Y 0 (fun y => (dd L Y 0 x y)⁻¹ * h y) y from funext fun g => ?_, map_add,
      hk _ (dd_mem_Tst c' _ _) ((tsupport_dd_subset _ _).trans e'), add_zero, map_smul] at this
    · exact (smul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 k.succ_ne_zero)
    · congr 1
      by_cases o : g ∈ tsupport h
      · have := (((hx g (e o)).hd Y 0).pow (k + 1)).deriv
        rw [twoSidedFlow_zero] at this
        rw [show dd L Y 0 (fun y => x y ^ (k + 1)) g = _ from this]
        have := hY g (e o)
        simp; field_simp
      · simp [image_eq_zero_of_notMem_tsupport o]
end LocalHarmonicAnalysis.RealWhittakerUniqueness
end
end
section
open Set Filter Topology MeasureTheory NormedSpace
open scoped Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalHarmonicAnalysis.RealWhittakerUniqueness
open SymplecticTransfer IntertwinerWhittakerLemmas
open scoped NNReal ENNReal ComplexConjugate ContDiff
theorem inv_haar {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure] {σ : H → H}
    (c : Continuous σ) (m : ∀ a b, σ (a * b) = σ a * σ b) (i : ∀ a, σ (σ a) = a) (f : H → ℂ) :
    ∫ x, f (σ x) ∂ν = ∫ x, f x ∂ν := by
  let e : H ≃ₜ* H := ⟨⟨⟨σ, σ, i, i⟩, m⟩, c, c⟩
  have := e.isHaarMeasure_map ν
  have h := Measure.isMulLeftInvariant_eq_smul (ν.map e) ν
  set k := (ν.map e).haarScalarFactor ν
  have h2 : ν = k • k • ν := by
    have := congrArg (Measure.map e) h
    rwa [Measure.map_map (f := e) (g := e) c.measurable c.measurable, show (e : H → H) ∘ e = id from funext i,
      Measure.map_id, Measure.map_smul (f := e) (hf := c.measurable.aemeasurable), h] at this
  obtain ⟨K, k1, k2⟩ := exists_compact_mem_nhds (1 : H)
  have k3 : k * k = 1 := by
    have := congrArg (· K) h2
    simp only [Measure.smul_apply, smul_smul, ENNReal.smul_def, smul_eq_mul] at this
    exact_mod_cast (ENNReal.mul_eq_right (Measure.measure_pos_of_mem_nhds ν k2).ne' k1.measure_lt_top.ne).1 this.symm
  have k4 : k = 1 := NNReal.eq (by
    have : (k : ℝ) * k = 1 := by exact_mod_cast k3
    exact (mul_self_eq_one_iff.1 this).resolve_right (by linarith [k.2, show (k : ℝ) = k.1 from rfl]))
  rw [k4, one_smul] at h
  exact (e.toHomeomorph.measurableEmbedding.integral_map f).symm.trans (congrArg (integral · f) h)
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedRing A] [NormedAlgebra ℝ A]
  [FiniteDimensional ℝ A] {L : LG G A} {T : (G → ℂ) →ₗ[ℂ] ℂ}
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
theorem cell (ic : IC L T) (i1 i2 : H →* G) (c1 : Continuous i1) (c2 : Continuous i2) {κ : H → ℂ} (cκ : Continuous κ)
    (hT : ∀ f ∈ SmoothTestFunctions L, ∀ m, T (fun g => f (i1 m * g * (i2 m)⁻¹)) = κ m * T f) {O : Set G}
    (hO : ∀ m g, i1 m * g * (i2 m)⁻¹ ∈ O ↔ g ∈ O) {p : G → H} (cp : ContinuousOn p O)
    (hp : ∀ m, ∀ g ∈ O, p (i1 m * g * (i2 m)⁻¹) = m * p g) {φ : H → ℂ} (φs : HasCompactSupport φ) (φ0 : ∫ m, φ m ∂ν ≠ 0)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ρ : H → V} (cρ : Continuous ρ)
    (sφ : ∀ m, ∀ g ∈ O, IsSmoothViaAt (fun q : H × G => (ρ q.1, L.r q.2)) (fun q => φ (q.1 * p q.2)) (m, g))
    {h : G → ℂ} (hh : h ∈ SmoothTestFunctions L) (hs : tsupport h ⊆ O)
    (h0 : ∀ g ∈ O, ∫ m, κ m * h ((i1 m)⁻¹ * g * i2 m) ∂ν = 0) : T h = 0 := by
  have k0 := φs.isCompact.mul (hh.2.isCompact.image_of_continuousOn (cp.mono hs)).inv
  set C := tsupport φ * (p '' tsupport h)⁻¹
  have z : ∀ m ∉ C, ∀ g, φ (m * p g) * h g = 0 := fun m hm g => by
    by_contra o
    exact hm ⟨_, subset_tsupport _ (left_ne_zero_of_mul o), (p g)⁻¹,
      inv_mem_inv.2 ⟨g, subset_tsupport _ (right_ne_zero_of_mul o), rfl⟩, by simp⟩
  have e : ∀ m g, φ (m * p ((i1 m)⁻¹ * g * i2 m)) * h ((i1 m)⁻¹ * g * i2 m) = φ (p g) * h ((i1 m)⁻¹ * g * i2 m) :=
    fun m g => by
    by_cases o : h ((i1 m)⁻¹ * g * i2 m) = 0
    · simp [o]
    · rw [← hp m _ (hs (subset_tsupport _ o))]; simp [mul_assoc]
  have F1 : Fam L fun m g => φ (m * p g) * h g := fam_of cρ (smAt_mul_of_tsupport (fun q => (hh.1 _).pull continuous_snd.continuousAt
      (smAt_of_contDiffAt (F := Prod.snd) contDiffAt_snd)) fun q hq => sφ q.1 q.2 (hs (closure_minimal
        (t := Prod.snd ⁻¹' tsupport h) (fun y hy => subset_tsupport h hy) ((isClosed_tsupport _).preimage continuous_snd) hq)))
    fun _ _ => ⟨_, hh.2, fun m _ g hg => by simp [image_eq_zero_of_notMem_tsupport hg]⟩
  have ca : Continuous fun q : H × G => (i1 q.1)⁻¹ * q.2 * i2 q.1 := by fun_prop
  have F2 : Fam L fun m g => φ (p g) * h ((i1 m)⁻¹ * g * i2 m) :=
    fam_of (ρ := fun m => (L.r (i1 m)⁻¹, L.r (i2 m))) ((L.emb.continuous.comp c1.inv).prodMk (L.emb.continuous.comp c2))
      (smAt_mul_of_tsupport (fun q => (hh.1 _).pull ca.continuousAt (by
        simp only [map_mul]; exact smAt_of_contDiffAt (F := fun v : (A × A) × A => v.1.1 * v.2 * v.1.2) (by fun_prop))) fun q hq => by
        have : q.2 ∈ O := (hO q.1⁻¹ _).1 (by
          simpa using hs (closure_minimal (t := (fun q : H × G => (i1 q.1)⁻¹ * q.2 * i2 q.1) ⁻¹' tsupport h)
            (fun y hy => subset_tsupport h hy) ((isClosed_tsupport _).preimage ca) hq))
        simpa using (sφ 1 _ this).pull (φ := fun q : H × G => (1, q.2)) (by fun_prop)
          (smAt_of_contDiffAt (F := fun v : (A × A) × A => (ρ 1, v.2)) (by fun_prop)))
      fun C hC => let ⟨K, a, b⟩ := ((isContinuousCompactSupport_of_smoothTest hh).cf.comp (φ := fun m => ((i1 m)⁻¹, i2 m)) (by fun_prop)).2 C hC
        ⟨K, a, fun m hm g hg => mul_eq_zero_of_right _ (b m hm g hg)⟩
  have i : ∀ {c : H → ℂ}, Continuous c → Integrable (C.indicator c) ν := fun hc =>
    (integrable_indicator_iff k0.measurableSet).2 (hc.continuousOn.integrableOn_compact k0)
  have a1 : (fun g => ∫ m, C.indicator (fun _ => 1) m * (φ (m * p g) * h g) ∂ν) = (∫ m, φ m ∂ν) • h := funext fun g => by
    rw [Pi.smul_apply, smul_eq_mul, ← integral_mul_right_eq_self φ (p g), ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun m => ?_)
    by_cases o : m ∈ C
    · simp [o]
    · simp only [z m o g, mul_zero]
  have a2 : (fun g => ∫ m, C.indicator κ m * (φ (p g) * h ((i1 m)⁻¹ * g * i2 m)) ∂ν) = 0 := funext fun g => by
    by_cases o : g ∈ O
    · rw [Pi.zero_apply, ← mul_zero (φ (p g)), ← h0 g o, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun m => ?_)
      by_cases o : m ∈ C
      · simp [o, mul_left_comm]
      · simp only [mul_left_comm (φ (p g)), ← e, z m o, mul_zero]
    · refine integral_eq_zero_of_ae (.of_forall fun m => ?_)
      simp [show h ((i1 m)⁻¹ * g * i2 m) = 0 from image_eq_zero_of_notMem_tsupport fun x =>
        o ((hO m⁻¹ g).1 (by simpa using hs x))]
  have b1 := (ic H _ F1).2 ν _ C (i continuous_const) k0 (fun m hm => indicator_of_notMem hm _)
    (a1 ▸ Submodule.smul_mem _ _ hh)
  have b2 := (ic H _ F2).2 ν _ C (i cκ) k0 (fun m hm => indicator_of_notMem hm _) (a2 ▸ zero_mem _)
  rw [a1, map_smul] at b1
  rw [a2, map_zero] at b2
  refine (smul_eq_zero.1 (b1.trans (Eq.trans (integral_congr_ae (.of_forall fun m => ?_)) b2.symm))).resolve_left φ0
  by_cases o : m ∈ C
  · simp only [indicator_of_mem o, one_smul, smul_eq_mul]
    rw [← hT _ (F2.1 m)]
    simp only [← e]
    simp [mul_assoc]
  · simp [o]
end LocalHarmonicAnalysis.RealWhittakerUniqueness
end
end
section
open Set Filter Topology MeasureTheory NormedSpace
open scoped Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalHarmonicAnalysis.RealWhittakerUniqueness
open SymplecticTransfer IntertwinerWhittakerLemmas
structure CasimirDualBases {V : Type} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) where
  d : ℕ
  X : Fin d → V
  X' : Fin d → V
  sym : ∀ x y, B x y = B y x
  e1 : ∀ x, ∑ j, B x (X' j) • X j = x
  e2 : ∀ x, ∑ i, B (X i) x • X' i = x
section cas
variable {V Z : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup Z] [Module ℝ Z] {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
theorem nonempty_casimir_of_nondegenerate [FiniteDimensional ℝ V] (s : ∀ x y, B x y = B y x) (h : ∀ x, (∀ y, B x y = 0) → x = 0) : Nonempty (CasimirDualBases B) := by
  have nd : LinearMap.BilinForm.Nondegenerate B := ⟨h, fun x e => h x fun y => s _ _ ▸ e y⟩
  let b := Module.finBasis ℝ V
  refine ⟨⟨_, b, LinearMap.BilinForm.dualBasis B nd b, s, fun x => ?_, fun x => ?_⟩⟩
  · conv_rhs => rw [← b.sum_repr x]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← b.sum_repr x, s]
    simp only [map_sum, map_smul, LinearMap.BilinForm.apply_dualBasis_left]
    simp
  · conv_rhs => rw [← (LinearMap.BilinForm.dualBasis B nd b).sum_repr x]
    simp [s]
variable (C : CasimirDualBases B) (β : V →ₗ[ℝ] V →ₗ[ℝ] Z)
theorem CasimirDualBases.adj {φ ψ : V → V} (h : ∀ x y, B (φ x) y = B x (ψ y)) :
    ∑ i, β (φ (C.X i)) (C.X' i) = ∑ i, β (C.X i) (ψ (C.X' i)) := by
  conv_lhs => enter [2, i]; rw [← C.e1 (φ (C.X i))]
  conv_rhs => enter [2, i]; rw [← C.e2 (ψ (C.X' i))]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h]
  exact Finset.sum_comm
theorem CasimirDualBases.symm : ∑ i, β (C.X i) (C.X' i) = ∑ i, β (C.X' i) (C.X i) := by
  conv_lhs => enter [2, i]; rw [← C.e2 (C.X i)]
  conv_rhs => enter [2, i, 2]; rw [← C.e2 (C.X i)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [C.sym]
theorem CasimirDualBases.inv (φ : V →ₗ[ℝ] V) {ψ : V → V} (h : ∀ x y, B (φ x) y = B x (ψ y)) (e : ∀ x, φ (ψ x) = x) :
    ∑ i, β (φ (C.X i)) (φ (C.X' i)) = ∑ i, β (C.X i) (C.X' i) := by
  simpa [e] using C.adj (β.compl₂ φ) h
theorem CasimirDualBases.dec (p m z : V →ₗ[ℝ] V) (s : ∀ x, p x + m x + z x = x) (h : ∀ x y, B (p x) y = B x (m y))
    (pp : ∀ x, p (p x) = p x) (mm : ∀ x, m (m x) = m x) (zz : ∀ x, z (z x) = z x) :
    ∑ i, β (C.X i) (C.X' i) = ∑ i, β (p (C.X i)) (m (C.X' i)) + ∑ i, β (m (C.X' i)) (p (C.X i)) +
      ∑ i, β (z (C.X i)) (z (C.X' i)) := by
  have h' : ∀ x y, B (m x) y = B x (p y) := fun x y => by rw [C.sym, ← h, C.sym]
  have hz : ∀ x y, B (z x) y = B x (z y) := fun x y => by
    have a := congrArg (B · y) (s x)
    have b := congrArg (B x ·) (s y)
    simp only [map_add, LinearMap.add_apply, h, h'] at a b
    linarith
  have a := C.adj (β ∘ₗ p) h
  have b := C.adj (β ∘ₗ m) h'
  have c := C.adj (β ∘ₗ z) hz
  have e := C.symm ((β ∘ₗ m).compl₂ p)
  simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, pp, mm, zz] at a b c e
  rw [← a, ← e, ← b, ← c, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [← LinearMap.add_apply, ← LinearMap.add_apply, ← map_add, ← map_add, s]
end cas
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedRing A] [NormedAlgebra ℝ A]
  [FiniteDimensional ℝ A] {L : LG G A}
theorem commutator_mem_lieAlgebra (X Y : L.g) : X.1 * Y.1 - Y.1 * X.1 ∈ L.g := by
  have d : HasDerivAt (fun t => L.r (L.ex Y t)⁻¹ * X.1 * L.r (L.ex Y t)) (X.1 * Y.1 - Y.1 * X.1) 0 := by
    simp only [← L.ex_neg]
    exact (((L.ex_d (-Y) 0).mul_const X.1).mul (L.ex_d Y 0)).congr_deriv (by simp [L.ex_zero, neg_add_eq_sub])
  exact L.g.closed_of_finiteDimensional.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.1 d) (.of_forall fun t =>
    L.g.smul_mem _ (sub_mem (L.ad _ _ X.2) (L.ad _ _ X.2)))
def br : L.g →ₗ[ℝ] L.g →ₗ[ℝ] L.g := LinearMap.mk₂ ℝ (fun X Y => ⟨_, commutator_mem_lieAlgebra X Y⟩)
  (fun _ _ _ => Subtype.ext (by simp; noncomm_ring)) (fun _ _ _ => Subtype.ext (by simp [smul_sub]))
  (fun _ _ _ => Subtype.ext (by simp; noncomm_ring)) (fun _ _ _ => Subtype.ext (by simp [smul_sub]))
theorem br_val_eq_commutator (X Y : L.g) : (br X Y).1 = X.1 * Y.1 - Y.1 * X.1 := rfl
def AdjointLinearMap (x : G) : L.g →ₗ[ℝ] L.g where
  toFun := L.Ad x
  map_add' _ _ := Subtype.ext (by simp [LG.Ad, mul_add, add_mul])
  map_smul' _ _ := Subtype.ext (by simp [LG.Ad])
theorem adjointLinearMap_val (x : G) (X : L.g) : (AdjointLinearMap x X).1 = L.r x⁻¹ * X.1 * L.r x := rfl
variable {f : G → ℂ} {g : G}
theorem IsSmoothViaAt.bil (h : IsSmoothViaAt L.r f g) : ∃ (β : L.g →ₗ[ℝ] L.g →ₗ[ℝ] ℂ) (D : L.g →ₗ[ℝ] ℂ), (∀ X, RealWhittakerUniqueness.dd L X 0 f g = D X) ∧
    (∀ X Y, RealWhittakerUniqueness.dd L X 0 (RealWhittakerUniqueness.dd L Y 0 f) g = β X Y) ∧ (∀ X Y, RealWhittakerUniqueness.dd L 0 X (RealWhittakerUniqueness.dd L 0 Y f) g = β (AdjointLinearMap g⁻¹ Y) (AdjointLinearMap g⁻¹ X)) ∧
    ∀ X Y, β X Y = β Y X + D (br Y X) := by
  obtain ⟨Q, D, h1, h2, h3⟩ := h.jet
  refine ⟨LinearMap.mk₂ ℝ (fun X Y => Q (X.1 * L.r g) (Y.1 * L.r g) + D (Y.1 * (X.1 * L.r g)))
    (fun _ _ _ => by simp [add_mul, mul_add]; ring) (fun _ _ _ => by simp [mul_add])
    (fun _ _ _ => by simp [add_mul]; ring) (fun _ _ _ => by simp [mul_add]),
    ⟨⟨fun X => D (X.1 * L.r g), fun _ _ => by simp [add_mul]⟩, fun _ _ => by simp⟩, fun X => by simp [h2, vf],
    fun X Y => by simp [h3, vf], fun X Y => ?_, fun X Y => ?_⟩
  · have e : ∀ a, L.r g⁻¹ * (L.r g * a) = a := fun a => by rw [← mul_assoc, L.rr, one_mul]
    simp [h3, vf, adjointLinearMap_val, mul_assoc, L.rr, e, h1 (L.r g * X.1)]
  · simp [br_val_eq_commutator, sub_mul, mul_assoc, h1 (X.1 * L.r g)]
variable {B : L.g →ₗ[ℝ] L.g →ₗ[ℝ] ℝ} (C : CasimirDualBases B)
def Om (f : G → ℂ) : G → ℂ := ∑ i, dd L (C.X i) 0 (dd L (C.X' i) 0 f)
theorem Om_mem_Tst (h : f ∈ SmoothTestFunctions L) : Om C f ∈ SmoothTestFunctions L := sum_mem fun i _ => dd_mem_Tst (dd_mem_Tst h _ _) _ _
theorem sum_dd_dd_involution_eq_Om (hB : ∀ x X Y, B (AdjointLinearMap x⁻¹ X) Y = B X (AdjointLinearMap x Y)) (φ : L.g →ₗ[ℝ] L.g) (h1 : ∀ x y, B (φ x) y = B x (φ y))
    (h2 : ∀ x, φ (φ x) = x) (h : IsSmoothOnLieGroup L f) : ∑ i, dd L 0 (φ (C.X i)) (dd L 0 (φ (C.X' i)) f) = Om C f := funext fun g => by
  obtain ⟨β, D, -, a, b, -⟩ := (h g).bil
  simp only [Om, Finset.sum_apply, a, b]
  have e1 := C.inv (β.compl₁₂ (AdjointLinearMap g⁻¹) (AdjointLinearMap g⁻¹)).flip φ h1 h2
  have e2 := C.symm (β.compl₁₂ (AdjointLinearMap g⁻¹) (AdjointLinearMap g⁻¹))
  exact e1.trans (e2.symm.trans (C.inv β _ (hB g) fun x => Subtype.ext (by
    simp only [adjointLinearMap_val, inv_inv, ← mul_assoc, L.rr', one_mul]; rw [mul_assoc, L.rr', mul_one])))
theorem Om_decomposition (p m z : L.g →ₗ[ℝ] L.g) (s : ∀ x, p x + m x + z x = x) (h : ∀ x y, B (p x) y = B x (m y))
    (pp : ∀ x, p (p x) = p x) (mm : ∀ x, m (m x) = m x) (zz : ∀ x, z (z x) = z x) (hf : IsSmoothOnLieGroup L f) :
    Om C f = (2 : ℂ) • ∑ i, dd L (p (C.X i)) 0 (dd L (m (C.X' i)) 0 f) +
      (∑ i, dd L (z (C.X i)) 0 (dd L (z (C.X' i)) 0 f) + dd L (∑ i, br (p (C.X i)) (m (C.X' i))) 0 f) := funext fun g => by
  obtain ⟨β, D, c, a, -, b⟩ := (hf g).bil
  simp only [Om, Finset.sum_apply, a, c, Pi.add_apply, Pi.smul_apply, C.dec β p m z s h pp mm zz, map_sum,
    b (m _) (p _), Finset.sum_add_distrib, smul_eq_mul]
  ring
theorem sum_smul_flowDeriv (hf : IsSmoothOnLieGroup L f) {I : Type} [Fintype I] (c : I → ℝ) (X : I → L.g) :
    ∑ i, (c i : ℂ) • dd L (X i) 0 f = dd L (∑ i, c i • X i) 0 f := funext fun g => by
  obtain ⟨β, D, a, -⟩ := (hf g).bil
  simp [a]
theorem exists_casimirOnFunctions_scalar {E : URep G} {P P' : (G → ℂ) →ₗ[ℂ] E.E} (hP : IsBoundedIntertwiner P) (hP' : IsBoundedIntertwiner P') (h0 : ∃ a ∈ SmoothTestFunctions L, P a ≠ 0)
    (hB : ∀ x X Y, B (AdjointLinearMap x⁻¹ X) Y = B X (AdjointLinearMap x Y)) : ∃ c : ℂ, ∀ a ∈ SmoothTestFunctions L, P (Om C a) = c • P a ∧ P' (Om C a) = c • P' a := by
  have R : ∀ f ∈ SmoothTestFunctions L, Om C f = ∑ i, dd L 0 (C.X i) (dd L 0 (C.X' i) f) := fun f hf =>
    (sum_dd_dd_involution_eq_Om C hB LinearMap.id (fun _ _ => rfl) (fun _ => rfl) hf.1).symm
  have R' : ∀ f ∈ SmoothTestFunctions L, Om C f = ∑ i, dd L 0 (C.X' i) (dd L 0 (C.X i) f) := fun f hf => (R f hf).trans (funext fun g => by
    obtain ⟨β, D, -, -, b, -⟩ := (hf.1 g).bil
    simp only [Finset.sum_apply, b]
    exact (C.symm (β.compl₁₂ (AdjointLinearMap g⁻¹) (AdjointLinearMap g⁻¹))).symm)
  have sy : ∀ {Q : (G → ℂ) →ₗ[ℂ] E.E}, IsBoundedIntertwiner Q → ∀ a ∈ SmoothTestFunctions L, ∀ b ∈ SmoothTestFunctions L, ⟪P a, Q (Om C b)⟫_ℂ = ⟪P (Om C a), Q b⟫_ℂ :=
    fun hQ a ha b hb => by
    rw [R' b hb, R a ha, map_sum, map_sum, inner_sum, sum_inner]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hP.skew hQ (dd_mem_Tst ha _ _) hb, hP.skew hQ ha (dd_mem_Tst hb _ _), neg_neg]
  have tr : ∀ a : G → ℂ, ∀ k, Om C (fun g => a (g * k)) = fun g => Om C a (g * k) := fun a k => funext fun g => by
    simp only [Om, Finset.sum_apply, dd, twoSidedFlow_zero_right, mul_assoc]
  let S : Submodule ℂ (E.E × E.E) :=
    { carrier := {p | ∃ a ∈ SmoothTestFunctions L, ∃ b ∈ SmoothTestFunctions L, p = (P a + P' b, P (Om C a) + P' (Om C b))}
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp [show Om C 0 = 0 from funext fun g => by simp [Om, dd]]; rfl⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
        have k : ∀ a ∈ SmoothTestFunctions L, ∀ b ∈ SmoothTestFunctions L, Om C (a + b) = Om C a + Om C b := fun a ha b hb => by
          rw [Om, Om, Om, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => dw_add_of_mem_Tst [(C.X' i, 0), (C.X i, 0)] ha hb
        exact ⟨_, add_mem ha ha', _, add_mem hb hb', by simp [k _ ha _ ha', k _ hb _ hb', add_add_add_comm]⟩
      smul_mem' := by
        rintro c _ ⟨a, ha, b, hb, rfl⟩
        exact ⟨_, Submodule.smul_mem _ c ha, _, Submodule.smul_mem _ c hb, by simp [Om, flowDeriv_smul, Finset.smul_sum]⟩ }
  obtain ⟨c, hc⟩ := line E S (by
      rintro k _ ⟨a, ha, b, hb, rfl⟩
      exact ⟨_, (smoothTest_family_right_translate ha).1 k, _, (smoothTest_family_right_translate hb).1 k, by simp [tr, hP.rt _ (isContinuousCompactSupport_of_smoothTest ha), hP'.rt _ (isContinuousCompactSupport_of_smoothTest hb),
        hP.rt _ (isContinuousCompactSupport_of_smoothTest (Om_mem_Tst C ha)), hP'.rt _ (isContinuousCompactSupport_of_smoothTest (Om_mem_Tst C hb))]⟩) ((SmoothTestFunctions L).map P)
    (dense_of E _ (by rintro k _ ⟨a, ha, rfl⟩; exact ⟨_, (smoothTest_family_right_translate ha).1 k, hP.rt _ (isContinuousCompactSupport_of_smoothTest ha) k⟩)
      (let ⟨a, ha, e⟩ := h0; ⟨_, ⟨a, ha, rfl⟩, e⟩)) (by
      rintro _ ⟨a, ha, rfl⟩
      refine ⟨‖P (Om C a)‖, ?_⟩
      rintro _ ⟨b, hb, b', hb', rfl⟩
      rw [inner_add_right, sy hP a ha b hb, sy hP' a ha b' hb', ← inner_add_right]
      exact norm_inner_le_norm _ _)
  have z : Om C 0 = 0 := funext fun g => by simp [Om, dd]
  exact ⟨c, fun a ha => ⟨by simpa [z] using hc _ ⟨a, ha, 0, zero_mem _, rfl⟩,
    by simpa [z] using hc _ ⟨0, zero_mem _, a, ha, rfl⟩⟩⟩
end LocalHarmonicAnalysis.RealWhittakerUniqueness
end
end
section
open Set Filter Topology MeasureTheory NormedSpace
open scoped Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalHarmonicAnalysis.RealWhittakerUniqueness
open SymplecticTransfer IntertwinerWhittakerLemmas
open Matrix
open scoped ComplexConjugate
theorem uni_adj {n : ℕ} {u v : Mx n} (h : Uni u) (h' : Uni v) {i j : Fin n} (e : (i : ℕ) = j + 1) :
    (u * v) j i = u j i + v j i := by
  have ne : j ≠ i := fun o => by simp [o] at e
  rw [mul_apply, Finset.sum_eq_add i j ne.symm (fun c _ o => ?_) (by simp) (by simp), h.dg, h'.dg, mul_one, one_mul]
  rcases lt_or_gt_of_ne o.2 with p | p
  · rw [h.up p, zero_mul]
  · rw [h'.up (show i < c from lt_of_le_of_ne (by rw [Fin.le_def]; have := Fin.lt_def.1 p; omega) o.1.symm), mul_zero]
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedRing A] [NormedAlgebra ℝ A]
  [FiniteDimensional ℝ A]
variable {L : LG G A} {W : Type} [Fintype W] {n : ℕ} (M : QuasiSplitMatrixData L W n)
namespace QuasiSplitMatrixData
theorem ρc (w) : Continuous (M.ρ w) := (M.ρ w).toLinearMap.continuous_of_finiteDimensional
theorem ext {a b : A} (h : ∀ w, M.ρ w a = M.ρ w b) : a = b := sub_eq_zero.1 (M.inj _ fun w => by simp [h w])
theorem ρinv (w) (g : G) : M.ρ w (L.r g⁻¹) = (M.ρ w (L.r g))⁻¹ :=
  (inv_eq_left_inv (by rw [← map_mul, L.rr, map_one])).symm
theorem unit (w) (g : G) : IsUnit (M.ρ w (L.r g)).det :=
  isUnit_det_of_left_inverse (B := M.ρ w (L.r g⁻¹)) (by rw [← map_mul, L.rr, map_one])
def N : Subgroup G where
  carrier := {g | M.InUnipotentRadical g}
  one_mem' := fun w => by simp [uni_one]
  mul_mem' := fun a b w => by simpa using (a w).mul (b w)
  inv_mem' := fun a w => M.ρinv w _ ▸ (a w).inv
theorem N_closed : IsClosed (M.N : Set G) := by
  have := M.cl.preimage L.emb.continuous
  rwa [preimage_image_eq _ L.emb.injective] at this
open scoped Matrix.Norms.Operator in
theorem ρexp (w) (a : A) : M.ρ w (exp a) = exp (M.ρ w a) := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ A
  exact map_exp (M.ρ w) (M.ρc w) a
theorem N_right (ν : Measure M.N) [ν.IsHaarMeasure] : ν.IsMulRightInvariant := by
  have e : ∀ w s (g : G) i j, M.ρ w (L.r (L.ex M.H s * g * (L.ex M.H s)⁻¹)) i j =
      Real.exp (s * (M.d w i - M.d w j)) * M.ρ w (L.r g) i j := fun w s g i j => by
    rw [← L.ex_neg]
    simp only [map_mul, L.r_ex, ρexp, map_smul, Submodule.coe_neg, map_neg, M.ρH, ← diagonal_smul, diagonal_neg,
      exp_diagonal, mul_diagonal, diagonal_mul, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
    rw [mul_right_comm, ← Complex.exp_add]; simp [mul_sub, sub_eq_add_neg, mul_add]
  have k : ∀ s, ∀ x ∈ M.N, L.ex M.H s * x * (L.ex M.H s)⁻¹ ∈ M.N := fun s x hx w i j l => by
    rw [e, hx w i j l]; by_cases o : i = j <;> simp [o, one_apply]
  refine WhittakerFunctionals.right_of_contract M.N_closed (fun u hu V hV => ?_) ν
  have : Tendsto (fun s : ℝ => L.ex M.H s * u * (L.ex M.H s)⁻¹) atBot (𝓝 1) := by
    have emb := (LinearMap.isClosedEmbedding_of_injective (f := LinearMap.pi fun w => (M.ρ w).toLinearMap)
      (LinearMap.ker_eq_bot'.2 fun a h => M.inj a fun w => congrFun h w)).isEmbedding
    rw [L.emb.tendsto_nhds_iff, emb.tendsto_nhds_iff]
    refine tendsto_pi_nhds.2 fun w => tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    show Tendsto (fun s : ℝ => M.ρ w (L.r (L.ex M.H s * u * (L.ex M.H s)⁻¹)) i j) _ (𝓝 (M.ρ w (L.r 1) i j))
    simp only [e, map_one]
    rcases le_or_gt j i with l | l
    · rw [hu w i j l]; by_cases o : i = j <;> simp [o, one_apply]
    · rw [one_apply_ne l.ne]
      have := (Complex.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp
        (tendsto_id.atBot_mul_const (sub_pos.2 (M.anti w l))))
      simpa using this.mul_const (M.ρ w (L.r u) i j)
  obtain ⟨s, hs⟩ := (this.eventually hV).exists
  exact ⟨_, fun x => ⟨k s x, fun h => by
    have := k (-s) _ h
    rw [show L.ex M.H (-s) = (L.ex M.H s)⁻¹ from eq_inv_of_mul_eq_one_left (by rw [← L.ex_add, neg_add_cancel, L.ex_zero])] at this
    simpa [mul_assoc] using this⟩, hs⟩
def tr : A →ₗ[ℝ] ℝ where
  toFun a := ∑ w, (M.ρ w a).trace.re
  map_add' := by simp [Finset.sum_add_distrib]
  map_smul' := by simp [Finset.mul_sum]
theorem B_eq (a b) : M.B a b = M.tr (a * b) := by simp [B, tr]
theorem tr_comm (a b) : M.tr (a * b) = M.tr (b * a) := by simp [tr, trace_mul_comm (M.ρ _ a)]
def LieTraceForm : L.g →ₗ[ℝ] L.g →ₗ[ℝ] ℝ := ((LinearMap.mul ℝ A).compr₂ M.tr).compl₁₂ L.g.subtype L.g.subtype
theorem lieTraceForm_eq_trace (X Y : L.g) : M.LieTraceForm X Y = M.tr (X.1 * Y.1) := rfl
theorem cas : Nonempty (CasimirDualBases M.LieTraceForm) := nonempty_casimir_of_nondegenerate (fun x y => M.tr_comm _ _) fun x h => by
  obtain ⟨X, h1, h2⟩ := M.star x x.2
  have := h ⟨X, h1⟩
  simp only [lieTraceForm_eq_trace, tr, LinearMap.coe_mk, AddHom.coe_mk, map_mul, h2, trace, diag, mul_apply, conjTranspose_apply,
    Complex.re_sum, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re] at this
  refine Subtype.ext (M.inj _ fun w => Matrix.ext fun i j => Complex.normSq_eq_zero.1 ?_)
  have p := fun w i j => Complex.normSq_nonneg (M.ρ w x i j)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => p w i j).1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => p w i j).1 ((Finset.sum_eq_zero_iff_of_nonneg fun w _ => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => p w i j).1 this w (by simp)) i (by simp)) j (by simp)
theorem B_Ad (x : G) (X Y : L.g) : M.LieTraceForm (AdjointLinearMap x⁻¹ X) Y = M.LieTraceForm X (AdjointLinearMap x Y) := by
  simp only [lieTraceForm_eq_trace, adjointLinearMap_val, inv_inv, mul_assoc]; rw [M.tr_comm]; simp only [mul_assoc]
theorem τ_mul (a b) : M.τ (a * b) = M.τ b * M.τ a := M.ext fun w => Matrix.ext fun i j => by
  simp only [map_mul, M.ρτ, mul_apply, Finset.mul_sum, Finset.sum_div]
  refine (Equiv.sum_comp Fin.revPerm _).symm.trans (Finset.sum_congr rfl fun k _ => ?_)
  have := M.e0 w k
  simp; field_simp
theorem τ_τ (a) : M.τ (M.τ a) = a := M.ext fun w => Matrix.ext fun i j => by
  have := M.e0 w i; have := M.e0 w j
  simp only [M.ρτ, M.sign_rev, Fin.rev_rev]; field_simp
theorem τ_one : M.τ 1 = 1 := by simpa [τ_τ] using (M.τ_mul (M.τ 1) 1).symm
theorem tr_τ (a) : M.tr (M.τ a) = M.tr a := Finset.sum_congr rfl fun w _ => congrArg _
  ((Finset.sum_congr rfl fun i _ => by simp [M.ρτ, M.e0]).trans (Equiv.sum_comp Fin.revPerm fun i => M.ρ w a i i))
theorem B_τ (a b) : M.tr (M.τ a * b) = M.tr (a * M.τ b) := by rw [← tr_τ, τ_mul, τ_τ, tr_comm]
def τL : L.g →ₗ[ℝ] L.g := M.τ.restrict M.τg
def t (g : G) : G := (M.τG g).choose
theorem r_t (g : G) : L.r (M.t g) = M.τ (L.r g) := (M.τG g).choose_spec
theorem t_mul (a b : G) : M.t (a * b) = M.t b * M.t a := L.emb.injective (by simp [r_t, τ_mul])
theorem t_t (a : G) : M.t (M.t a) = a := L.emb.injective (by simp [r_t, τ_τ])
theorem t_one : M.t 1 = 1 := L.emb.injective (by simp [r_t, τ_one])
theorem t_inv (a : G) : M.t a⁻¹ = (M.t a)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← t_mul, mul_inv_cancel, t_one])
theorem t_cont : Continuous M.t := L.emb.continuous_iff.2 (by
  simpa only [Function.comp_def, r_t] using M.τ.continuous_of_finiteDimensional.comp L.emb.continuous)
theorem t_ex (X s) : M.t (L.ex X s) = L.ex (M.τL X) s := L.emb.injective (by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ A
  let f : A →+* Aᵐᵒᵖ := ⟨⟨⟨fun a => .op (M.τ a), by simp [τ_one]⟩, by simp [τ_mul]⟩, by simp, by simp⟩
  have := map_exp f (MulOpposite.continuous_op.comp M.τ.continuous_of_finiteDimensional) (s • X.1)
  rw [r_t, L.r_ex, L.r_ex]
  exact MulOpposite.op_injective (this.trans ((exp_op _).trans (by simp [τL])))) 
theorem t_N {u} (h : u ∈ M.N) : M.t u ∈ M.N := fun w i j l => by
  rw [r_t, M.ρτ, h w _ _ (Fin.rev_le_rev.2 l)]
  by_cases o : i = j <;> simp [o, one_apply, M.e0, eq_comm]
theorem χ_t (u) : M.χ (M.t u) = M.χ u := by rw [χ, χ, B_eq, B_eq, r_t, ← B_τ, M.τY]
theorem χ_mul {u v} (h : u ∈ M.N) (h' : v ∈ M.N) : M.χ (u * v) = M.χ u * M.χ v := by
  rw [χ, χ, χ, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
  simp only [B, map_mul, ← Finset.sum_add_distrib, ← Complex.add_re, trace, diag, mul_apply (M := M.ρ _ M.Y)]
  congr 8; funext w; congr 2; funext i; congr 1; funext j
  by_cases o : M.ρ w M.Y i j = 0
  · simp [o]
  · rw [uni_adj (h w) (h' w) ((M.ρY w i j).1 o), mul_add]
theorem χ_uni (u) : conj (M.χ u) * M.χ u = 1 := by
  rw [χ, ← Complex.exp_conj, ← Complex.exp_add]; simp
theorem χ_one : M.χ 1 = 1 := by
  have := M.χ_mul M.N.one_mem M.N.one_mem
  exact mul_left_cancel₀ (a := M.χ 1) (Complex.exp_ne_zero _) (by simpa using this.symm)
theorem χ_cont : Continuous M.χ := by
  have := (M.tr.continuous_of_finiteDimensional.comp (continuous_const_mul M.Y.1)).comp L.emb.continuous
  unfold χ; simp only [B_eq]
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp this))
theorem χ_d (U : L.g) (h : M.tr M.Y = 0) : HasDerivAt (fun t => M.χ (L.ex U t)) (Complex.I * M.LieTraceForm M.Y U) 0 := by
  have := (M.tr.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 ((L.ex_d U 0).const_mul M.Y.1)).ofReal_comp
  unfold χ; simp only [B_eq]
  exact (this.const_mul Complex.I).cexp.congr_deriv (by simp [L.ex_zero, h, lieTraceForm_eq_trace])
theorem trY : M.tr M.Y = 0 := Finset.sum_eq_zero fun w _ => by
  rw [trace, Finset.sum_eq_zero fun i _ => by_contra fun o => by simpa using (M.ρY w i i).1 o]; rfl
theorem ex_up {Z : L.g} (h : ∀ w, Up (M.ρ w Z)) (t w) : Up (M.ρ w (L.r (L.ex Z t))) := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ A
  let S : Subalgebra ℝ A :=
    { carrier := {a | Up (M.ρ w a)}
      mul_mem' := fun a b => by simpa using a.mul b
      add_mem' := fun a b => by simpa using a.add b
      algebraMap_mem' := fun c i j l => by simp [algebraMap_matrix_apply, show i ≠ j from ne_of_gt l] }
  rw [L.r_ex]
  exact exp_mem (s := S) S.toSubmodule.closed_of_finiteDimensional (S.smul_mem (h w) t)
theorem ex_N {U : L.g} (h : ∀ w i j, j ≤ i → M.ρ w U i j = 0) (t) : L.ex U t ∈ M.N := fun w => by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ A
  let S : Subalgebra ℝ (A × ℝ) :=
    { carrier := {a | Up (M.ρ w a.1) ∧ ∀ i, M.ρ w a.1 i i = a.2}
      mul_mem' := fun a b => ⟨by simpa using a.1.mul b.1, fun i => by simp [upperTriangular_mul_diag₄ a.1 b.1, a.2, b.2]⟩
      add_mem' := fun a b => ⟨by simpa using a.1.add b.1, fun i => by simp [a.2, b.2]⟩
      algebraMap_mem' := fun c => ⟨fun i j l => by simp [algebraMap_matrix_apply, show i ≠ j from ne_of_gt l], fun i => by
        simp [algebraMap_matrix_apply]⟩ }
  have := exp_mem (s := S) S.toSubmodule.closed_of_finiteDimensional (x := (t • U.1, 0))
    ⟨fun i j l => by simp [h w i j (le_of_lt l)], fun i => by simp [h w i i le_rfl]⟩
  rw [L.r_ex]
  have e1 := Prod.fst_exp (t • U.1, (0 : ℝ))
  have e2 := Prod.snd_exp (t • U.1, (0 : ℝ))
  exact uni_of (e1 ▸ this.1) fun i => (e1 ▸ this.2 i).trans (by rw [e2]; simp)
theorem ex_cut (c : Fin n → Fin n → Prop) [∀ i j, Decidable (c i j)]
    (h : ∀ X ∈ L.g, ∃ U ∈ L.g, ∀ w i j, M.ρ w U i j = if c i j then M.ρ w X i j else 0) :
    ∃ p : L.g →ₗ[ℝ] L.g, ∀ X w i j, M.ρ w (p X) i j = if c i j then M.ρ w X i j else 0 := by
  choose U h1 h2 using h
  exact ⟨⟨⟨fun X => ⟨U X X.2, h1 _ _⟩, fun X Y => Subtype.ext (M.ext fun w => Matrix.ext fun i j => by
    simp only [Submodule.coe_add, map_add, Matrix.add_apply, h2]; split_ifs <;> simp)⟩,
    fun a X => Subtype.ext (M.ext fun w => Matrix.ext fun i j => by
      simp only [SetLike.val_smul, map_smul, Matrix.smul_apply, h2]; split_ifs <;> simp)⟩, fun X => h2 _ X.2⟩
theorem exists_triangular_decomposition : ∃ p m z : L.g →ₗ[ℝ] L.g, (∀ X w i j, M.ρ w (p X) i j = if i < j then M.ρ w X i j else 0) ∧
    (∀ X w i j, M.ρ w (m X) i j = if j < i then M.ρ w X i j else 0) ∧
    (∀ X w i j, M.ρ w (z X) i j = if i = j then M.ρ w X i j else 0) := by
  obtain ⟨p, hp⟩ := M.ex_cut (· < ·) M.up
  obtain ⟨m, hm⟩ := M.ex_cut (fun i j => j < i) fun X hX => by
    obtain ⟨a, a1, a2⟩ := M.star X hX
    obtain ⟨b, b1, b2⟩ := M.up a a1
    obtain ⟨c, c1, c2⟩ := M.star b b1
    exact ⟨c, c1, fun w i j => by simp only [c2, conjTranspose_apply, b2, a2]; split_ifs <;> simp⟩
  refine ⟨p, m, LinearMap.id - p - m, hp, hm, fun X w i j => ?_⟩
  simp only [LinearMap.sub_apply, LinearMap.id_apply, AddSubgroupClass.coe_sub, map_sub, Matrix.sub_apply, hp, hm]
  rcases lt_trichotomy i j with l | l | l
  · simp [l, l.ne, l.not_gt]
  · simp [l]
  · simp [l, l.ne', l.not_gt]
end QuasiSplitMatrixData
end LocalHarmonicAnalysis.RealWhittakerUniqueness
end
end
section
open Set Filter Topology MeasureTheory NormedSpace
open scoped Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalHarmonicAnalysis.RealWhittakerUniqueness
open SymplecticTransfer IntertwinerWhittakerLemmas
open Matrix
open scoped ComplexConjugate ContDiff Matrix.Norms.Operator
section sm
variable {Z V : Type} [TopologicalSpace Z] [NormedAddCommGroup V] [NormedSpace ℝ V] {ρ : Z → V} {z : Z} {n : ℕ}
  {f g : Z → Mx n}
theorem IsSmoothViaAt.lin {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
    [FiniteDimensional ℝ W] {f : Z → W} (h : IsSmoothViaAt ρ f z) (l : W →ₗ[ℝ] W') : IsSmoothViaAt ρ (fun y => l (f y)) z :=
  h.comp l.toContinuousLinearMap.contDiff.contDiffAt
theorem IsSmoothViaAt.mm (h : IsSmoothViaAt ρ f z) (h' : IsSmoothViaAt ρ g z) : IsSmoothViaAt ρ (fun y => f y * g y) z :=
  (h.pair h').comp (u := fun p => p.1 * p.2) (contDiffAt_fst.mul contDiffAt_snd)
theorem IsSmoothViaAt.ent (h : IsSmoothViaAt ρ f z) (i j) : IsSmoothViaAt ρ (fun y => f y i j) z := h.lin (entryLinearMap ℝ ℂ i j)
theorem smAt_matrix_of_entries (h : ∀ i j, IsSmoothViaAt ρ (fun y => f y i j) z) : IsSmoothViaAt ρ f z :=
  (smAt_pi_of_forall fun i => smAt_pi_of_forall (h i)).lin (W' := Mx n) (ofLinearEquiv ℝ).toLinearMap
theorem IsSmoothViaAt.matrix_inv₂ (h : IsSmoothViaAt ρ f z) (e : IsUnit (f z).det) : IsSmoothViaAt ρ (fun y => (f y)⁻¹) z := by
  simp only [nonsing_inv_eq_ringInverse]
  exact h.comp (contDiffAt_ringInverse ℝ ((isUnit_iff_isUnit_det _).2 e).unit)
theorem IsSmoothViaAt.bl (h : IsSmoothViaAt ρ f z) (i) : IsSmoothViaAt ρ (fun y => bl i (f y)) z :=
  (((smAt_const_fun _).mm h).mm (smAt_const_fun _)).add (smAt_const_fun _)
theorem IsSmoothViaAt.zi (h : IsSmoothViaAt ρ f z) (e : OO (f z)) (j a b) : IsSmoothViaAt ρ (fun y => zi j (f y) a b) z :=
  (((smAt_matrix_of_entries (f := fun y => rj (f y)) fun a b => h.ent a b.rev).bl j).matrix_inv₂ (e j)).ent a b
theorem IsSmoothViaAt.div {f g : Z → ℂ} (h : IsSmoothViaAt ρ f z) (h' : IsSmoothViaAt ρ g z) (e : g z ≠ 0) : IsSmoothViaAt ρ (fun y => f y / g y) z := by
  simp only [div_eq_mul_inv]; exact h.mul (h'.comp (contDiffAt_inv ℝ e))
end sm
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedRing A] [NormedAlgebra ℝ A]
  [FiniteDimensional ℝ A]
variable {L : LG G A} {W : Type} [Fintype W] {n : ℕ} (M : QuasiSplitMatrixData L W n)
namespace QuasiSplitMatrixData
theorem smρ (w g) : IsSmoothViaAt L.r (fun y => M.ρ w (L.r y)) g := (smAt_of_contDiffAt contDiffAt_id).lin (M.ρ w).toLinearMap
def O : Set G := {g | ∀ w, OO (M.ρ w (L.r g))}
def Dec (g a s b : G) : Prop := a ∈ M.N ∧ b ∈ M.N ∧ (∀ w, Mon (M.ρ w (L.r s)) Fin.revPerm) ∧ g = a * s * b
variable {M}
theorem Dec.ρ {g a s b} (h : M.Dec g a s b) (w) : M.ρ w (L.r g) = M.ρ w (L.r a) * M.ρ w (L.r s) * M.ρ w (L.r b) := by
  simp [h.2.2.2]
theorem Dec.mem {g a s b} (h : M.Dec g a s b) : g ∈ M.O := fun w => h.ρ w ▸ mul_mem_bigCell (h.1 w) (h.2.2.1 w) (h.2.1 w)
theorem Dec.tr {g a s b u v} (h : M.Dec g a s b) (hu : u ∈ M.N) (hv : v ∈ M.N) : M.Dec (u * g * v) (u * a) s (b * v) :=
  ⟨mul_mem hu h.1, mul_mem h.2.1 hv, h.2.2.1, by simp [h.2.2.2, mul_assoc]⟩
theorem Dec.fix {g a s b} (h : M.Dec g a s b) : M.t s = s := L.emb.injective (M.ext fun w => Matrix.ext fun i j => by
  rw [r_t, M.ρτ]
  by_cases o : j = i.rev
  · have := M.e0 w i
    simp [o, M.sign_rev]; field_simp
  · rw [(h.2.2.1 w).1 i j o, (h.2.2.1 w).1 _ _ (by simpa using fun e => o (by simp [← e]))]; simp)
theorem dec {g} (h : g ∈ M.O) : ∃ a s b, M.Dec g a s b := by
  choose u s u' σ h1 h2 h3 h4 using fun w => bruhat (M.unit w g)
  have e : ∀ w, σ w = Fin.revPerm := fun w => rev_of (h1 w) (h3 w) (h2 w) (h4 w ▸ h w)
  obtain ⟨⟨a, ha⟩, b, hb⟩ := M.big g u s u' fun w => ⟨h1 w, fun i j o => (h3 w).1 i j (by rwa [e]), h2 w, h4 w⟩
  refine ⟨a, a⁻¹ * g * b⁻¹, b, fun w => ha w ▸ h1 w, fun w => hb w ▸ h2 w, fun w => ?_, by simp [mul_assoc]⟩
  rw [map_mul, map_mul, map_mul, map_mul, ρinv, ρinv, ha, hb, h4, Matrix.mul_assoc (u w),
    nonsing_inv_mul_cancel_left _ _ (h1 w).det, mul_nonsing_inv_cancel_right _ _ (h2 w).det, ← e w]
  exact h3 w
variable (M)
theorem O_open : IsOpen M.O := by
  simp only [O, OO, setOf_forall, isUnit_iff_ne_zero]
  refine isOpen_iInter_of_finite fun w => isOpen_iInter_of_finite fun j => isOpen_ne_fun (Continuous.matrix_det ?_)
    continuous_const
  exact continuous_iff_continuousAt.2 fun g => ((smAt_matrix_of_entries (f := fun y => rj (M.ρ w (L.r y))) fun a b =>
    (M.smρ w g).ent a b.rev).bl j).cont L.emb.continuous
def eH (m : M.N × M.N) : (W → Mx n) × (W → Mx n) := (fun w => M.ρ w (L.r (m.1⁻¹).1), fun w => M.ρ w (L.r m.2.1))
theorem isClosedEmbedding_eH : IsClosedEmbedding M.eH := by
  have a := LinearMap.isClosedEmbedding_of_injective (f := LinearMap.pi fun w => (M.ρ w).toLinearMap)
      (LinearMap.ker_eq_bot'.2 fun a h => M.inj a fun w => congrFun h w)
  have b : IsClosedEmbedding fun u : M.N => L.r u.1 := ⟨L.emb.comp .subtypeVal, by
    rw [show (fun u : M.N => L.r u.1) = L.r ∘ Subtype.val from rfl, range_comp, Subtype.range_coe]; exact M.cl⟩
  have c := a.comp b
  have d := c.comp (Homeomorph.inv M.N).isClosedEmbedding
  exact ⟨d.isEmbedding.prodMap c.isEmbedding, by
    have := d.isClosed_range.prod c.isClosed_range
    rwa [← range_prodMap] at this⟩
theorem ex_p : ∃ p : G → M.N × M.N, (∀ g a s b (h : M.Dec g a s b), p g = (⟨a, h.1⟩, ⟨b, h.2.1⟩⁻¹)) ∧
    ∀ g ∈ M.O, IsSmoothViaAt L.r (fun y => M.eH (p y)) g := by
  have k : ∀ g a s b (h : M.Dec g a s b), M.eH (⟨a, h.1⟩, ⟨b, h.2.1⟩⁻¹) =
      (fun w => nu1 (M.ρ w (L.r g)), fun w => nu2 (M.ρ w (L.r g))) := fun g a s b h => Prod.ext
    (funext fun w => (M.ρinv w a).trans (by dsimp only; rw [h.ρ, (leftUnipotentFactor_eq_inv (h.1 w) (h.2.2.1 w) (h.2.1 w)).1]))
    (funext fun w => (M.ρinv w b).trans (by dsimp only; rw [h.ρ, rightUnipotentFactor_eq_inv (h.1 w) (h.2.2.1 w) (h.2.1 w)]))
  let p : G → M.N × M.N := fun g => Function.invFun M.eH (fun w => nu1 (M.ρ w (L.r g)), fun w => nu2 (M.ρ w (L.r g)))
  have e : ∀ g a s b (h : M.Dec g a s b), p g = (⟨a, h.1⟩, ⟨b, h.2.1⟩⁻¹) := fun g a s b h => by
    simp only [p, ← k g a s b h, Function.leftInverse_invFun M.isClosedEmbedding_eH.injective _]
  refine ⟨p, e, fun g hg => IsSmoothViaAt.congr (f := fun y => (fun w => nu1 (M.ρ w (L.r y)), fun w => nu2 (M.ρ w (L.r y)))) ?_
    (Eventually.mono (M.O_open.mem_nhds hg) fun y hy => let ⟨a, s, b, h⟩ := dec hy; (congrArg _ (e _ _ _ _ h)).trans (k _ _ _ _ h))⟩
  obtain ⟨a, s, b, h⟩ := dec hg
  have z : ∀ w j, zi j (M.ρ w (L.r g)) j j ≠ 0 := fun w => h.ρ w ▸ (leftUnipotentFactor_eq_inv (h.1 w) (h.2.2.1 w) (h.2.1 w)).2
  exact (smAt_pi_of_forall fun w => smAt_matrix_of_entries fun i j => ((M.smρ w g).zi (hg w) _ _ _).div ((M.smρ w g).zi (hg w) _ _ _) (z w _)).pair
    (smAt_pi_of_forall fun w => smAt_matrix_of_entries fun i j => ((M.smρ w g).zi (hg w) _ _ _).div ((M.smρ w g).zi (hg w) _ _ _) (z w _))
def tH : G ≃ₜ G := ⟨⟨M.t, M.t, M.t_t, M.t_t⟩, M.t_cont, M.t_cont⟩
variable {M} {f : G → ℂ}
theorem comp_involution_mem_smoothTestFunctions (h : f ∈ SmoothTestFunctions L) : (fun g => f (M.t g)) ∈ SmoothTestFunctions L :=
  ⟨fun g => (h.1 _).pull M.t_cont.continuousAt (by simp only [r_t]; exact (smAt_of_contDiffAt contDiffAt_id).lin M.τ),
    h.2.comp_homeomorph M.tH⟩
theorem χ_inv {u} (h : u ∈ M.N) : M.χ u⁻¹ * M.χ u = 1 := by rw [← M.χ_mul (inv_mem h) h, inv_mul_cancel, χ_one]
theorem open_cell {T : (G → ℂ) →ₗ[ℂ] ℂ} (ic : IC L T) (lf : ∀ f ∈ SmoothTestFunctions L, ∀ u ∈ M.N, T (fun g => f (u * g)) = M.χ u * T f)
    (rt : ∀ f ∈ SmoothTestFunctions L, ∀ u ∈ M.N, T (fun g => f (g * u)) = M.χ u * T f) : Good L (T - T ∘ₗ LinearMap.funLeft ℂ ℂ M.t) M.O := by
  intro f hf hs
  have : LocallyCompactSpace M.N := M.N_closed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let ν0 : Measure M.N := Measure.haar
  have := M.N_right ν0
  let ν := ν0.prod ν0
  obtain ⟨p, p1, p2⟩ := M.ex_p
  let Φ : ContDiffBump (M.eH 1) := ⟨1, 2, one_pos, one_lt_two⟩
  have φs : HasCompactSupport fun m => Φ (M.eH m) := Φ.hasCompactSupport.comp_isClosedEmbedding M.isClosedEmbedding_eH
  have cκ : Continuous fun m : M.N × M.N => M.χ m.1 * M.χ (m.2.1)⁻¹ := by have := M.χ_cont; fun_prop
  have tO : ∀ g ∈ M.O, M.t g ∈ M.O := fun g hg => let ⟨a, s, b, h⟩ := dec hg
    Dec.mem (a := M.t b) (s := s) (b := M.t a) ⟨M.t_N h.2.1, M.t_N h.1, h.2.2.1, by
      rw [h.2.2.2, t_mul, t_mul, h.fix, mul_assoc]⟩
  have := cell ν ic (M.N.subtype.comp (MonoidHom.fst _ _)) (M.N.subtype.comp (MonoidHom.snd _ _))
    (continuous_subtype_val.comp continuous_fst) (continuous_subtype_val.comp continuous_snd) cκ (fun f hf m => ?_)
    (O := M.O) (fun m g => ⟨fun hg => ?_, fun hg => let ⟨a, s, b, h⟩ := dec hg; (h.tr m.1.2 (inv_mem m.2.2)).mem⟩) (p := p)
    (M.isClosedEmbedding_eH.isInducing.continuousOn_iff.2 fun g hg => ((p2 g hg).cont L.emb.continuous).continuousWithinAt)
    (fun m g hg => ?_) (φ := fun m => Φ (M.eH m)) (φs.comp_left (g := Complex.ofReal) rfl) ?_ M.isClosedEmbedding_eH.continuous
    (fun m g hg => ?_) (sub_mem hf (comp_involution_mem_smoothTestFunctions (M := M) hf)) ?_ fun g hg => ?_
  · rw [map_sub] at this; exact this
  · have := lf _ ((smoothTest_family_right_translate hf).1 (m.2.1)⁻¹) _ m.1.2
    rw [rt f hf _ (inv_mem m.2.2), ← mul_assoc] at this; exact this
  · obtain ⟨a, s, b, h⟩ := dec hg
    simpa [mul_assoc] using (h.tr (inv_mem m.1.2) m.2.2).mem
  · obtain ⟨a, s, b, h⟩ := dec hg
    rw [p1 _ _ _ _ h]
    exact (p1 _ _ _ _ (h.tr m.1.2 (inv_mem m.2.2))).trans (Prod.ext rfl (Subtype.ext (by simp)))
  · rw [integral_complex_ofReal, Complex.ofReal_ne_zero]
    exact ((Φ.continuous.comp M.isClosedEmbedding_eH.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) φs
      (fun _ => Φ.nonneg) (by simp [Φ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)])).ne'
  · have e : ∀ m m', M.eH (m * m') = ((M.eH m').1 * (M.eH m).1, (M.eH m).2 * (M.eH m').2) := fun m m' =>
      Prod.ext (funext fun w => by simp [eH]) (funext fun w => by simp [eH])
    simp only [e]
    have a := (p2 g hg).pull (ρ' := fun q : (M.N × M.N) × G => (M.eH q.1, L.r q.2)) (z' := (m, g))
      continuous_snd.continuousAt (smAt_of_contDiffAt (F := Prod.snd) contDiffAt_snd)
    exact (((smAt_of_contDiffAt (F := Prod.fst) contDiffAt_fst).pair a).comp (u := fun x => (x.2.1 * x.1.1, x.1.2 * x.2.2))
      (by fun_prop)).comp (u := fun x => (Φ x : ℂ)) (Complex.ofRealCLM.contDiff.comp Φ.contDiff).contDiffAt
  · refine (tsupport_sub _ _).trans (union_subset hs ?_)
    rw [show (fun g => f (M.t g)) = f ∘ M.tH from rfl, tsupport_comp_eq_preimage]
    exact fun g hg => M.t_t g ▸ tO _ (hs hg)
  · obtain ⟨a, s, b, h⟩ := dec hg
    rw [← integral_mul_left_eq_self _ ((⟨a, h.1⟩, ⟨b, h.2.1⟩⁻¹) : M.N × M.N)]
    set k := f - fun g => f (M.t g)
    have e := inv_haar ν (σ := fun m => (⟨_, inv_mem (M.t_N m.2.2)⟩, ⟨_, inv_mem (M.t_N m.1.2)⟩))
      (by have := M.t_cont; fun_prop) (fun _ _ => by simp [t_mul]) (fun _ => by simp [t_inv, t_t])
      fun m : M.N × M.N => M.χ m.1 * M.χ (m.2.1)⁻¹ * k ((m.1.1)⁻¹ * s * m.2)
    have z : ∫ m : M.N × M.N, M.χ m.1 * M.χ (m.2.1)⁻¹ * k ((m.1.1)⁻¹ * s * m.2) ∂ν = 0 := by
      refine self_eq_neg.1 (e.symm.trans ?_)
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun m => ?_)
      have : M.t m.2 * s * M.t (m.1.1)⁻¹ = M.t ((m.1.1)⁻¹ * s * m.2) := by rw [t_mul, t_mul, h.fix, mul_assoc]
      simp only [inv_inv, ← t_inv, χ_t, this, k, Pi.sub_apply, t_t]; ring
    rw [← mul_zero (M.χ a * M.χ b), ← z, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun m => ?_)
    have e1 := M.χ_mul h.1 m.1.2
    have e2 := M.χ_mul (inv_mem m.2.2) h.2.1
    simp [e1, e2, h.2.2.2, mul_assoc, mul_left_comm, mul_comm]
end QuasiSplitMatrixData
end LocalHarmonicAnalysis.RealWhittakerUniqueness
end
end
section
open Set Filter Topology MeasureTheory NormedSpace
open scoped Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalHarmonicAnalysis.RealWhittakerUniqueness
open SymplecticTransfer IntertwinerWhittakerLemmas
open Matrix
open scoped ComplexConjugate ContDiff Matrix.Norms.Operator
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedRing A] [NormedAlgebra ℝ A]
  [FiniteDimensional ℝ A]
variable {L : LG G A} {W : Type} [Fintype W] {n : ℕ} {M : QuasiSplitMatrixData L W n} {f : G → ℂ} {S T : (G → ℂ) →ₗ[ℂ] ℂ}
namespace QuasiSplitMatrixData
theorem dd_comp_t (X Y) (f : G → ℂ) : dd L X Y (fun g => f (M.t g)) = fun g => dd L (M.τL Y) (M.τL X) f (M.t g) :=
  funext fun g => by simp only [dd, fl, t_mul, t_ex, mul_assoc]
theorem dw_comp_t (w) : ∀ f : G → ℂ, dw L w (fun g => f (M.t g)) =
    fun g => dw L (w.map fun p => (M.τL p.2, M.τL p.1)) f (M.t g) := by
  induction w with
  | nil => exact fun _ => rfl
  | cons p w ih => exact fun f => by rw [dw, dd_comp_t, ih]; rfl
theorem τL_τL (X) : M.τL (M.τL X) = X := Subtype.ext (M.τ_τ _)
theorem off_t {K} (h : ∀ g ∉ K, f g = 0) : ∀ g ∉ M.t '' K, f (M.t g) = 0 := fun g hg => h _ fun e => hg ⟨_, e, M.t_t g⟩
theorem fam_t {Z : Type} [TopologicalSpace Z] {f : Z → G → ℂ} (h : Fam L f) : Fam L fun m g => f m (M.t g) :=
  ⟨fun m => comp_involution_mem_smoothTestFunctions (h.1 m), fun w => by
    simp only [dw_comp_t]
    exact ⟨(h.2 _).1.comp (continuous_id.prodMap M.t_cont), fun C hC => let ⟨K, a, b⟩ := (h.2 _).2 C hC
      ⟨_, a.image M.t_cont, fun m hm => off_t (b m hm)⟩⟩⟩
def sk (M : QuasiSplitMatrixData L W n) (T : (G → ℂ) →ₗ[ℂ] ℂ) : (G → ℂ) →ₗ[ℂ] ℂ := T - T ∘ₗ LinearMap.funLeft ℂ ℂ M.t
theorem sk_app (f) : M.sk T f = T f - T fun g => f (M.t g) := rfl
theorem auxCondition_transform (h : IC L T) : IC L (M.sk T) := fun Z _ _ _ _ _ f hf => by
  obtain ⟨a, b⟩ := h Z f hf
  obtain ⟨a', b'⟩ := h Z _ (fam_t (M := M) hf)
  refine ⟨a.sub a', fun ν c C h1 h2 h3 h4 => ?_⟩
  simp only [sk_app, smul_sub]
  rw [b ν c C h1 h2 h3 h4, b' ν c C h1 h2 h3 (comp_involution_mem_smoothTestFunctions h4), integral_sub (int_w h1 h2 h3 a) (int_w h1 h2 h3 a')]
theorem isFiniteOrderDistribution_skewPart (h : IsFiniteOrderDistribution L T) : IsFiniteOrderDistribution L (M.sk T) := by
  obtain ⟨I, _, w, hw⟩ := h
  refine ⟨I ⊕ I, inferInstance, Sum.elim w fun i => (w i).map fun p => (M.τL p.2, M.τL p.1), fun K hK => ?_⟩
  obtain ⟨C, hC⟩ := hw K hK
  obtain ⟨C', hC'⟩ := hw _ (hK.image M.t_cont)
  refine ⟨C + C', fun f hf z B hB => (norm_sub_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add (hC f hf z B fun i => hB (.inl i)) (hC' _ (comp_involution_mem_smoothTestFunctions hf) (off_t z) B fun i g => by
    rw [dw_comp_t]; exact hB (.inr i) _)
theorem Om_comp_t (C : CasimirDualBases M.LieTraceForm) (hf : f ∈ SmoothTestFunctions L) : (fun g => Om C f (M.t g)) = Om C fun g => f (M.t g) := by
  rw [← sum_dd_dd_involution_eq_Om C M.B_Ad M.τL (fun x y => M.B_τ _ _) τL_τL (comp_involution_mem_smoothTestFunctions hf).1]
  funext g
  simp only [Om, Finset.sum_apply, dd_comp_t, τL_τL, map_zero]
theorem equation (C : CasimirDualBases M.LieTraceForm) (ic : IC L S) (lf : ∀ f ∈ SmoothTestFunctions L, ∀ u ∈ M.N, S (fun g => f (u * g)) = M.χ u * S f)
    {c : ℂ} (om : ∀ f ∈ SmoothTestFunctions L, S (Om C f) = c * S f) : ∃ D : (G → ℂ) → G → ℂ, (∀ f ∈ SmoothTestFunctions L, S (dd L M.Y 0 f) = S (D f)) ∧
      (∀ f ∈ SmoothTestFunctions L, D f ∈ SmoothTestFunctions L ∧ tsupport (D f) ⊆ tsupport f) ∧ ∀ x : G → ℂ,
        (∀ b g, (∀ w, Up (M.ρ w (L.r b))) → x (b * g) = x g) → ∀ h, D (fun y => x y * h y) = fun y => x y * D h y := by
  obtain ⟨p, m, z, hp, hm, hz⟩ := M.exists_triangular_decomposition
  have ex : ∀ {X Y : L.g}, (∀ w i j, M.ρ w X i j = M.ρ w Y i j) → X = Y := fun h =>
    Subtype.ext (M.ext fun w => Matrix.ext (h w))
  have s : ∀ x, p x + m x + z x = x := fun x => ex fun w i j => by
    simp only [Submodule.coe_add, map_add, Matrix.add_apply, hp, hm, hz]
    rcases lt_trichotomy i j with l | l | l
    · simp [l, l.ne, l.not_gt]
    · simp [l]
    · simp [l, l.ne', l.not_gt]
  have ad : ∀ x y, M.LieTraceForm (p x) y = M.LieTraceForm x (m y) := fun x y => Finset.sum_congr rfl fun w _ => congrArg _ (by
    simp only [map_mul, trace, diag, mul_apply, Submodule.subtype_apply, LinearMap.mul_apply', hp, hm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> simp)
  have pp : ∀ x, p (p x) = p x := fun x => ex fun w i j => by rw [hp, hp]; split_ifs <;> rfl
  have mm : ∀ x, m (m x) = m x := fun x => ex fun w i j => by rw [hm, hm]; split_ifs <;> rfl
  have zz : ∀ x, z (z x) = z x := fun x => ex fun w i j => by rw [hz, hz]; split_ifs <;> rfl
  have mY : m M.Y = M.Y := ex fun w i j => by
    rw [hm]; split_ifs with l
    · rfl
    · exact (by_contra fun o => l (by have := (M.ρY w i j).1 o; rw [Fin.lt_def]; omega) : _ = _).symm
  have bH : ∀ X w i j, M.ρ w (br M.H X).1 i j = (M.d w i - M.d w j) * M.ρ w X i j := fun X w i j => by
    simp [br_val_eq_commutator, M.ρH, sub_mul, mul_comm]
  set H1 := ∑ i, br (p (C.X i)) (m (C.X' i)) with h1
  have hH : br M.H H1 = 0 := by
    have a := C.adj (br.compl₁₂ p m) (φ := br M.H) (ψ := fun y => -br M.H y) fun x y => by
      simp only [lieTraceForm_eq_trace, br_val_eq_commutator, map_neg, sub_mul, mul_sub, map_sub, mul_assoc, M.tr_comm M.H.1, neg_sub]
    have c1 : ∀ x, p (br M.H x) = br M.H (p x) := fun x => ex fun w i j => by rw [hp, bH, bH, hp]; split_ifs <;> simp
    have c2 : ∀ x, m (br M.H x) = br M.H (m x) := fun x => ex fun w i j => by rw [hm, bH, bH, hm]; split_ifs <;> simp
    simp only [LinearMap.compl₁₂_apply, map_neg, c1, c2, Finset.sum_neg_distrib, eq_neg_iff_add_eq_zero,
      ← Finset.sum_add_distrib] at a
    rw [h1, map_sum, ← a]
    exact Finset.sum_congr rfl fun i _ => Subtype.ext (by simp only [br_val_eq_commutator, Submodule.coe_add]; noncomm_ring)
  have uH : ∀ w, Up (M.ρ w H1) := fun w i j l => by
    have := bH H1 w i j
    rw [hH] at this
    exact (mul_eq_zero.1 (this.symm.trans (by simp))).resolve_left (by exact_mod_cast (sub_neg.2 (M.anti w l)).ne)
  have uz : ∀ X w, Up (M.ρ w (z X)) := fun X w i j l => by rw [hz, if_neg (show i ≠ j from ne_of_gt l)]
  have dU : ∀ X, ∀ h ∈ SmoothTestFunctions L, S (dd L (p X) 0 h) = Complex.I * M.LieTraceForm M.Y (p X) * S h := fun X h hh => by
    have a := ic.hd0 hh (p X) 0
    simp only [twoSidedFlow_zero_right, fun t => lf h hh _ (M.ex_N (U := p X) (fun w i j l => by rw [hp, if_neg l.not_gt]) t)] at a
    exact a.unique ((M.χ_d _ M.trY).mul_const _)
  let D0 : (G → ℂ) → G → ℂ := fun f => ∑ i, dd L (z (C.X i)) 0 (dd L (z (C.X' i)) 0 f) + dd L H1 0 f
  refine ⟨fun f => (2 * Complex.I)⁻¹ • (c • f - D0 f), fun f hf => ?_, fun f hf => ⟨Submodule.smul_mem _ _ (sub_mem
    (Submodule.smul_mem _ _ hf) (add_mem (sum_mem fun i _ => dd_mem_Tst (dd_mem_Tst hf _ _) _ _) (dd_mem_Tst hf _ _))),
    closure_minimal (fun g (hg : _ ≠ _) => by_contra fun o => hg ?_) isClosed_closure⟩, fun x hx h => ?_⟩
  · have a := om f hf
    have b := sum_smul_flowDeriv hf.1 (fun i => M.LieTraceForm (C.X i) M.Y) fun i => m (C.X' i)
    simp only [← map_smul, ← map_sum, C.e2, mY] at b
    rw [Om_decomposition C p m z s ad pp mm zz hf.1, map_add, map_smul, map_sum] at a
    simp only [fun i => dU (C.X i) _ (dd_mem_Tst hf (m (C.X' i)) 0), C.sym M.Y, ad, mY] at a
    rw [map_smul, map_sub, map_smul, smul_eq_mul c, ← a, add_sub_cancel_right, ← b, map_sum]
    simp only [map_smul, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    have := Complex.I_ne_zero
    field_simp
  · simp [D0, image_eq_zero_of_notMem_tsupport o, flowDeriv_eq_zero_of_notMem_tsupport o, fun X Y => flowDeriv_eq_zero_of_notMem_tsupport (L := L) (fun e => o (tsupport_dd_subset X Y e))]
  · have k : ∀ Z : L.g, (∀ w, Up (M.ρ w Z)) → ∀ h, dd L Z 0 (fun y => x y * h y) = fun y => x y * dd L Z 0 h y :=
      fun Z hZ h => funext fun g => by simp only [dd, twoSidedFlow_zero_right, hx _ _ (M.ex_up hZ _), deriv_const_mul_field]
    funext y
    simp only [D0, k _ (uz _), k _ uH, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul,
      ← Finset.mul_sum]
    ring
theorem vanish (fo : IsFiniteOrderDistribution L S) {D : (G → ℂ) → G → ℂ} (d1 : ∀ f ∈ SmoothTestFunctions L, S (dd L M.Y 0 f) = S (D f))
    (d2 : ∀ f ∈ SmoothTestFunctions L, D f ∈ SmoothTestFunctions L ∧ tsupport (D f) ⊆ tsupport f) (d3 : ∀ x : G → ℂ,
      (∀ b g, (∀ w, Up (M.ρ w (L.r b))) → x (b * g) = x g) → ∀ h, D (fun y => x y * h y) = fun y => x y * D h y)
    (hO : Good L S M.O) : ∀ f ∈ SmoothTestFunctions L, S f = 0 := by
  let l : G → ℕ := fun g => ∑ q : W × Fin n × Fin n, rk q.2.1 q.2.2 (M.ρ q.1 (L.r g))
  have bd : ∀ g, l g ≤ ∑ q : W × Fin n × Fin n, n := fun g => Finset.sum_le_sum fun q _ => rank_le_width _
  suffices H : ∀ k g, ∑ q : W × Fin n × Fin n, n < l g + k → ∃ O ∈ 𝓝 g, Good L S O from
    fun f hf => glue hf fun g _ => H _ g (Nat.lt_add_left _ (Nat.lt_succ_self _))
  intro k
  induction k with
  | zero => exact fun g h => absurd (bd g) (by omega)
  | succ k ih =>
    intro g0 h0
    by_cases o : g0 ∈ M.O
    · exact ⟨_, M.O_open.mem_nhds o, hO⟩
    obtain ⟨w, hw⟩ := not_forall.1 o
    obtain ⟨u, s, u', σ, h1, h2, h3, h4⟩ := bruhat (M.unit w g0)
    obtain ⟨a0, a1, e, lt⟩ := asc (σ := σ) fun e => hw (h4 ▸ mul_mem_bigCell h1 (e ▸ h3) h2)
    have us : IsUnit (s * u').det := by
      have := M.unit w g0
      rw [h4, Matrix.mul_assoc, det_mul] at this; exact isUnit_of_mul_isUnit_right this
    let F : G → Mx n := fun g => M.ρ w (L.r g) * (s * u')⁻¹
    have F0 : F g0 = u := by simp only [F]; rw [h4, Matrix.mul_assoc u, mul_nonsing_inv_cancel_right _ _ us]
    have sF : ∀ g, IsSmoothViaAt L.r F g := fun g => (M.smρ w g).mm (smAt_const_fun _)
    let x : G → ℂ := fun g => gm a1 (F g) a1 a0
    have sx : ∀ g, IsUnit (bl a1 (F g)).det → IsSmoothViaAt L.r x g := fun g h =>
      ((((sF g).bl a1).matrix_inv₂ h).mm ((smAt_const_fun _).mm (sF g))).ent _ _
    have u0 : IsUnit (bl a1 (F g0)).det := F0 ▸ isUnit_det_block_of_upper h1.up h1.det a1
    have y0 : dd L M.Y 0 x g0 = M.ρ w M.Y a1 a0 := by
      obtain ⟨z1, z2⟩ := gm_der h1 (fun i j => (M.ρY w i j).1) e
      have q := fun b => ((((sF g0).bl a1).matrix_inv₂ u0).ent a1 b).hd M.Y 0
      have v : ∀ b, HasDerivAt (fun t => (TailDiagonalProjection a1 * F (fl L M.Y 0 g0 t)) b a0) ((TailDiagonalProjection a1 * (M.ρ w M.Y * u)) b a0) 0 := fun b => by
        let lm : A →ₗ[ℝ] ℂ := entryLinearMap ℝ ℂ b a0 ∘ₗ LinearMap.mulLeft ℝ (TailDiagonalProjection a1) ∘ₗ LinearMap.mulRight ℝ (s * u')⁻¹ ∘ₗ
          (M.ρ w).toLinearMap
        refine (lm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_twoSidedFlow M.Y 0 g0)).congr_deriv ?_
        simp [lm, vf, ← F0, F, Matrix.mul_assoc]
      have := (HasDerivAt.fun_sum (u := Finset.univ) fun b _ => (q b).fun_mul (v b)).deriv
      simp only [twoSidedFlow_zero, F0, z1, mul_zero, zero_add] at this
      exact this.trans z2
    let U := {g | IsUnit (bl a1 (F g)).det ∧ dd L M.Y 0 x g ≠ 0 ∧
      ∀ q : W × Fin n × Fin n, rk q.2.1 q.2.2 (M.ρ q.1 (L.r g0)) ≤ rk q.2.1 q.2.2 (M.ρ q.1 (L.r g))}
    refine ⟨U, Eventually.and ?_ (Eventually.and ?_ (eventually_all.2 fun q => ?_)), hyper fo (fun g hg => sx g hg.1)
      (fun g hg hx => ih g ?_) (fun g hg => hg.2.1) d1 fun h hh hs => ⟨(d2 h hh).1, (d2 h hh).2.trans hs, fun k =>
        d3 (fun y => x y ^ k) (fun b g hb => ?_) h⟩⟩
    · simp only [isUnit_iff_ne_zero] at u0 ⊢
      exact ((continuous_id.matrix_det.continuousAt).comp (((sF g0).bl a1).cont L.emb.continuous)).eventually_ne u0
    · exact (((sx g0 u0).dd M.Y 0).cont L.emb.continuous).eventually_ne (y0 ▸ (M.ρY w a1 a0).2 e)
    · exact ((M.ρc q.1).comp L.emb.continuous).continuousAt.eventually (eventually_cornerRank_le _ _ _)
    · suffices l g0 < l g by omega
      refine Finset.sum_lt_sum (fun q _ => hg.2.2 q)
        ⟨(w, a1, σ a0), Finset.mem_univ _, not_le.1 fun c => hx (gm_zero h3 lt hg.1 ?_)⟩
      have : F g * s = 1 * M.ρ w (L.r g) * u'⁻¹ := by
        have : IsUnit s.det := by rw [det_mul] at us; exact isUnit_of_mul_isUnit_left us
        simp only [F]; rw [Matrix.mul_inv_rev, one_mul, Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ this]
      rw [this]
      exact (rk_le uni_one.up h2.inv.up _ _).trans (c.trans (h4 ▸ rk_le h1.up h2.up _ _))
    · simp only [x, F, map_mul, Matrix.mul_assoc, gm_up (hb w) (M.unit w b)]
end QuasiSplitMatrixData
end LocalHarmonicAnalysis.RealWhittakerUniqueness
end
end
section
open Set Filter Topology MeasureTheory NormedSpace
open scoped Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalHarmonicAnalysis.RealWhittakerUniqueness
open SymplecticTransfer IntertwinerWhittakerLemmas
open scoped ComplexConjugate
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedRing A] [NormedAlgebra ℝ A]
  [FiniteDimensional ℝ A]
variable {L : LG G A} {W : Type} [Fintype W] {n : ℕ} (M : QuasiSplitMatrixData L W n)
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {E : URep G} {P P' : (G → ℂ) →ₗ[ℂ] E.E}
namespace QuasiSplitMatrixData
include μ
theorem gk (hP : IsBoundedIntertwiner P) (hP' : IsBoundedIntertwiner P') (l : ∀ a, IsContinuousCompactSupport₂ a → ∀ u, M.InUnipotentRadical u → P (fun g => a (u * g)) = M.χ u • P a)
    (l' : ∀ a, IsContinuousCompactSupport₂ a → ∀ u, M.InUnipotentRadical u → P' (fun g => a (u * g)) = M.χ u • P' a) (h0 : ∃ a ∈ SmoothTestFunctions L, P a ≠ 0)
    {a b} (ha : a ∈ SmoothTestFunctions L) (hb : IsContinuousCompactSupport₂ b) :
    ⟪P' b, P a⟫_ℂ = ⟪P' (dag fun g => a (M.t g)), P (dag fun g => b (M.t g))⟫_ℂ := by
  obtain ⟨T, D⟩ := exT μ M.graph hP hP'
  obtain ⟨C⟩ := M.cas
  obtain ⟨c, hc⟩ := exists_casimirOnFunctions_scalar C hP hP' h0 M.B_Ad
  have lf : ∀ f ∈ SmoothTestFunctions L, ∀ u ∈ M.N, T (fun g => f (u * g)) = M.χ u * T f := fun f hf u hu =>
    D.eig f hf _ ((smoothTest_family_left_translate hf).1 u) _ (l f (isContinuousCompactSupport_of_smoothTest hf) u hu)
  have rt : ∀ f ∈ SmoothTestFunctions L, ∀ u ∈ M.N, T (fun g => f (g * u)) = M.χ u * T f := fun f hf u hu =>
    D.rt (fun b hb => l' b hb u hu) (M.χ_uni u) hf
  have om : ∀ f ∈ SmoothTestFunctions L, T (Om C f) = c * T f := fun f hf => D.eig f hf _ (Om_mem_Tst C hf) _ (hc f hf).1
  obtain ⟨D', d1, d2, d3⟩ := equation C (auxCondition_transform (M := M) D.ic) (c := c) (fun f hf u hu => by
    simp only [sk_app]
    rw [lf f hf u hu, mul_sub, ← M.χ_t u, ← rt _ (comp_involution_mem_smoothTestFunctions hf) _ (M.t_N hu)]
    simp only [t_mul, t_t]) fun f hf => by simp only [sk_app]; rw [Om_comp_t C hf, om f hf, om _ (comp_involution_mem_smoothTestFunctions hf), mul_sub]
  have z := vanish (isFiniteOrderDistribution_skewPart D.fo) d1 d2 d3 (open_cell D.ic lf rt)
  have cb : IsContinuousCompactSupport₂ fun g => b (M.t g) := ⟨hb.1.comp M.t_cont, hb.2.comp_homeomorph M.tH⟩
  rw [← D.t2 a ha b hb, ← D.t3 _ (comp_involution_mem_smoothTestFunctions ha) _ cb.dag, ← inv_haar μ (σ := fun g => M.t g⁻¹) (M.t_cont.comp continuous_inv)
    (fun _ _ => by simp [t_mul]) fun _ => by simp [t_inv, t_t]]
  refine integral_congr_ae (.of_forall fun k => ?_)
  simp only [dag, t_mul, sub_eq_zero.1 (z _ ((smoothTest_family_right_translate ha).1 _))]
  rfl
theorem uniq (hP : IsBoundedIntertwiner P) (hP' : IsBoundedIntertwiner P') (l : ∀ a, IsContinuousCompactSupport₂ a → ∀ u, M.InUnipotentRadical u → P (fun g => a (u * g)) = M.χ u • P a)
    (l' : ∀ a, IsContinuousCompactSupport₂ a → ∀ u, M.InUnipotentRadical u → P' (fun g => a (u * g)) = M.χ u • P' a) (h0 : ∃ a ∈ SmoothTestFunctions L, P a ≠ 0) :
    ∃ c : ℂ, ∀ a ∈ SmoothTestFunctions L, P' a = c • P a := by
  obtain ⟨c, hc⟩ := line E ((SmoothTestFunctions L).map (P.prod P')) (by
      rintro k _ ⟨a, ha, rfl⟩
      exact ⟨_, (smoothTest_family_right_translate ha).1 k, Prod.ext (hP.rt _ (isContinuousCompactSupport_of_smoothTest ha) k) (hP'.rt _ (isContinuousCompactSupport_of_smoothTest ha) k)⟩) ((SmoothTestFunctions L).map P)
    (dense_of E _ (by rintro k _ ⟨a, ha, rfl⟩; exact ⟨_, (smoothTest_family_right_translate ha).1 k, hP.rt _ (isContinuousCompactSupport_of_smoothTest ha) k⟩)
      (let ⟨a, ha, e⟩ := h0; ⟨_, ⟨a, ha, rfl⟩, e⟩)) (by
      rintro _ ⟨b, hb, rfl⟩
      refine ⟨‖P' (dag fun g => b (M.t g))‖, ?_⟩
      rintro _ ⟨a, ha, rfl⟩
      have e := M.gk μ hP hP l l h0 ha (isContinuousCompactSupport_of_smoothTest ha)
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
      have e' : ‖P a‖ = ‖P (dag fun g => a (M.t g))‖ :=
        (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast e)
      show ‖⟪P b, P' a⟫_ℂ‖ ≤ _ * ‖P a‖
      rw [norm_inner_symm, M.gk μ hP hP' l l' h0 hb (isContinuousCompactSupport_of_smoothTest ha), e']
      exact norm_inner_le_norm _ _)
  exact ⟨c, fun a ha => hc _ ⟨a, ha, rfl⟩⟩
end QuasiSplitMatrixData
end LocalHarmonicAnalysis.RealWhittakerUniqueness
end
end
