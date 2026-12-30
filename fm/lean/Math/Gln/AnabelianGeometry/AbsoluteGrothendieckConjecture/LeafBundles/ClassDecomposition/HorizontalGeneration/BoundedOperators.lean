import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.BoundedOperators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Derivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Statement

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

section generic

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}

def derivationBoundedOnTate (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C'))
    (r c₀ : ℝ) : Prop :=
  ∀ f ∈ tateAlgebraEqualRadius C' g r, d f ∈ tateAlgebraEqualRadius C' g r ∧
    polyradiusGaussNorm (fun _ : Fin g => r) (d f) ≤ c₀ * polyradiusGaussNorm (fun _ : Fin g => r) f

variable (B : polydiscConnectionBundle p C' g act d)

theorem exists_vectorGaussNorm_connection_le₂ {r : ℝ} (hr : 0 < r) (hrad : r ∈ admissibleNormRadii C' p) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hd : derivationBoundedOnTate d r c₀) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ w ∈ idempotentBundleSections (B.e r) r, vectorGaussNorm r (B.na w) ≤ c * vectorGaussNorm r w := by
  set col := matrixColumn (B.e r)
  have hcol : ∀ j, col j ∈ idempotentBundleSections (B.e r) r := matrixColumn_mem (B.e_mem r hrad) (B.e_idem r hrad)
  set a : Fin B.n → ℝ := fun j => c₀ * vectorGaussNorm r (col j) + vectorGaussNorm r (B.na (col j))
  have ha0 : ∀ j, 0 ≤ a j := fun j =>
    add_nonneg (mul_nonneg hc₀ (vectorGaussNorm_nonneg₄ r _)) (vectorGaussNorm_nonneg₄ r _)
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
  have h1 : vectorGaussNorm r (d (w j) • col j) ≤ vectorGaussNorm r w * (c₀ * vectorGaussNorm r (col j)) := by
    refine (vnorm_fsmul_le hr (hd _ (hw.1 j)).1 (hcol j).1).trans ?_
    calc polyradiusGaussNorm (fun _ : Fin g => r) (d (w j)) * vectorGaussNorm r (col j)
        ≤ (c₀ * vectorGaussNorm r w) * vectorGaussNorm r (col j) :=
          mul_le_mul_of_nonneg_right ((hd _ (hw.1 j)).2.trans
            (mul_le_mul_of_nonneg_left hgw hc₀)) (vectorGaussNorm_nonneg₄ r _)
      _ = vectorGaussNorm r w * (c₀ * vectorGaussNorm r (col j)) := by ring
  have h2 : vectorGaussNorm r (w j • B.na (col j)) ≤ vectorGaussNorm r w * vectorGaussNorm r (B.na (col j)) :=
    (vnorm_fsmul_le hr (hw.1 j) (B.connectionMem r hrad _ (hcol j)).1).trans
      (mul_le_mul_of_nonneg_right hgw (vectorGaussNorm_nonneg₄ r _))
  have hsum : vectorGaussNorm r (d (w j) • col j + w j • B.na (col j)) ≤ vectorGaussNorm r w * a j := by
    refine (vnorm_add_le hr (fun i => (tateAlgebraEqualRadius C' g r).mul_mem (hd _ (hw.1 j)).1
      ((hcol j).1 i)) (fun i => (tateAlgebraEqualRadius C' g r).mul_mem (hw.1 j)
        ((B.connectionMem r hrad _ (hcol j)).1 i))).trans (max_le ?_ ?_)
    · exact h1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (vectorGaussNorm_nonneg₄ r _)) hwn)
    · exact h2.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (mul_nonneg hc₀ (vectorGaussNorm_nonneg₄ r _))) hwn)
  refine hsum.trans ?_
  rw [mul_comm (∑ j, a j)]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => ha0 j) (Finset.mem_univ j)) hwn

variable {r : ℝ} (hr : 0 < r) (hrad : r ∈ admissibleNormRadii C' p) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
  (hd : derivationBoundedOnTate d r c₀)

def connectionCLM : bundleSectionSpace B hr →L[C'] bundleSectionSpace B hr :=
  (connectionLinearMap B hr hrad).mkContinuous (Classical.choose (exists_vectorGaussNorm_connection_le₂ B hr hrad hc₀ hd)) fun w =>
    (Classical.choose_spec (exists_vectorGaussNorm_connection_le₂ B hr hrad hc₀ hd)).2 w.vec w.vec_mem

@[simp] theorem connectionCLM_vec (w : bundleSectionSpace B hr) :
    (connectionCLM B hr hrad hc₀ hd w).vec = B.na w.vec :=
  rfl

def shiftedConnectionCLM (y : C') : bundleSectionSpace B hr →L[C'] bundleSectionSpace B hr :=
  connectionCLM B hr hrad hc₀ hd - y • 1

@[simp] theorem shiftedConnectionCLM_vec (y : C') (w : bundleSectionSpace B hr) :
    (shiftedConnectionCLM B hr hrad hc₀ hd y w).vec = shiftedConnection B y w.vec := by
  simp only [shiftedConnectionCLM, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, normedSections.vec_sub, normedSections.vec_smul, connectionCLM_vec, shiftedConnection,
    Csmul_eq]

theorem shiftedConnectionCLM_pow_vec (y : C') (k : ℕ) (w : bundleSectionSpace B hr) :
    ((shiftedConnectionCLM B hr hrad hc₀ hd y ^ k) w).vec = (shiftedConnection B y)^[k] w.vec := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ContinuousLinearMap.mul_apply, ih, shiftedConnectionCLM_vec, Function.iterate_succ_apply]

variable {hr} in
def sectionMulLinear {f : MvPowerSeries (Fin g) C'} (hf : f ∈ tateAlgebraEqualRadius C' g r) :
    bundleSectionSpace B hr →ₗ[C'] bundleSectionSpace B hr where
  toFun w := normedSections.mk hr (f • w.vec) (sec_smul_mem hf w.vec_mem)
  map_add' v w := normedSections.ext (by simp only [normedSections.vec_mk, normedSections.vec_add, smul_add])
  map_smul' a w := normedSections.ext (by
    simp only [normedSections.vec_mk, normedSections.vec_smul, RingHom.id_apply]
    exact smul_comm f a w.vec)

def sectionMulCLM {f : MvPowerSeries (Fin g) C'} (hf : f ∈ tateAlgebraEqualRadius C' g r) :
    bundleSectionSpace B hr →L[C'] bundleSectionSpace B hr :=
  (sectionMulLinear B (hr := hr) hf).mkContinuous (polyradiusGaussNorm (fun _ : Fin g => r) f) fun w =>
    vnorm_fsmul_le hr hf w.vec_mem.1

@[simp] theorem sectionMulCLM_vec {f : MvPowerSeries (Fin g) C'} (hf : f ∈ tateAlgebraEqualRadius C' g r)
    (w : bundleSectionSpace B hr) : (sectionMulCLM B hr hf w).vec = f • w.vec :=
  rfl

theorem sectionMulCLM_norm {f : MvPowerSeries (Fin g) C'} (hf : f ∈ tateAlgebraEqualRadius C' g r) :
    ‖sectionMulCLM B hr hf‖ ≤ polyradiusGaussNorm (fun _ : Fin g => r) f :=
  LinearMap.mkContinuous_norm_le _ (polyradiusGaussNorm_const_nonneg r f) _

theorem shiftedConnectionCLM_mul_sectionMulCLM (y : C') {s : MvPowerSeries (Fin g) C'} (hs : s ∈ tateAlgebraEqualRadius C' g r)
    (hds : d s = 1) :
    shiftedConnectionCLM B hr hrad hc₀ hd y * sectionMulCLM B hr hs =
      1 + sectionMulCLM B hr hs * shiftedConnectionCLM B hr hrad hc₀ hd y := by
  ext1 w
  apply normedSections.ext
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply, normedSections.vec_add, shiftedConnectionCLM_vec, sectionMulCLM_vec, shiftedConnection]
  rw [B.nabla_leibniz r hrad s hs _ w.vec_mem, hds, one_smul, smul_sub, smul_comm s (C y) w.vec]
  abel

end generic

section leaf

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem derivationBoundedOnTate_ds {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p) :
    derivationBoundedOnTate Y.ds r (‖Y.cs‖ / r) := by
  intro f hf
  have h0 : 0 < r := lt_of_lt_of_le
    (Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _) hr.1
  have hI := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateVectorFieldBound_thm Y.gc Y.gc_int (fun _ => r) (fun _ => ⟨h0, hr.2.1⟩) f hf
  refine ⟨?_, ?_⟩
  · rw [Y.derivationEq]
    exact Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _) hI.1
  · rw [Y.derivationEq, ← MvPowerSeries.smul_eq_C_mul, polyradiusGaussNorm_const_smul]
    have h2 := hI.2 (1 / r) (by positivity) (fun _ => le_rfl)
    calc ‖Y.cs‖ * polyradiusGaussNorm (fun _ : Fin S.g => r) (vectorFieldDerivation Y.gc f)
        ≤ ‖Y.cs‖ * (1 / r * polyradiusGaussNorm (fun _ : Fin S.g => r) f) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = ‖Y.cs‖ / r * polyradiusGaussNorm (fun _ : Fin S.g => r) f := by ring

end leaf

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
