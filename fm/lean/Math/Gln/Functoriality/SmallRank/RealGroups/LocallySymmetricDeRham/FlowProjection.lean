import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Defs
open scoped Matrix Topology
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FlowProjection
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
  [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  (S : Sym G A ι κ)

def proj : A →L[ℝ] (ι → ℝ) := fderiv ℝ (fun a : A => S.act a 0) 1

theorem act_diff : DifferentiableAt ℝ (fun a : A => S.act a 0) 1 := by
  have h := (S.actionSmooth 1 0 S.U_zero).differentiableAt (by simp)
  rw [map_one] at h
  exact h.comp (f := fun a : A => (a, (0 : ι → ℝ))) 1 (differentiableAt_id.prodMk (differentiableAt_const _))

theorem hasDeriv_proj (Z : S.g) : HasDerivAt (fun t => S.act (S.r (S.ex Z t)) 0) (proj S Z.1) 0 := by
  have h1 : HasDerivAt (fun t => S.r (S.ex Z t)) Z.1 0 := by
    have := S.toLG.ex_d Z 0; simpa [S.toLG.ex_zero] using this
  have h3 : S.r (S.ex Z 0) = 1 := by simp [S.toLG.ex_zero]
  have h2 : HasFDerivAt (fun a : A => S.act a 0) (proj S) (S.r (S.ex Z 0)) := by
    rw [h3]; exact (act_diff S).hasFDerivAt
  exact h2.comp_hasDerivAt 0 h1

theorem proj_Y (i : ι) : proj S (S.Y i).1 = Pi.single i 1 :=
  (hasDeriv_proj S (S.Y i)).unique (S.act_Y i)

theorem proj_X (a : κ) : proj S (S.X a).1 = 0 := by
  have h : (fun t => S.act (S.r (S.ex (S.X a) t)) 0) = fun _ => (0 : ι → ℝ) := by
    funext t; rw [S.act_K _ (S.exK a t) 0 S.U_zero, Matrix.mulVec_zero]
  have := hasDeriv_proj S (S.X a); rw [h] at this
  exact this.unique (hasDerivAt_const _ _)

theorem proj_vecY (y : ι → ℝ) : proj S (noncompactCombination S y) = y := by
  simp only [noncompactCombination, map_sum, map_smul, proj_Y]
  funext j; simp [Finset.sum_apply, Pi.single_apply]

theorem proj_eq_zero_of_inCompactLieAlgebra {W : A} (h : InCompactLieAlgebra₂ S W) : proj S W = 0 := by
  obtain ⟨x, rfl⟩ := h; simp [map_sum, map_smul, proj_X]

theorem proj_eq {W : A} {y : ι → ℝ} (h : InCompactLieAlgebra₂ S (W - noncompactCombination S y)) : proj S W = y := by
  have := proj_eq_zero_of_inCompactLieAlgebra S h; rw [map_sub, proj_vecY, sub_eq_zero] at this; exact this

theorem inCompactLieAlgebra_sub {W W' : A} (h : InCompactLieAlgebra₂ S W) (h' : InCompactLieAlgebra₂ S W') : InCompactLieAlgebra₂ S (W - W') := by
  obtain ⟨x, rfl⟩ := h; obtain ⟨x', rfl⟩ := h'
  exact ⟨x - x', by simp [sub_smul, Finset.sum_sub_distrib]⟩

theorem inCompactLieAlgebra_sub_vecY_proj {W : A} (hW : W ∈ S.g) : InCompactLieAlgebra₂ S (W - noncompactCombination S (proj S W)) := by
  obtain ⟨y, x, h⟩ := S.span W hW
  have hy : proj S W = y := proj_eq S (W := W) (y := y) ⟨x, by rw [h]; simp [noncompactCombination]⟩
  rw [hy, h]; exact ⟨x, by simp [noncompactCombination]⟩

theorem inCompactLieAlgebra_of_proj_eq_zero {W : A} (hW : W ∈ S.g) (h : proj S W = 0) : InCompactLieAlgebra₂ S W := by
  have := inCompactLieAlgebra_sub_vecY_proj S hW; rw [h] at this; simpa [noncompactCombination] using this

variable {S}
def adA (p : ParabolicData S) (t : ℝ) (W : A) : A := S.r (S.ex p.A0 (-t)) * W * S.r (S.ex p.A0 t)
def BasisVectorLieLift (p : ParabolicData S) (j : ι) : S.g := (p.lie (Pi.single j 1)).choose
def AdjointFlowMatrix (p : ParabolicData S) (t : ℝ) : Matrix ι ι ℝ := Matrix.of fun i j => proj S (adA p t (BasisVectorLieLift p j).1) i

theorem adjointFlow_mem_lieAlgebra (p : ParabolicData S) (t : ℝ) {W : A} (hW : W ∈ S.g) : adA p t W ∈ S.g := by
  have h := S.toLG.ad (S.ex p.A0 t) W hW
  have e : S.r (S.ex p.A0 (-t)) = S.r (S.ex p.A0 t)⁻¹ := by
    rw [← S.toLG.ex_neg]; congr 1; exact S.toLG.emb.injective (by simp [S.toLG.r_ex])
  unfold adA; rw [e]; simpa using h

theorem adjointFlow_eq_self_of_commute (p : ParabolicData S) (t : ℝ) {W : A} (h : W * p.A0.1 = p.A0.1 * W) : adA p t W = W := by
  have c : Commute W (S.r (S.ex p.A0 t)) := by
    rw [S.toLG.r_ex]; exact ((Commute.smul_right h t).exp_right)
  unfold adA; rw [mul_assoc, c.eq, ← mul_assoc, ← map_mul, ← S.toLG.ex_add, neg_add_cancel, S.toLG.ex_zero, map_one, one_mul]

theorem proj_basisVectorLieLift (p : ParabolicData S) (j : ι) : proj S (BasisVectorLieLift p j).1 = Pi.single j 1 :=
  proj_eq S (p.lie (Pi.single j 1)).choose_spec.2

theorem adjointFlow_sum_basisVectorLieLift (p : ParabolicData S) (t : ℝ) (y : ι → ℝ) :
    adA p t (∑ j, y j • (BasisVectorLieLift p j).1) = ∑ j, y j • adA p t (BasisVectorLieLift p j).1 := by
  simp [adA, Finset.mul_sum, Finset.sum_mul]

theorem Dm_mulVec_eq_proj (p : ParabolicData S) (t : ℝ) (y : ι → ℝ) :
    AdjointFlowMatrix p t *ᵥ y = proj S (adA p t (∑ j, y j • (BasisVectorLieLift p j).1)) := by
  rw [adjointFlow_sum_basisVectorLieLift, map_sum]; funext i
  simp [AdjointFlowMatrix, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem proj_sum_basisVectorLieLift (p : ParabolicData S) (y : ι → ℝ) : proj S (∑ j, y j • (BasisVectorLieLift p j).1) = y := by
  simp only [map_sum, map_smul, proj_basisVectorLieLift]; funext j; simp [Finset.sum_apply, Pi.single_apply]

theorem adjointFlow_sub (p : ParabolicData S) (t : ℝ) (W W' : A) : adA p t (W - W') = adA p t W - adA p t W' := by
  simp [adA, mul_sub, sub_mul]

theorem key (p : ParabolicData S) (t : ℝ) (Z : S.g) (hZ : Z.1 ∈ p.lp) :
    proj S (adA p t Z.1) = AdjointFlowMatrix p t *ᵥ proj S Z.1 := by
  set y := proj S Z.1
  set Z' : A := ∑ j, y j • (BasisVectorLieLift p j).1
  have hg : Z.1 - Z' ∈ S.g := Submodule.sub_mem _ Z.2 (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (BasisVectorLieLift p j).2)
  have hl : Z.1 - Z' ∈ p.lp := Submodule.sub_mem _ hZ
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (p.lie (Pi.single j 1)).choose_spec.1)
  have hp : proj S (Z.1 - Z') = 0 := by rw [map_sub, proj_sum_basisVectorLieLift, sub_self]
  have hc := p.kc ⟨Z.1 - Z', hg⟩ hl (inCompactLieAlgebra_of_proj_eq_zero S hg hp)
  have hf := adjointFlow_eq_self_of_commute p t hc
  rw [Dm_mulVec_eq_proj, ← sub_eq_zero, ← map_sub, ← adjointFlow_sub, hf, hp]

theorem isD (p : ParabolicData S) : p.IsAdjointFlowMatrix (AdjointFlowMatrix p) := by
  intro t y Z hZ hK
  have hy : proj S Z.1 = y := proj_eq S hK
  have h := inCompactLieAlgebra_sub_vecY_proj S (adjointFlow_mem_lieAlgebra p t Z.2)
  rw [key p t Z hZ, hy] at h; exact h

theorem adjointFlow_add (p : ParabolicData S) (s t : ℝ) (W : A) : adA p (s + t) W = adA p s (adA p t W) := by
  have e1 : S.ex p.A0 (-(s + t)) = S.ex p.A0 (-s) * S.ex p.A0 (-t) := by rw [← S.toLG.ex_add]; congr 1; ring
  have e2 : S.ex p.A0 (s + t) = S.ex p.A0 t * S.ex p.A0 s := by rw [← S.toLG.ex_add]; congr 1; ring
  simp only [adA, e1, e2, map_mul, mul_assoc]

theorem adjointFlow_zero (p : ParabolicData S) (W : A) : adA p 0 W = W := by
  simp [adA, S.toLG.ex_zero]

theorem lift (p : ParabolicData S) (y : ι → ℝ) : ∃ Z : S.g, Z.1 ∈ p.lp ∧ proj S Z.1 = y :=
  ⟨(p.lie y).choose, (p.lie y).choose_spec.1, proj_eq S (p.lie y).choose_spec.2⟩

theorem mat_ext {M N : Matrix ι ι ℝ} (h : ∀ y, M *ᵥ y = N *ᵥ y) : M = N :=
  Matrix.toLin'.injective (LinearMap.ext fun y => by simp [Matrix.toLin'_apply, h y])

theorem flowMatrix_add (p : ParabolicData S) (s t : ℝ) : AdjointFlowMatrix p (s + t) = AdjointFlowMatrix p s * AdjointFlowMatrix p t := by
  refine mat_ext fun y => ?_
  obtain ⟨Z, hZ, rfl⟩ := lift p y
  have h1 := p.ad Z hZ t
  rw [← Matrix.mulVec_mulVec, ← key p t Z hZ, ← key p _ Z hZ, adjointFlow_add]
  exact key p s ⟨adA p t Z.1, adjointFlow_mem_lieAlgebra p t Z.2⟩ h1

theorem flowMatrix_zero (p : ParabolicData S) : AdjointFlowMatrix p 0 = 1 := by
  refine mat_ext fun y => ?_
  obtain ⟨Z, hZ, rfl⟩ := lift p y
  rw [← key p 0 Z hZ, adjointFlow_zero, Matrix.one_mulVec]

theorem r_ex_cont (X : S.g) : Continuous fun t => S.r (S.ex X t) :=
  continuous_iff_continuousAt.2 fun t => (S.toLG.ex_d X t).continuousAt

theorem continuous_flowMatrix (p : ParabolicData S) : Continuous (AdjointFlowMatrix p) := by
  have h : ∀ W : A, Continuous fun t => adA p t W := fun W =>
    (((r_ex_cont p.A0).comp continuous_neg).mul continuous_const).mul (r_ex_cont p.A0)
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact (continuous_apply i).comp ((proj S).continuous.comp (h _))

theorem Dm_mulVec_dotProduct_le (p : ParabolicData S) (hc : p.IsContracting) (t : ℝ) (ht : 0 ≤ t) (y : ι → ℝ) :
    (AdjointFlowMatrix p t *ᵥ y) ⬝ᵥ (AdjointFlowMatrix p t *ᵥ y) ≤ y ⬝ᵥ y := by
  obtain ⟨Z, hZ, hK⟩ := p.lie y
  exact hc t ht y _ Z hZ hK (isD p t y Z hZ hK)
end FlowProjection
end LocallySymmetricDeRham
