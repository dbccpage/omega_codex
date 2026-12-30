import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.FlowProjection
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Flow
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.HomotopyOperator
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Statements
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Convolution
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LocalCalculus
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.HarmonicModuleAction
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Duality
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.FirstOrderOperators
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.ContinuousRepresentatives
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.ParametricIntegrals
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.ConjugateStar
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Differentials
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LefschetzNumber
section
open scoped Matrix Topology ContDiff
open Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FlowLocalSections
open FlowProjection
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
  [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  {S : Sym G A ι κ} {Gf : Type}

theorem r_inv_mul (x : G) : S.r x⁻¹ * S.r x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
theorem r_mul_inv (x : G) : S.r x * S.r x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

theorem r_comm (p : ParabolicData S) {m : G} (hP : m ∈ p.P) (hK : m ∈ S.K) : S.r m * p.A0.1 = p.A0.1 * S.r m := by
  have h1 : HasDerivAt (fun t => S.r (S.ex p.A0 t)) p.A0.1 0 := by
    have := S.toLG.ex_d p.A0 0; simpa [S.toLG.ex_zero] using this
  have h2 := h1.const_mul (S.r m)
  have h3 := h1.mul_const (S.r m)
  have e : (fun t => S.r m * S.r (S.ex p.A0 t)) = fun t => S.r (S.ex p.A0 t) * S.r m := by
    funext t; rw [← map_mul, ← map_mul, p.cen m hP hK t]
  rw [e] at h2
  exact h2.unique h3

theorem adjoint_noncompactCombination {m : G} (hm : m ∈ S.K) (y : ι → ℝ) : S.r m * noncompactCombination S y = noncompactCombination S (S.adp m *ᵥ y) * S.r m := by
  simp only [noncompactCombination, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  simp only [S.adjointNoncompactEq m hm, Finset.sum_mul, smul_mul_assoc, Finset.smul_sum, Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, mul_comm]

theorem noncompactCombination_injective {y y' : ι → ℝ} (h : noncompactCombination S y = noncompactCombination S y') : y = y' := by
  rw [← proj_vecY S y, ← proj_vecY S y', h]

theorem adp_mulVec_a_eq (p : ParabolicData S) {m : G} (hP : m ∈ p.P) (hK : m ∈ S.K) : S.adp m *ᵥ p.a = p.a := by
  have h := adjoint_noncompactCombination hK p.a
  rw [← p.hA, r_comm p hP hK, p.hA] at h
  refine (noncompactCombination_injective (S := S) ?_).symm
  have := congrArg (· * S.r m⁻¹) h
  simpa [mul_assoc, r_mul_inv] using this

theorem inCompactLieAlgebra_adjoint {m : G} (hm : m ∈ S.K) {W : A} (h : InCompactLieAlgebra₂ S W) : InCompactLieAlgebra₂ S (S.r m * W * S.r m⁻¹) := by
  obtain ⟨x, rfl⟩ := h
  refine ⟨fun a => ∑ b, x b * S.adk m a b, ?_⟩
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, S.adjointCompactEq m hm, mul_assoc, r_mul_inv, mul_one,
    Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]

theorem proj_ad {m : G} (hm : m ∈ S.K) {W : A} (hW : W ∈ S.g) :
    proj S (S.r m * W * S.r m⁻¹) = S.adp m *ᵥ proj S W := by
  refine proj_eq S ?_
  have h := inCompactLieAlgebra_adjoint hm (inCompactLieAlgebra_sub_vecY_proj S hW)
  have e : S.r m * noncompactCombination S (proj S W) * S.r m⁻¹ = noncompactCombination S (S.adp m *ᵥ proj S W) := by
    rw [adjoint_noncompactCombination hm, mul_assoc, r_mul_inv, mul_one]
  rw [mul_sub, sub_mul, e] at h
  exact h

theorem g_ad (m : G) {W : A} (hW : W ∈ S.g) : S.r m * W * S.r m⁻¹ ∈ S.g := by
  simpa using S.toLG.ad m⁻¹ W hW

theorem adp_apply_eq_proj_conj {k : G} (hk : k ∈ S.K) (i j : ι) : S.adp k i j = proj S (S.r k * (S.Y j).1 * S.r k⁻¹) i := by
  have h := proj_ad hk (S.Y j).2
  rw [h, proj_Y]; simp

theorem D_eq (p : ParabolicData S) {D : ℝ → Matrix ι ι ℝ} (hD : p.IsAdjointFlowMatrix D) (t : ℝ) (Z : S.g) (hZ : Z.1 ∈ p.lp) :
    D t *ᵥ proj S Z.1 = proj S (adA p t Z.1) :=
  (proj_eq S (hD t _ Z hZ (inCompactLieAlgebra_sub_vecY_proj S Z.2))).symm

theorem D_comm (p : ParabolicData S) {D : ℝ → Matrix ι ι ℝ} (hD : p.IsAdjointFlowMatrix D) {m : G} (hP : m ∈ p.P) (hK : m ∈ S.K) (t : ℝ) :
    D t * S.adp m = S.adp m * D t := by
  refine mat_ext fun y => ?_
  obtain ⟨Z, hZ, rfl⟩ := lift p y
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← proj_ad hK Z.2, D_eq p hD t Z hZ, ← proj_ad hK (adjointFlow_mem_lieAlgebra p t Z.2)]
  have := D_eq p hD t ⟨_, g_ad m Z.2⟩ (p.adK m hP hK Z hZ)
  simp only at this
  rw [this]
  congr 1
  have c1 := congrArg S.r (p.cen m hP hK (-t))
  have c2 := congrArg S.r (p.cen m⁻¹ (inv_mem hP) (inv_mem hK) t)
  simp only [map_mul] at c1 c2
  simp only [adA]
  calc _ = (S.r (S.ex p.A0 (-t)) * S.r m) * Z.1 * (S.r m⁻¹ * S.r (S.ex p.A0 t)) := by simp only [mul_assoc]
    _ = _ := by rw [← c1, c2]; simp only [mul_assoc]

theorem D_conj (p : ParabolicData S) {D : ℝ → Matrix ι ι ℝ} (hD : p.IsAdjointFlowMatrix D) {m : G} (hP : m ∈ p.P) (hK : m ∈ S.K) (t : ℝ) :
    (S.adp m)ᵀ * (D t)ᵀ * S.adp m = (D t)ᵀ := by
  have h := congrArg Matrix.transpose (D_comm p hD hP hK t)
  rw [Matrix.transpose_mul, Matrix.transpose_mul] at h
  rw [h, mul_assoc, S.adjointP_orthogonal m hK, mul_one]

def Ch (p : ParabolicData S) (x k : G) : Prop := k ∈ S.K ∧ x * k⁻¹ ∈ p.P

theorem ch_kk (p : ParabolicData S) (x : G) : Ch p x (p.kk x) := by
  have h := (p.iw x).choose_spec
  have h2 := h.2.choose_spec
  refine ⟨h2.1, ?_⟩
  have e : x * (p.kk x)⁻¹ = (p.iw x).choose := by
    change x * (h.2.choose)⁻¹ = _
    nth_rewrite 1 [h2.2]; simp
  rw [e]; exact h.1

theorem mul_inv_mem_of_isCompactComponent (p : ParabolicData S) {x k k' : G} (h : Ch p x k) (h' : Ch p x k') : k' * k⁻¹ ∈ p.P ∧ k' * k⁻¹ ∈ S.K := by
  refine ⟨?_, mul_mem h'.1 (inv_mem h.1)⟩
  have := mul_mem (inv_mem h'.2) h.2
  simpa [mul_assoc] using this

theorem xi_eq_of_isCompactComponent (p : ParabolicData S) {x k : G} (h : Ch p x k) : p.xi x = (S.adp k)ᵀ *ᵥ p.a := by
  have c := ch_kk p x
  obtain ⟨h1, h2⟩ := mul_inv_mem_of_isCompactComponent p h c
  have e : p.kk x = (p.kk x * k⁻¹) * k := by simp
  have e2 := S.adjointMatrix_mul₃ h2 h.1
  rw [← e] at e2
  have a1 : (S.adp (p.kk x * k⁻¹))ᵀ *ᵥ p.a = p.a := by
    rw [← S.adp_inv_eq_transpose h2]; exact adp_mulVec_a_eq p (inv_mem h1) (inv_mem h2)
  rw [ParabolicData.xi, e2, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, a1]

theorem flow_eq_of_isCompactComponent (p : ParabolicData S) {x k : G} (h : Ch p x k) (t : ℝ) (y : Gf) :
    p.flow t (x, y) = (x * k⁻¹ * S.ex p.A0 t * k, y) := by
  have c := ch_kk p x
  obtain ⟨h1, h2⟩ := mul_inv_mem_of_isCompactComponent p h c
  have := p.cen _ h1 h2 t
  simp only [ParabolicData.flow, Prod.mk.injEq, and_true]
  set m := p.kk x * k⁻¹ with hm
  have e : p.kk x = m * k := by simp [hm]
  rw [e]
  calc x * (m * k)⁻¹ * S.ex p.A0 t * (m * k) = x * k⁻¹ * m⁻¹ * (S.ex p.A0 t * m) * k := by simp only [mul_inv_rev, mul_assoc]
    _ = _ := by rw [← this]; simp only [mul_assoc, inv_mul_cancel_left]

theorem pullbackMatrix_eq_of_isCompactComponent (p : ParabolicData S) {D : ℝ → Matrix ι ι ℝ} (hD : p.IsAdjointFlowMatrix D) {x k : G} (h : Ch p x k) (t : ℝ) :
    (S.adp (p.kk x))ᵀ * (D t)ᵀ * S.adp (p.kk x) = (S.adp k)ᵀ * (D t)ᵀ * S.adp k := by
  have c := ch_kk p x
  obtain ⟨h1, h2⟩ := mul_inv_mem_of_isCompactComponent p h c
  have e : p.kk x = (p.kk x * k⁻¹) * k := by simp
  have e2 := S.adjointMatrix_mul₃ h2 h.1
  rw [← e] at e2
  rw [e2, Matrix.transpose_mul]
  calc _ = (S.adp k)ᵀ * ((S.adp (p.kk x * k⁻¹))ᵀ * (D t)ᵀ * S.adp (p.kk x * k⁻¹)) * S.adp k := by simp only [mul_assoc]
    _ = _ := by rw [D_conj p hD h1 h2]

end FlowLocalSections
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology ContDiff
open Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FlowLocalSections
open FlowProjection NormedSpace
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
  [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  {S : Sym G A ι κ}

def Zs (p : ParabolicData S) (s : ι → ℝ) : S.g := ∑ j, s j • BasisVectorLieLift p j

theorem Zs_val_eq_sum (p : ParabolicData S) (s : ι → ℝ) : (Zs p s).1 = ∑ j, s j • (BasisVectorLieLift p j).1 := by
  simp [Zs]

theorem Zs_mem_lp (p : ParabolicData S) (s : ι → ℝ) : (Zs p s).1 ∈ p.lp := by
  rw [Zs_val_eq_sum]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (p.lie (Pi.single j 1)).choose_spec.1

theorem proj_Zs (p : ParabolicData S) (s : ι → ℝ) : proj S (Zs p s).1 = s := by rw [Zs_val_eq_sum, proj_sum_basisVectorLieLift]

theorem parabolicLieLift_smul (p : ParabolicData S) (t : ℝ) (s : ι → ℝ) : Zs p (t • s) = t • Zs p s := by
  simp [Zs, Finset.smul_sum, smul_smul]

theorem contDiff_Zs (p : ParabolicData S) : ContDiff ℝ ∞ fun s => (Zs p s).1 := by
  simp only [Zs_val_eq_sum]
  exact ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).smul contDiff_const

theorem contDiff_exp_algebra : ContDiff ℝ ∞ (exp : A → A) :=
  contDiff_iff_contDiffAt.2 fun a => ((exp_analytic a).contDiffAt).of_le le_top

def es (p : ParabolicData S) (s : ι → ℝ) : G := S.ex (Zs p s) 1

theorem rep_localSection_eq_exp_parabolicLieLift (p : ParabolicData S) (s : ι → ℝ) : S.r (es p s) = exp (Zs p s).1 := by
  simp [es, S.toLG.r_ex]

theorem localSection_mem_parabolic (p : ParabolicData S) (s : ι → ℝ) : es p s ∈ p.P := p.lp_ex _ (Zs_mem_lp p s) 1

def ff (p : ParabolicData S) (s : ι → ℝ) : ι → ℝ := S.act (exp (Zs p s).1) 0

theorem chartMap_eq_pt_localSection (p : ParabolicData S) (s : ι → ℝ) : ff p s = S.pt (es p s) := by
  rw [ff, UnitaryBaseChange.Sym.pt, rep_localSection_eq_exp_parabolicLieLift]

theorem parabolicLieLift_zero (p : ParabolicData S) : Zs p 0 = 0 := by simp [Zs]

theorem chartMap_zero (p : ParabolicData S) : ff p 0 = 0 := by
  rw [ff, parabolicLieLift_zero]; simpa using S.act_one 0 S.U_zero

theorem contDiffAt_ff_zero (p : ParabolicData S) : ContDiffAt ℝ ⊤ (ff p) 0 := by
  have h := S.actionSmooth 1 0 S.U_zero
  have c : ContDiffAt ℝ ⊤ (fun s : ι → ℝ => (exp (Zs p s).1, (0 : ι → ℝ))) 0 := by
    refine ContDiffAt.prodMk ?_ contDiffAt_const
    have e : (fun s => (Zs p s).1) = fun s => ∑ j, s j • (BasisVectorLieLift p j).1 := funext (Zs_val_eq_sum p)
    have l : ContDiffAt ℝ ⊤ (fun s : ι → ℝ => (Zs p s).1) 0 := by
      rw [e]
      exact ContDiffAt.sum fun j _ => (contDiff_apply ℝ ℝ j).contDiffAt.smul contDiffAt_const
    exact ((exp_analytic _).contDiffAt).comp (0 : ι → ℝ) l
  have e0 : (exp (Zs p 0).1, (0 : ι → ℝ)) = (S.r 1, (0 : ι → ℝ)) := by simp [parabolicLieLift_zero]
  exact ContDiffAt.comp (g := fun q : A × (ι → ℝ) => S.act q.1 q.2) (0 : ι → ℝ) (e0 ▸ h) c

theorem hasFDerivAt_ff_zero (p : ParabolicData S) : HasFDerivAt (ff p) ((ContinuousLinearEquiv.refl ℝ (ι → ℝ) : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) : (ι → ℝ) →L[ℝ] (ι → ℝ)) 0 := by
  have d := ((contDiffAt_ff_zero p).differentiableAt (by simp)).hasFDerivAt
  suffices E : fderiv ℝ (ff p) 0 = ((ContinuousLinearEquiv.refl ℝ (ι → ℝ) : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) : (ι → ℝ) →L[ℝ] (ι → ℝ)) by
    rw [← E]; exact d
  refine ContinuousLinearMap.ext fun y => ?_
  have h1 := d.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const y) (by simp)
  have h2 := hasDeriv_proj S (Zs p y)
  have e : ff p ∘ (fun t : ℝ => id t • y) = fun t => S.act (S.r (S.ex (Zs p y) t)) 0 := by
    funext t
    simp [ff, parabolicLieLift_smul, S.toLG.r_ex]
  rw [e] at h1
  have := h1.unique h2
  rw [proj_Zs] at this
  simpa using this

theorem exists_contDiff_rightInverse_chartMap (p : ParabolicData S) : ∃ g : (ι → ℝ) → ι → ℝ, ContDiff ℝ ∞ g ∧ ∀ᶠ y in 𝓝 (0 : ι → ℝ), ff p (g y) = y := by
  have c := contDiffAt_ff_zero p
  have d := hasFDerivAt_ff_zero p
  have i1 := c.to_localInverse d (by simp)
  have i2 := (c.hasStrictFDerivAt' d (by simp)).eventually_right_inverse
  rw [chartMap_zero] at i1 i2
  obtain ⟨g', h1, h2⟩ := exists_glob (i1.eventually (by simp) |>.mono fun y hy => hy.of_le le_top)
  refine ⟨g', h1, ?_⟩
  filter_upwards [i2, h2] with y a b
  rw [← b]; exact a

theorem sec (p : ParabolicData S) (x₀ : G) : ∃ k : G → G, IsLocallySmoothRestriction S.toLG (fun x => S.r (k x)) ∧ IsLocallySmoothRestriction S.toLG (fun x => S.r (k x)⁻¹) ∧
    ∀ᶠ x in 𝓝 x₀, Ch p x (k x) := by
  obtain ⟨p₀, hp, k₀, hk, e₀⟩ := p.iw x₀
  obtain ⟨g, hg, hi⟩ := exists_contDiff_rightInverse_chartMap p
  let u : G → ι → ℝ := fun x => g (S.pt (p₀⁻¹ * x))
  have su : IsLocallySmoothRestriction S.toLG u := (S.smooth_pt₂.shL p₀⁻¹).comp hg
  have se : IsLocallySmoothRestriction S.toLG fun x => exp (Zs p (u x)).1 := su.comp (contDiff_exp_algebra.comp (contDiff_Zs p))
  have sn : IsLocallySmoothRestriction S.toLG fun x => exp (-(Zs p (u x)).1) := su.comp (contDiff_exp_algebra.comp (contDiff_Zs p).neg)
  have i1 : ∀ s, S.r (es p s)⁻¹ = exp (-(Zs p s).1) := fun s => by
    have := S.toLG.ex_neg (Zs p s) 1
    rw [es, ← this, S.toLG.r_ex]; simp
  refine ⟨fun x => (es p (u x))⁻¹ * p₀⁻¹ * x, ?_, ?_, ?_⟩
  · simp only [map_mul, i1]
    exact (sn.mul (smooth_const_lieGroup _)).mul smooth_r₂
  · simp only [mul_inv_rev, inv_inv, map_mul, rep_localSection_eq_exp_parabolicLieLift]
    exact (IsLocallySmoothRestriction.inv smooth_r₂).mul ((smooth_const_lieGroup _).mul se)
  · have c : Continuous fun x => S.pt (p₀⁻¹ * x) := (S.smooth_pt₂.shL p₀⁻¹).cont
    have z : S.pt (p₀⁻¹ * x₀) = 0 := by rw [e₀, inv_mul_cancel_left]; exact S.pt_K hk
    have ev := c.continuousAt.eventually (z.symm ▸ hi : ∀ᶠ y in 𝓝 (S.pt (p₀⁻¹ * x₀)), ff p (g y) = y)
    filter_upwards [ev] with x hx
    refine ⟨S.stab _ ?_, ?_⟩
    · change S.pt _ = 0
      rw [mul_assoc, S.pt_mul, ← hx, chartMap_eq_pt_localSection, ← S.pt_mul, inv_mul_cancel, S.pt_one]
    · have : x * ((es p (u x))⁻¹ * p₀⁻¹ * x)⁻¹ = p₀ * es p (u x) := by group
      rw [this]; exact mul_mem hp (localSection_mem_parabolic p _)

end FlowLocalSections
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology ContDiff
open Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FlowLocalSections
open FlowProjection Matrix
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
  [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  {S : Sym G A ι κ} {Gf : Type}
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf]

theorem complexify_exteriorMatrix_mul (a b : Matrix (Finset ι) (Finset ι) ℝ) : complexify₂ (a * b) = complexify₂ a * complexify₂ b :=
  Matrix.map_mul (f := Complex.ofRealHom)

theorem cl_mul (a b : Matrix ι ι ℝ) (v : Finset ι → ℂ) :
    complexify₂ (Lam a) *ᵥ (complexify₂ (Lam b) *ᵥ v) = complexify₂ (Lam (a * b)) *ᵥ v := by
  rw [Matrix.mulVec_mulVec, Lam_mul, complexify_exteriorMatrix_mul]

theorem isCompactComponent_mul_right (p : ParabolicData S) {x k₀ k : G} (h : Ch p x k₀) (hk : k ∈ S.K) : Ch p (x * k) (k₀ * k) :=
  ⟨mul_mem h.1 hk, by simpa [mul_assoc] using h.2⟩

theorem isCompactComponent_mul_left (p : ParabolicData S) {x k₀ q : G} (h : Ch p x k₀) (hq : q ∈ p.P) : Ch p (q * x) k₀ :=
  ⟨h.1, by rw [mul_assoc]; exact mul_mem hq h.2⟩

theorem xi_mul (p : ParabolicData S) (x : G) {k : G} (hk : k ∈ S.K) : p.xi (x * k) = (S.adp k)ᵀ *ᵥ p.xi x := by
  rw [xi_eq_of_isCompactComponent p (isCompactComponent_mul_right p (ch_kk p x) hk), S.adjointMatrix_mul₃ (ch_kk p x).1 hk, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]; rfl

theorem xi_left (p : ParabolicData S) (x : G) {q : G} (hq : q ∈ p.P) : p.xi (q * x) = p.xi x := by
  rw [xi_eq_of_isCompactComponent p (isCompactComponent_mul_left p (ch_kk p x) hq)]; rfl

theorem pull_eq_of_isCompactComponent (p : ParabolicData S) {D : ℝ → Matrix ι ι ℝ} (hD : p.IsAdjointFlowMatrix D) (c : Frm G Gf ι) {x : G × Gf} {k : G}
    (h : Ch p x.1 k) (t : ℝ) : p.pull D t c x =
      complexify₂ (Lam ((S.adp k)ᵀ * (D t)ᵀ * S.adp k)) *ᵥ c (x.1 * k⁻¹ * S.ex p.A0 t * k, x.2) := by
  simp only [ParabolicData.pull]
  rw [pullbackMatrix_eq_of_isCompactComponent p hD h t, show p.flow t x = _ from flow_eq_of_isCompactComponent p h t x.2]

variable {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf}

theorem pull_eqv (p : ParabolicData S) {D : ℝ → Matrix ι ι ℝ} (hD : p.IsAdjointFlowMatrix D) (hΓ : ∀ γ ∈ Γ, γ.1 ∈ p.P) {c : Frm G Gf ι}
    (hc : IsEquivariantForm₃ S Γ L c) (t : ℝ) : IsEquivariantForm₃ S Γ L (p.pull D t c) where
  eqK := by
    intro k hk x
    have h0 : Ch p x.1 (p.kk x.1) := ch_kk p _
    generalize p.kk x.1 = k₀ at h0
    have h1 : Ch p (x.1 * k, x.2).1 (k₀ * k) := isCompactComponent_mul_right p h0 hk
    rw [pull_eq_of_isCompactComponent p hD c (x := (x.1 * k, x.2)) h1 t, pull_eq_of_isCompactComponent p hD c h0 t, cl_mul]
    have e1 : S.adp k * ((S.adp (k₀ * k))ᵀ * (D t)ᵀ * S.adp (k₀ * k)) = ((S.adp k₀)ᵀ * (D t)ᵀ * S.adp k₀) * S.adp k := by
      rw [S.adjointMatrix_mul₃ h0.1 hk, Matrix.transpose_mul]
      calc _ = (S.adp k * (S.adp k)ᵀ) * ((S.adp k₀)ᵀ * (D t)ᵀ * (S.adp k₀ * S.adp k)) := by simp only [mul_assoc]
        _ = _ := by rw [S.adjointP_orthogonal' hk]; simp only [one_mul, mul_assoc]
    rw [e1, ← cl_mul]
    have e2 : x.1 * k * (k₀ * k)⁻¹ * S.ex p.A0 t * (k₀ * k) = (x.1 * k₀⁻¹ * S.ex p.A0 t * k₀) * k := by group
    simp only [e2]
    have := hc.eqK k hk (x.1 * k₀⁻¹ * S.ex p.A0 t * k₀, x.2)
    simp only at this
    rw [this]
  inv := by
    intro γ hγ x
    have h0 : Ch p x.1 (p.kk x.1) := ch_kk p _
    generalize p.kk x.1 = k₀ at h0
    have h1 : Ch p (γ * x).1 k₀ := isCompactComponent_mul_left p h0 (hΓ γ hγ)
    rw [pull_eq_of_isCompactComponent p hD c h1 t, pull_eq_of_isCompactComponent p hD c h0 t]
    congr 1
    have := hc.inv γ hγ (x.1 * k₀⁻¹ * S.ex p.A0 t * k₀, x.2)
    rw [← this]
    congr 1
    ext
    · simp [mul_assoc]
    · simp
  lev := by
    intro u x
    have h0 : Ch p x.1 (p.kk x.1) := ch_kk p _
    generalize p.kk x.1 = k₀ at h0
    rw [pull_eq_of_isCompactComponent p hD c (x := (x.1, x.2 * u)) h0 t, pull_eq_of_isCompactComponent p hD c h0 t, ← Matrix.mulVec_smul]
    congr 1
    exact hc.lev u (x.1 * k₀⁻¹ * S.ex p.A0 t * k₀, x.2)

theorem contr_Lam (g : Matrix ι ι ℝ) (v : ι → ℝ) : contr v * complexify₂ (Lam g) = complexify₂ (Lam g) * contr (gᵀ *ᵥ v) := by
  have hm : complexify₂ (Lam g) = Lam (g.map Complex.ofReal) := Lam_map Complex.ofRealHom g
  have hj : ∀ j, (eps ℂ j)ᵀ * Lam (g.map Complex.ofReal) =
      Lam (g.map Complex.ofReal) * ∑ i, (g j i : ℂ) • (eps ℂ i)ᵀ := fun j => by
    have := congrArg Matrix.transpose (Lam_eps (g.map Complex.ofReal)ᵀ j)
    simp only [Matrix.transpose_mul, ← Lam_transpose, Matrix.transpose_transpose, Matrix.transpose_sum,
      Matrix.transpose_smul, Matrix.transpose_apply, Matrix.map_apply] at this
    exact this
  rw [hm]
  simp only [contr, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, hj, mul_smul_comm, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.smul_sum, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, mul_comm]

theorem contr_eqv (p : ParabolicData S) (hΓ : ∀ γ ∈ Γ, γ.1 ∈ p.P) {c : Frm G Gf ι} (hc : IsEquivariantForm₃ S Γ L c) :
    IsEquivariantForm₃ S Γ L (fun z => contr (p.xi z.1) *ᵥ c z) where
  eqK := by
    intro k hk x
    simp only
    have e := contr_Lam (S.adp k) (p.xi x.1)
    rw [xi_mul p x.1 hk, Matrix.mulVec_mulVec, ← e, ← Matrix.mulVec_mulVec, hc.eqK k hk x]
  inv := by
    intro γ hγ x
    try simp only
    rw [hc.inv γ hγ x, Prod.fst_mul, xi_left p x.1 (hΓ γ hγ)]
  lev := by
    intro u x
    try simp only
    rw [hc.lev u x, Matrix.mulVec_smul]

end FlowLocalSections
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology ContDiff
open Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FlowLocalSections
open FlowProjection Matrix
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
  [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  {S : Sym G A ι κ} {Gf : Type}
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf]

theorem local_data (p : ParabolicData S) (x₀ : G) : ∃ (k : G → G) (M : G → Matrix ι ι ℝ), Continuous k ∧
    (∀ i j, IsLocallySmoothRestriction S.toLG fun x => M x i j) ∧ ∀ᶠ x in 𝓝 x₀, Ch p x (k x) ∧ S.adp (k x) = M x := by
  obtain ⟨k, h1, h2, ev⟩ := sec p x₀
  refine ⟨k, fun x => Matrix.of fun i j => proj S (S.r (k x) * (S.Y j).1 * S.r (k x)⁻¹) i,
    S.emb.isInducing.continuous_iff.2 h1.cont, fun i j => ?_, ?_⟩
  · have h : IsLocallySmoothRestriction S.toLG fun x => proj S (S.r (k x) * (S.Y j).1 * S.r (k x)⁻¹) :=
      ((h1.mul (smooth_const_lieGroup _)).mul h2).comp (proj S).contDiff
    exact h.app i
  · filter_upwards [ev] with x hx
    refine ⟨hx, ?_⟩
    ext i j
    exact adp_apply_eq_proj_conj hx.1 i j

theorem smooth_xi (p : ParabolicData S) : IsLocallySmoothRestriction S.toLG p.xi := fun x₀ => by
  obtain ⟨k, M, hk, hM, ev⟩ := local_data p x₀
  have h : IsLocallySmoothRestriction S.toLG fun x => (M x)ᵀ *ᵥ p.a := IsLocallySmoothRestriction.pi fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact IsLocallySmoothRestriction.sum _ fun j => (hM j i).mul (smooth_const_lieGroup (p.a j))
  obtain ⟨F, h1, h2⟩ := h x₀
  refine ⟨F, h1, ?_⟩
  filter_upwards [h2, ev] with y a b
  rw [xi_eq_of_isCompactComponent p b.1, b.2, a]

theorem flow_cont (p : ParabolicData S) : Continuous (fun z : ℝ × G × Gf => p.flow z.1 z.2) :=
  continuous_iff_continuousAt.2 fun z₀ => by
    obtain ⟨k, M, hk, hM, ev⟩ := local_data p z₀.2.1
    have c1 : Continuous fun z : ℝ × G × Gf => z.2.1 := by fun_prop
    have c2 := hk.comp c1
    have c3 := (S.toLG.ex_cont p.A0).comp (continuous_fst (X := ℝ) (Y := G × Gf))
    have c : Continuous fun z : ℝ × G × Gf => (z.2.1 * (k z.2.1)⁻¹ * S.ex p.A0 z.1 * k z.2.1, z.2.2) :=
      (((c1.mul c2.inv).mul c3).mul c2).prodMk (by fun_prop)
    refine c.continuousAt.congr ?_
    filter_upwards [c1.continuousAt.eventually ev] with z hz
    exact (flow_eq_of_isCompactComponent p hz.1 z.1 z.2.2).symm

theorem cont_cl : Continuous fun a : Matrix ι ι ℝ => complexify₂ (Lam a) :=
  continuous_matrix fun P Q => Complex.continuous_ofReal.comp (contDiff_Lam P Q).continuous

theorem pull_cont (p : ParabolicData S) {D : ℝ → Matrix ι ι ℝ} (hD : p.IsAdjointFlowMatrix D) (hDc : Continuous D) (c : Frm G Gf ι) (y : Gf)
    (hc : Continuous fun x => c (x, y)) : Continuous fun z : ℝ × G => p.pull D z.1 c (z.2, y) :=
  continuous_iff_continuousAt.2 fun z₀ => by
    obtain ⟨k, M, hk, hM, ev⟩ := local_data p z₀.2
    have cM : Continuous M := continuous_matrix fun i j => (hM i j).cont
    have c1 : Continuous fun z : ℝ × G => z.2 := continuous_snd
    have c2 := hk.comp c1
    have c3 := (S.toLG.ex_cont p.A0).comp (continuous_fst (X := ℝ) (Y := G))
    have c4 := cM.comp c1
    have c5 := hDc.comp (continuous_fst (X := ℝ) (Y := G))
    have hcc : Continuous fun z : ℝ × G => complexify₂ (Lam ((M z.2)ᵀ * (D z.1)ᵀ * M z.2)) *ᵥ
        c (z.2 * (k z.2)⁻¹ * S.ex p.A0 z.1 * k z.2, y) :=
      (cont_cl.comp ((c4.matrix_transpose.matrix_mul c5.matrix_transpose).matrix_mul c4)).matrix_mulVec
        (hc.comp (((c1.mul c2.inv).mul c3).mul c2))
    refine hcc.continuousAt.congr ?_
    filter_upwards [c1.continuousAt.eventually ev] with z hz
    rw [pull_eq_of_isCompactComponent p hD c (x := (z.2, y)) hz.1 z.1, hz.2]

theorem contr_cont {v : G → ι → ℝ} (hv : Continuous v) : Continuous fun x => contr (v x) :=
  continuous_finsetSum _ fun i _ => (Complex.continuous_ofReal.comp ((continuous_apply i).comp hv)).smul continuous_const

variable {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf}

theorem contr_form (p : ParabolicData S) (hΓ : ∀ γ ∈ Γ, γ.1 ∈ p.P) {c : Frm G Gf ι} (hc : IsContinuousForm S Γ L c) :
    IsContinuousForm S Γ L (fun z => contr (p.xi z.1) *ᵥ c z) :=
  ⟨contr_eqv p hΓ hc.1, fun y => (contr_cont (smooth_xi p).cont).matrix_mulVec (hc.2 y)⟩

theorem pull_form (p : ParabolicData S) {D : ℝ → Matrix ι ι ℝ} (hD : p.IsAdjointFlowMatrix D) (hDc : Continuous D) (hΓ : ∀ γ ∈ Γ, γ.1 ∈ p.P)
    {c : Frm G Gf ι} (hc : IsContinuousForm S Γ L c) (t : ℝ) : IsContinuousForm S Γ L (p.pull D t c) :=
  ⟨pull_eqv p hD hΓ hc.1 t, fun y => by
    have h1 := pull_cont p hD hDc c y (hc.2 y)
    have h2 : Continuous fun x : G => ((t, x) : ℝ × G) := continuous_const.prodMk continuous_id
    have h3 := h1.comp h2
    exact h3⟩

theorem int_form (p : ParabolicData S) {D : ℝ → Matrix ι ι ℝ} (hD : p.IsAdjointFlowMatrix D) (hDc : Continuous D) (hΓ : ∀ γ ∈ Γ, γ.1 ∈ p.P)
    {c : Frm G Gf ι} (hc : IsContinuousForm S Γ L c) (R : ℝ) : IsContinuousForm S Γ L (fun x => ∫ t in (0 : ℝ)..R, p.pull D t c x) := by
  have he := fun t => pull_eqv p hD hΓ hc.1 t
  have hcont := fun y => pull_cont p hD hDc c y (hc.2 y)
  have hi : ∀ x : G × Gf, IntervalIntegrable (fun t => p.pull D t c x) MeasureTheory.volume 0 R := fun x =>
    ((hcont x.2).comp (continuous_id.prodMk (continuous_const (y := x.1)))).intervalIntegrable 0 R
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro k hk x
    let T : (Finset ι → ℂ) →L[ℂ] (Finset ι → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin (complexify₂ (Lam (S.adp k))))
    have h := T.intervalIntegral_comp_comm (hi (x.1 * k, x.2))
    refine h.symm.trans (intervalIntegral.integral_congr fun t _ => (he t).eqK k hk x)
  · intro γ hγ x
    have h : ∀ t, p.pull D t c (γ * x) = p.pull D t c x := fun t => (he t).inv γ hγ x
    simp only [h]
  · intro u x
    have h : ∀ t, p.pull D t c (x.1, x.2 * u) = (L.χ u : ℂ) • p.pull D t c x := fun t => (he t).lev u x
    simp only [h]
    exact intervalIntegral.integral_smul _ _
  · intro y
    have h2 : Continuous fun q : G × ℝ => ((q.2, q.1) : ℝ × G) := continuous_swap
    have h3 := (hcont y).comp h2
    have h4 : Continuous (Function.uncurry fun (x : G) (t : ℝ) => p.pull D t c (x, y)) := h3
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h4 0 R

end FlowLocalSections
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
open FlowLocalSections in
theorem flowTop_holds : FlowTop := by
  intro G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hGf p D hD hDc
  refine ⟨smooth_xi p, flow_cont p, fun Γ L hΓ c hc => ?_⟩
  have hc' := contr_form p hΓ hc
  exact ⟨fun y => pull_cont p hD hDc c y (hc.2 y),
    fun t => ⟨pull_form p hD hDc hΓ hc t, int_form p hD hDc hΓ hc' t⟩, hc'⟩
end LocallySymmetricDeRham
end
end
section
open Matrix Filter Topology MeasureTheory
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FlowPullbackHomotopy
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
  [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf]
  {S : Sym G A ι κ} {D : ℝ → Matrix ι ι ℝ} {c : Frm G Gf ι} {α : RealCoordinateSpace ι → ComplexExteriorVector ι} {y' : Gf}
theorem smooth_flowPullbackForm_slice (p : ParabolicData S) (hα : SmU S.U α) (t : ℝ) : SmU S.U fun y => FlowPullbackForm (psi p) α (t, y) := fun y hy => by
  have := ContDiffAt.comp (g := FlowPullbackForm (psi p) α) (f := fun y => (t, y)) y
    (contDiffAt_pullbackForm ((fl p).sm t y hy) (hα _ ((fl p).mem t y hy))) (contDiffAt_const.prodMk contDiffAt_id)
  exact this
theorem L_d (hα : SmU S.U α) (hc : ∀ x, c (x, y') = opL (S.N x) (α (S.pt x))) (x : G) :
    dExt S c (x, y') = opL (S.N x) (dfl α (S.pt x)) := chart_d (cy := fun x => c (x, y')) hα hc x
theorem L_pull (p : ParabolicData S) (hD : p.IsAdjointFlowMatrix D) (hc : ∀ x, c (x, y') = opL (S.N x) (α (S.pt x))) (t : ℝ) (x : G) :
    p.pull D t c (x, y') = opL (S.N x) (FlowPullbackForm (psi p) α (t, S.pt x)) :=
  chart_pull (cy := fun x => c (x, y')) p hD hc t x
theorem pull_contraction_eq_homotopyIntegrand (p : ParabolicData S) (hD : p.IsAdjointFlowMatrix D) (hc : ∀ x, c (x, y') = opL (S.N x) (α (S.pt x))) (t : ℝ) (x : G) :
    p.pull D t (fun z => contr (p.xi z.1) *ᵥ c z) (x, y') = opL (S.N x) (HomotopyIntegrand₂ (psi p) α (t, S.pt x)) := by
  rw [HT_eq_pullbackForm_ctr p t (S.pt_mem x)]
  exact chart_pull (cy := fun x => contr (p.xi x) *ᵥ c (x, y')) p hD
    (fun x => chart_contr (cy := fun x => c (x, y')) p hc x) t x
theorem L_h (p : ParabolicData S) (hD : p.IsAdjointFlowMatrix D) (hα : SmU S.U α) (hc : ∀ x, c (x, y') = opL (S.N x) (α (S.pt x))) (R : ℝ) (x : G) :
    p.htpy D R c (x, y') = opL (S.N x) (∫ t in (0 : ℝ)..R, HomotopyIntegrand₂ (psi p) α (t, S.pt x)) := by
  have e : ∀ t, p.pull D t (fun z => contr (p.xi z.1) *ᵥ c z) (x, y') = opL (S.N x) (HomotopyIntegrand₂ (psi p) α (t, S.pt x)) :=
    fun t => pull_contraction_eq_homotopyIntegrand p hD hc t x
  have cH : Continuous fun t => HomotopyIntegrand₂ (psi p) α (t, S.pt x) := cF fun t =>
    contDiffAt_homotopyIntegrand ((fl p).sm t _ (S.pt_mem x)) (hα _ ((fl p).mem t _ (S.pt_mem x)))
  simp only [ParabolicData.htpy, e]
  exact (opL (S.N x)).intervalIntegral_comp_comm (cH.intervalIntegrable _ _)
theorem core (p : ParabolicData S) (hD : p.IsAdjointFlowMatrix D) (hD0 : D 0 = 1) (hs : IsSmoothForm₂ S c)
    (hk : ∀ k ∈ S.K, ∀ x : G × Gf, complexify₂ (Lam (S.adp k)) *ᵥ c (x.1 * k, x.2) = c x) (t : ℝ) :
    IsSmoothForm₂ S (p.pull D t c) ∧ IsSmoothForm₂ S (p.htpy D t c) ∧ dExt S (p.pull D t c) = p.pull D t (dExt S c) ∧
      dExt S (p.htpy D t c) + p.htpy D t (dExt S c) = p.pull D t c - c := by
  have ch : ∀ y', ∃ α, SmU S.U α ∧ ∀ x, c (x, y') = opL (S.N x) (α (S.pt x)) := fun y' =>
    exists_chart (cy := fun x => c (x, y')) (hs y') (fun k hk' x => hk k hk' (x, y'))
  choose α hα hc using ch
  have hdc : ∀ y' x, dExt S c (x, y') = opL (S.N x) (dfl (α y') (S.pt x)) := fun y' x => L_d (hα y') (hc y') x
  have hI : ∀ y', SmU S.U fun y => ∫ s in (0 : ℝ)..t, HomotopyIntegrand₂ (psi p) (α y') (s, y) := fun y' y hy =>
    (ht_int (fl p) (hα y') t hy).1
  have eP : ∀ y', (fun x => p.pull D t c (x, y')) = fun x => opL (S.N x) (FlowPullbackForm (psi p) (α y') (t, S.pt x)) :=
    fun y' => funext fun x => L_pull p hD (hc y') t x
  have eH : ∀ y', (fun x => p.htpy D t c (x, y')) =
      fun x => opL (S.N x) (∫ s in (0 : ℝ)..t, HomotopyIntegrand₂ (psi p) (α y') (s, S.pt x)) :=
    fun y' => funext fun x => L_h p hD (hα y') (hc y') t x
  refine ⟨fun y' => ?_, fun y' => ?_, ?_, ?_⟩
  · rw [eP y']; exact smooth_opL_N (β := fun y => FlowPullbackForm (psi p) (α y') (t, y)) (smooth_flowPullbackForm_slice p (hα y') t)
  · rw [eH y']; exact smooth_opL_N (β := fun y => ∫ s in (0 : ℝ)..t, HomotopyIntegrand₂ (psi p) (α y') (s, y)) (hI y')
  · funext ⟨x, y'⟩
    have h1 := chart_d (cy := fun x => p.pull D t c (x, y')) (α := fun y => FlowPullbackForm (psi p) (α y') (t, y))
      (smooth_flowPullbackForm_slice p (hα y') t) (fun x => L_pull p hD (hc y') t x) x
    refine Eq.trans h1 ?_
    rw [exteriorDeriv_flowPullbackForm (fl p) (hα y') (S.pt_mem x)]
    exact (L_pull p hD (hdc y') t x).symm
  · funext ⟨x, y'⟩
    have h1 := chart_d (cy := fun x => p.htpy D t c (x, y')) (α := fun y => ∫ s in (0 : ℝ)..t, HomotopyIntegrand₂ (psi p) (α y') (s, y))
      (hI y') (fun x => L_h p hD (hα y') (hc y') t x) x
    have h2 := L_h p hD (smooth_dfl (hα y')) (hdc y') t x
    have h3 := (ht_int (fl p) (hα y') t (S.pt_mem x)).2
    have h4 := L_pull p hD (hc y') t x
    change dExt S (p.htpy D t c) (x, y') + p.htpy D t (dExt S c) (x, y') = p.pull D t c (x, y') - c (x, y')
    have h5 : dExt S (p.htpy D t c) (x, y') = _ := h1
    rw [h5, h2, ← map_add, h3, map_sub, pullbackForm_flow_zero p hD hD0 (S.pt_mem x), h4, hc y' x]
end FlowPullbackHomotopy
theorem flowCartanHomotopy_holds (hT : FlowTop) : FlowCartanHomotopy := by
  intro G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hL p D hD hDc hD0 hDa Γ L hΓ c t hF
  have top' := ((hT G A ι κ Gf S hL p D hD hDc).2.2 Γ L hΓ c ⟨hF.1, fun y => (hF.2 y).cont⟩).2.1 t
  obtain ⟨a, b, e, f⟩ := FlowPullbackHomotopy.core p hD hD0 hF.2 hF.1.eqK t
  exact ⟨⟨top'.1.1, a⟩, ⟨top'.2.1, b⟩, e, f⟩
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate ContDiff Matrix.Norms.Operator Pointwise
open MeasureTheory Filter Set
open LocalHarmonicAnalysis UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace SmoothingOperatorForms
section
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] {S : Sym G A ι κ} {g : Glob G Gf}
  {L : ArithmeticGroupCohomology.Level ℂ Gf} {c c' : Frm G Gf ι}
theorem pin_sym {a a' : G × Gf → ℂ} (ia : IsLatticeInvariant g a) (ia' : IsLatticeInvariant g a') (z : G) :
    pin g (rightTranslateFst z a) a' = conj (pin g (rightTranslateFst z⁻¹ a') a) := by
  rw [pin_conj, ← pin_tr (ia.rightTranslate_latticeInvariant z) ia' z⁻¹]
  congr 1
  funext p
  simp [rightTranslateFst]
theorem smooth_pairingMatrix_entry (h : DifferentiablePairingData S g L c c') (hcp : HasCompactSupportMod (latticeImage g) c ∨ HasCompactSupportMod (latticeImage g) c') (Q P) :
    IsLocallySmoothRestriction S.toLG fun z => bq g c c' z Q P := by
  obtain ⟨J, oJ, hJ⟩ := ol (S := S) (Γ := latticeImage g) h.hL
  rcases hcp with ⟨Q0, cQ, hQ⟩ | ⟨Q0, cQ, hQ⟩
  · have s := smooth_pairingIntegral_translate (S := S) (g := g) (h.i2 P) (h.i1 Q) (h.c2 P) (h.c1 Q) (h.s2 P) oJ
      (fun x y u hu => congrFun (hJ c' h.f2.1 x y u hu) P) cQ
      (fun p hp => hQ p fun e => hp (by simp [ent, e]))
    have s2 := s.inv.comp (f := fun w : ℂ => conj w) Complex.conjCLE.contDiff
    have e : (fun z => bq g c c' z Q P) = fun z => conj (pin g (rightTranslateFst z⁻¹ (ent c' P)) (ent c Q)) :=
      funext fun z => pin_sym (h.i1 Q) (h.i2 P) z
    rw [e]; exact s2
  · exact smooth_pairingIntegral_translate (S := S) (g := g) (h.i1 Q) (h.i2 P) (h.c1 Q) (h.c2 P) (h.s1 Q) oJ
      (fun x y u hu => congrFun (hJ c h.f1.1 x y u hu) Q) cQ
      (fun p hp => hQ p fun e => hp (by simp [ent, e]))
theorem trace_pairingMatrix_one (h : DifferentiablePairingData S g L c c') : (bq g c c' 1).trace = formInnerProduct₂ g c c' := by
  have r1 : ∀ {V : Type} (f : G × Gf → V), rightTranslateFst 1 f = f := fun f => by funext p; simp [rightTranslateFst]
  simp only [Matrix.trace, Matrix.diag, bq, Matrix.of_apply, r1]
  simp only [formInnerProduct₂, pin]
  rw [← integral_finsetSum _ fun P _ => pairingIntegrable_of_dominated (g := g) (h.c1 P) (h.c2 P) (h.d0.ent P P)]
  rfl
theorem pairingMatrix_closed_of_dExt_eq_zero (h : DifferentiablePairingData S g L c c') (e : dExt S c = 0) (x : G) :
    ∑ i, eps ℂ i * (Matrix.of fun P Q => deriv (fun t => bq g c c' (x * S.ex (S.Y i) t) P Q) 0) = 0 := by
  ext Q P
  have := h.clL e x Q P
  rw [Fintype.sum_prod_type] at this
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun R _ => ?_
  congr 1
  exact (h.bR (S.Y i) x R P).deriv
theorem pairingMatrix_coclosed_of_dCod_eq_zero (h : DifferentiablePairingData S g L c c') (e : dCod S c' = 0) (x : G) :
    ∑ i, (Matrix.of fun P Q => deriv (fun t => bq g c c' (S.ex (S.Y i) t * x) P Q) 0) * eps ℂ i = 0 := by
  ext Q P
  have := h.clR e x Q P
  rw [Fintype.sum_prod_type] at this
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
  have d : ∀ i R, deriv (fun t => bq g c c' (S.ex (S.Y i) t * x) Q R) 0 =
      -pin g (rightTranslateFst x (ent c Q)) (ent (dRight S (S.Y i) c') R) := fun i R => (h.bL (S.Y i) x Q R).deriv
  simp only [d, neg_mul, Finset.sum_neg_distrib]
  rw [neg_eq_zero, ← this]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun R _ => mul_comm _ _
end
end SmoothingOperatorForms
open SmoothingOperatorForms in
theorem smoothingOperatorProperties_holds : SmoothingOperatorProperties := by
  intro hEP G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S lgf μ _
  refine ⟨fun Φ h Γ L => ⟨fun c hc => ⟨form_smoothingOperator h hc, fun k hk => smoo_phiModuleDegree h hc.2 hk, smoothingOperator_compactSupport h.cs', fun hf => dExt_smoothingOperator h hf.2,
    fun c' s hc' => smoothingOperator_smul_add h.eulerPoincareKernel_smooth.cont h.cs' hc.2 hc'.2 s⟩, norm_smoothingOperator_le h⟩, ?_, ?_⟩
  · intro Φ h g L e hL γ c' f0 bγ f2 bc bd hd
    subst e
    obtain ⟨Bγ, hB⟩ := bγ
    have B0 : 0 ≤ Bγ := (norm_nonneg _).trans (hB (1, 1))
    have bs : ∀ {Ψ : G → RealExteriorMatrix ι}, Continuous Ψ → HasCompactSupport Ψ → IsBoundedForm₂ (smoothingOperator g.μG Ψ γ) := fun c1 c2 => by
      obtain ⟨C, -, b⟩ := exists_norm_smoothing_le (μ := g.μG) (Gf := Gf) c1 c2
      exact ⟨C * Bγ, fun x => b γ x Bγ (fun q _ => hB _) B0⟩
    have b1 : IsBoundedForm₂ (smoothingOperator g.μG Φ γ) := bs h.eulerPoincareKernel_smooth.cont h.cs'
    have b2 : ∀ Z, IsBoundedForm₂ (dRight S Z (smoothingOperator g.μG Φ γ)) := fun Z => by
      obtain ⟨C, hC⟩ := bs (h.eulerPoincareKernel_smooth.dL Z).cont (cs_L h.cs' Z)
      exact ⟨C, fun x => by rw [dRight_smoothingOperator h.eulerPoincareKernel_smooth h.cs' f0.2, norm_neg]; exact hC x⟩
    exact DifferentiablePairingData.formInnerProduct_dExt_eq_zero (g := g) (L := L) ⟨hL, form_smoothingOperator h f0, f2, dominated_of_isBoundedForm₂ b1 bc, fun Z => dominated_of_isBoundedForm₂ (b2 Z) bc, fun Z => dominated_of_isBoundedForm₂ b1 (bd Z)⟩ hd
  · obtain ⟨V, oV, kV, hV⟩ := hEP G A ι κ S μ inferInstance inferInstance
    refine ⟨V, oV, kV, fun Φ h hs g L e hL c c' f1 f2 dc dd hcp => ?_⟩
    subst e
    have k1 := continuous_of_form₂ hL f1
    have k2 := continuous_of_form₂ hL f2
    have P : DifferentiablePairingData S g L c c' := ⟨hL, f1, f2, dominated_of_compactSupport₂ k1 k2 f1.1.inv f2.1.inv hcp,
      fun Z => dominated_of_compactSupport₂ (continuous_dRight_of_form hL f1 Z) k2 (isLatticeInvariant_dRight f1.1.inv Z) f2.1.inv (hcp.imp (fun a => cpt_d a Z) id),
      fun Z => dominated_of_compactSupport₂ k1 (continuous_dRight_of_form hL f2 Z) f1.1.inv (isLatticeInvariant_dRight f2.1.inv Z) (hcp.imp id fun a => cpt_d a Z)⟩
    rw [fubini_inner_smoothing_eq_integral_trace P h, hV Φ h hs (bq g c c') (fun Q R x => smooth_pairingMatrix_entry P hcp Q R x)
      (fun k hk x => ⟨pairingMatrix_mul_left P hk x, pairingMatrix_mul_right P hk x⟩) (pairingMatrix_closed_of_dExt_eq_zero P dc) (pairingMatrix_coclosed_of_dCod_eq_zero P dd), trace_pairingMatrix_one P]
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CuspHeightOrbitBound
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  {μ : Measure G} [IsTwoSidedHaarMeasure μ] {Φ : G → Matrix (Finset ι) (Finset ι) ℝ}

def cut (μ : Measure G) (Φ : G → Matrix (Finset ι) (Finset ι) ℝ) (b : G × Gf → ℝ) (T : ℝ) (x : G × Gf) : ℝ :=
  ∫ z, Φ z ∅ ∅ * (if T < b (x.1 * z, x.2) then 1 else 0) ∂μ

theorem cut_cont (hΦ : EulerPoincareKernel S μ Φ) {b : G × Gf → ℝ} (hb : ∀ y, Measurable fun x => b (x, y)) (T : ℝ) (y : Gf) :
    Continuous fun x => cut μ Φ b T (x, y) := by
  unfold cut
  exact conv_cont μ (fun z => Φ z ∅ ∅) (hΦ.cont ∅ ∅) (hΦ.cs ∅ ∅) (fun w => if T < b (w, y) then 1 else 0)
    (Measurable.ite (measurableSet_lt measurable_const (hb y)) measurable_const measurable_const) 1
    (fun w => by split_ifs <;> simp)

theorem phi_left (hΦ : EulerPoincareKernel S μ Φ) {k : G} (hk : k ∈ S.K) (z : G) : Φ (k * z) ∅ ∅ = Φ z ∅ ∅ := by
  rw [hΦ.eqL k hk z, Matrix.mul_apply, Finset.sum_eq_single ∅]
  · rw [Lam_empty, one_mul]
  · intro Q _ hQ
    rw [hΦ.deg z Q ∅ (by simpa [Finset.card_eq_zero] using hQ), mul_zero]
  · simp

theorem cut_K (hΦ : EulerPoincareKernel S μ Φ) (b : G × Gf → ℝ) (T : ℝ) {k : G} (hk : k ∈ S.K) (x : G × Gf) :
    cut μ Φ b T (x.1 * k, x.2) = cut μ Φ b T x := by
  unfold cut
  have e := integral_mul_left_eq_self (μ := μ)
    (fun w => Φ (k⁻¹ * w) ∅ ∅ * (if T < b (x.1 * w, x.2) then 1 else 0)) k
  simp only [inv_mul_cancel_left] at e
  simp only [mul_assoc] at e ⊢
  rw [e]
  congr 1; funext w
  rw [phi_left hΦ (S.K.inv_mem hk)]

theorem cut_left (b : G × Gf → ℝ) (T : ℝ) (γ : G × Gf) (hb : ∀ w, b (γ * w) = b w) (x : G × Gf) :
    cut μ Φ b T (γ * x) = cut μ Φ b T x := by
  unfold cut
  congr 1; funext z
  have e : ((γ * x).1 * z, (γ * x).2) = γ * (x.1 * z, x.2) := by ext <;> simp [mul_assoc]
  rw [e, hb]

theorem cut_lev (b : G × Gf → ℝ) (T : ℝ) (u : Gf) (hb : ∀ w : G × Gf, b (w.1, w.2 * u) = b w) (x : G × Gf) :
    cut μ Φ b T (x.1, x.2 * u) = cut μ Φ b T x := by
  unfold cut
  congr 1; funext z
  have := hb (x.1 * z, x.2)
  simp only at this
  rw [this]

theorem cut_one (hΦ : EulerPoincareKernel S μ Φ) (b : G × Gf → ℝ) (T : ℝ) (x : G × Gf)
    (h : ∀ z ∈ tsupport (fun z => Φ z ∅ ∅), T < b (x.1 * z, x.2)) : cut μ Φ b T x = 1 := by
  unfold cut
  refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans hΦ.one
  by_cases hz : z ∈ tsupport (fun z => Φ z ∅ ∅)
  · show Φ z ∅ ∅ * (if T < b (x.1 * z, x.2) then 1 else 0) = Φ z ∅ ∅
    rw [if_pos (h z hz), mul_one]
  · have : Φ z ∅ ∅ = 0 := image_eq_zero_of_notMem_tsupport (f := fun z => Φ z ∅ ∅) hz
    show Φ z ∅ ∅ * (if T < b (x.1 * z, x.2) then 1 else 0) = Φ z ∅ ∅
    rw [this, zero_mul]

theorem cut_zero (b : G × Gf → ℝ) (T : ℝ) (x : G × Gf)
    (h : ∀ z ∈ tsupport (fun z => Φ z ∅ ∅), ¬ T < b (x.1 * z, x.2)) : cut μ Φ b T x = 0 := by
  unfold cut
  refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans (integral_zero G ℝ)
  by_cases hz : z ∈ tsupport (fun z => Φ z ∅ ∅)
  · show Φ z ∅ ∅ * (if T < b (x.1 * z, x.2) then 1 else 0) = (0 : G → ℝ) z
    rw [if_neg (h z hz), mul_zero]; rfl
  · have : Φ z ∅ ∅ = 0 := image_eq_zero_of_notMem_tsupport (f := fun z => Φ z ∅ ∅) hz
    show Φ z ∅ ∅ * (if T < b (x.1 * z, x.2) then 1 else 0) = (0 : G → ℝ) z
    rw [this, zero_mul]; rfl

theorem cut_bd (hΦ : EulerPoincareKernel S μ Φ) (b : G × Gf → ℝ) (T : ℝ) : ∃ M, ∀ x, |cut μ Φ b T x| ≤ M := by
  refine ⟨∫ z, ‖Φ z ∅ ∅‖ ∂μ, fun x => ?_⟩
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hΦ.cont ∅ ∅).integrable_of_hasCompactSupport (hΦ.cs ∅ ∅)).norm
    (ae_of_all _ fun z => ?_)
  rw [norm_mul]
  split_ifs <;> simp

end CuspHeightOrbitBound
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CuspHeightOrbitBound
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  {Γ : Subgroup (G × Gf)} {Kf : Subgroup Gf} {m : ℕ} {L : ArithmeticGroupCohomology.Level ℂ Gf}

theorem smoothingOperator_congr (μ : Measure G) (Φ : G → Matrix (Finset ι) (Finset ι) ℝ) {c c' : Frm G Gf ι} (x : G × Gf)
    (h : ∀ z, Φ z ≠ 0 → c (x.1 * z, x.2) = c' (x.1 * z, x.2)) : smoothingOperator μ Φ c x = smoothingOperator μ Φ c' x := by
  unfold smoothingOperator
  congr 1; funext z
  by_cases hz : Φ z = 0
  · simp [hz]
  · rw [h z hz]

theorem dExt_congr {c c' : Frm G Gf ι} (x : G × Gf) (h : ∀ᶠ g in 𝓝 x.1, c (g, x.2) = c' (g, x.2)) :
    dExt S c x = dExt S c' x := by
  unfold dExt dRight
  congr 1; funext i; congr 1
  apply Filter.EventuallyEq.deriv_eq
  have := ((continuous_const_mul x.1).comp (S.ex_cont (S.Y i))).tendsto 0
  simp only [Function.comp_def, S.ex_zero, mul_one] at this
  exact this.eventually h

theorem dsmoo_congr (μ : Measure G) (Φ : G → Matrix (Finset ι) (Finset ι) ℝ) {c c' : Frm G Gf ι} (x : G × Gf)
    (h : ∀ᶠ g in 𝓝 x.1, ∀ z, Φ z ≠ 0 → c (g * z, x.2) = c' (g * z, x.2)) :
    dExt S (smoothingOperator μ Φ c) x = dExt S (smoothingOperator μ Φ c') x :=
  dExt_congr x (h.mono fun g hg => smoothingOperator_congr μ Φ (g, x.2) hg)

theorem phi_supp (Φ : G → Matrix (Finset ι) (Finset ι) ℝ) (hcs : ∀ P Q, HasCompactSupport fun x => Φ x P Q) :
    ∃ Ks : Set G, IsCompact Ks ∧ (∀ z, Φ z ≠ 0 → z ∈ Ks) ∧ tsupport (fun z => Φ z ∅ ∅) ⊆ Ks := by
  refine ⟨⋃ P, ⋃ Q, tsupport fun z => Φ z P Q, isCompact_iUnion fun P => isCompact_iUnion fun Q => hcs P Q, ?_, ?_⟩
  · intro z hz
    by_contra h
    apply hz
    ext P Q
    simp only [Set.mem_iUnion, not_exists] at h
    simpa using image_eq_zero_of_notMem_tsupport (f := fun z => Φ z P Q) (h P Q)
  · intro z hz
    exact Set.mem_iUnion.2 ⟨∅, Set.mem_iUnion.2 ⟨∅, hz⟩⟩

theorem zero_ext_of (C : Cusps S Γ Kf m) (j : Fin m) (T : ℝ) : ext Γ (C.b j) T (0 : Frm G Gf ι) = 0 := by
  funext x; simp only [ext]; split_ifs <;> rfl

theorem dec_mono {B ε ε' b v : ℝ} (hv : 0 ≤ v) (hB : v ≤ B) (h : v ≤ B * Real.exp (-ε * b)) (hε : 0 < ε')
    (hε' : ε' ≤ ε) : v ≤ B * Real.exp (-ε' * b) := by
  have hB0 : 0 ≤ B := hv.trans hB
  rcases le_total b 0 with hb | hb
  · have : 1 ≤ Real.exp (-ε' * b) := Real.one_le_exp (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left this hB0]
  · have : Real.exp (-ε * b) ≤ Real.exp (-ε' * b) := Real.exp_le_exp.2 (by nlinarith)
    exact h.trans (mul_le_mul_of_nonneg_left this hB0)

end CuspHeightOrbitBound
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CuspHeightOrbitBound
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  {Γ : Subgroup (G × Gf)} {Kf : Subgroup Gf} {m : ℕ} {L : ArithmeticGroupCohomology.Level ℂ Gf}
  {μ : Measure G} [IsTwoSidedHaarMeasure μ] {Φ : G → Matrix (Finset ι) (Finset ι) ℝ}

theorem form0_cutoff_smul (hΦ : EulerPoincareKernel S μ Φ) (C : Cusps S Γ Kf m) (hK : L.K ≤ Kf) (j : Fin m) (T₂ : ℝ)
    {η₀ : Frm G Gf ι} (h : IsContinuousForm S (sub0 Γ (C.par j).P) L η₀) :
    IsContinuousForm S (sub0 Γ (C.par j).P) L (fun x => ((cut μ Φ (C.b j) T₂ x : ℝ) : ℂ) • η₀ x) := by
  refine ⟨⟨fun k hk x => ?_, fun γ hγ x => ?_, fun u x => ?_⟩, fun y => ?_⟩
  · rw [cut_K hΦ _ _ hk, Matrix.mulVec_smul, h.1.eqK k hk x]
  · rw [cut_left _ _ γ (fun w => C.inv j γ hγ.1 hγ.2 w), h.1.inv γ hγ x]
  · rw [cut_lev _ _ (u : Gf) (fun w => by simpa using C.right j 1 S.K.one_mem u (hK u.2) w), h.1.lev u x, smul_comm]
  · exact (Complex.continuous_ofReal.comp (cut_cont hΦ (C.meas j) T₂ y)).smul (h.2 y)

theorem norm_le_and_norm_le_exp_decay (C : Cusps S Γ Kf m) {Q : Set G} {Cq Cl B0 ε0 : ℝ}
    (hCl : ∀ j (w : G × Gf) q, q ∈ Q → C.b j w - Cl ≤ C.b j (w.1 * q, w.2)) (hCl0 : 0 ≤ Cl) (hε0 : 0 < ε0)
    {c : Frm G Gf ι} (F : Frm G Gf ι → Frm G Gf ι)
    (hbd : ∀ x B, (∀ q ∈ Q, ‖c (x.1 * q, x.2)‖ ≤ B) → ‖F c x‖ ≤ Cq * B)
    (hc : ∀ w, ‖c w‖ ≤ B0 ∧ ∀ j, ‖c w‖ ≤ B0 * Real.exp (-ε0 * C.b j w)) (x : G × Gf) :
    ‖F c x‖ ≤ |Cq| * B0 * Real.exp (ε0 * Cl) ∧
      ∀ j, ‖F c x‖ ≤ |Cq| * B0 * Real.exp (ε0 * Cl) * Real.exp (-ε0 * C.b j x) := by
  have hB0 : 0 ≤ B0 := le_trans (norm_nonneg _) (hc x).1
  have hE1 : 1 ≤ Real.exp (ε0 * Cl) := Real.one_le_exp (by positivity)
  constructor
  · calc ‖F c x‖ ≤ Cq * B0 := hbd x B0 (fun q _ => (hc _).1)
      _ ≤ |Cq| * B0 := mul_le_mul_of_nonneg_right (le_abs_self _) hB0
      _ ≤ |Cq| * B0 * Real.exp (ε0 * Cl) := le_mul_of_one_le_right (by positivity) hE1
  · intro j
    have h := hbd x (B0 * Real.exp (ε0 * Cl) * Real.exp (-ε0 * C.b j x)) (fun q hq => by
      calc _ ≤ B0 * Real.exp (-ε0 * C.b j (x.1 * q, x.2)) := (hc _).2 j
        _ ≤ B0 * Real.exp (ε0 * Cl + -ε0 * C.b j x) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [hCl j x q hq])) hB0
        _ = _ := by rw [Real.exp_add]; ring)
    calc ‖F c x‖ ≤ Cq * (B0 * Real.exp (ε0 * Cl) * Real.exp (-ε0 * C.b j x)) := h
      _ ≤ |Cq| * (B0 * Real.exp (ε0 * Cl) * Real.exp (-ε0 * C.b j x)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = _ := by ring

end CuspHeightOrbitBound
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CuspHeightOrbitBound

theorem step_of_eta (hE : CuspPrimitiveProperties) : DecStep := by
  intro hC hF hS hEp G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hGf μ _ Φ hΦ Γ L Kf m C hK hL J j₀ T β k hβ hk hd hc hj₀ hvan
  obtain ⟨η₀, hη₀, hη₀d, ⟨B, ε, hε, hB⟩, hη₀v, hk0, TE, hTE⟩ :=
    hE hC hF hS hEp G A ι κ Gf S hGf μ Φ hΦ Γ L Kf m C hK hL j₀ β k hβ hk hd hc
  obtain ⟨hS1, -⟩ := hS hEp G A ι κ Gf S hGf μ
  obtain ⟨hSc, Q, Cq, hQ, hbd⟩ := hS1 Φ hΦ Γ L
  obtain ⟨hCl, hCd, -⟩ := hC G A ι κ Gf S hGf Γ L
  obtain ⟨Bβ, εβ, hεβ, hBβ⟩ := hd
  obtain ⟨Ks, hKs, hKs1, hKs2⟩ := phi_supp Φ hΦ.cs
  obtain ⟨U, hU, hUn⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨W, hWdef⟩ : ∃ W : Set G, W = ({1} ∪ U) * ({1} ∪ Ks) * ({1} ∪ Ks) * ({1} ∪ Q) := ⟨_, rfl⟩
  have hWc : IsCompact W := by
    rw [hWdef]
    exact (((isCompact_singleton.union hU).mul (isCompact_singleton.union hKs)).mul
      (isCompact_singleton.union hKs)).mul (isCompact_singleton.union hQ)
  have mem : ∀ a ∈ ({1} ∪ U : Set G), ∀ b ∈ ({1} ∪ Ks : Set G), ∀ c ∈ ({1} ∪ Ks : Set G),
      ∀ d ∈ ({1} ∪ Q : Set G), a * b * c * d ∈ W := fun a ha b hb c hc d hd => by
    rw [hWdef]; exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul ha hb) hc) hd
  have o1 : ∀ s : Set G, (1 : G) ∈ ({1} ∪ s : Set G) := fun s => Or.inl rfl
  have hm1 : ∀ u ∈ U, ∀ z ∈ Ks, ∀ z' ∈ Ks, u * z * z' ∈ W := fun u hu z hz z' hz' => by
    have := mem u (Or.inr hu) z (Or.inr hz) z' (Or.inr hz') 1 (o1 _); rwa [mul_one] at this
  have hm2 : ∀ u ∈ U, ∀ z ∈ Ks, u * z ∈ W := fun u hu z hz => by
    have := mem u (Or.inr hu) z (Or.inr hz) 1 (o1 _) 1 (o1 _); rwa [mul_one, mul_one] at this
  have hm3 : ∀ z ∈ Ks, z ∈ W := fun z hz => by
    have := mem 1 (o1 _) z (Or.inr hz) 1 (o1 _) 1 (o1 _); rwa [one_mul, mul_one, mul_one] at this
  have hm4 : ∀ q ∈ Q, q ∈ W := fun q hq => by
    have := mem 1 (o1 _) 1 (o1 _) 1 (o1 _) q (Or.inr hq); rwa [one_mul, one_mul, one_mul] at this
  obtain ⟨Cl, hCl0⟩ := C.lip (W ×ˢ {1}) (hWc.prod isCompact_singleton)
  have lipA : ∀ j (w : G × Gf) q, q ∈ W → |C.b j (w.1 * q, w.2) - C.b j w| ≤ Cl := fun j w q hq => by
    have := hCl0 j w (q, 1) ⟨hq, rfl⟩
    have e : w * (q, (1 : Gf)) = (w.1 * q, w.2) := by ext <;> simp
    rwa [e] at this
  have lip : ∀ j (w : G × Gf) q, q ∈ W → C.b j w - Cl ≤ C.b j (w.1 * q, w.2) := fun j w q hq => by
    linarith [(abs_le.1 (lipA j w q hq)).1]
  have lipU : ∀ j (w : G × Gf) q, q ∈ W → C.b j (w.1 * q, w.2) ≤ C.b j w + Cl := fun j w q hq => by
    linarith [(abs_le.1 (lipA j w q hq)).2]
  have hW1 : (1 : G) ∈ W := by
    have := mem 1 (o1 _) 1 (o1 _) 1 (o1 _) 1 (o1 _); rwa [mul_one, mul_one, mul_one] at this
  have hClnn : 0 ≤ Cl := le_trans (abs_nonneg _) (hCl0 j₀ 1 (1, 1) ⟨hW1, rfl⟩)
  obtain ⟨M, hM0, hext⟩ := isContinuousForm_extension (ι := ι) C hK j₀
  obtain ⟨T₂, hT₂⟩ : ∃ T₂ : ℝ, T₂ = M + Cl + 1 := ⟨_, rfl⟩
  obtain ⟨Mχ, hMχ⟩ := cut_bd (μ := μ) hΦ (C.b j₀) T₂
  have hMχ0 : 0 ≤ Mχ := le_trans (abs_nonneg _) (hMχ 1)
  obtain ⟨ζ, hζdef⟩ : ∃ ζ : Frm G Gf ι, ζ = fun x => ((cut μ Φ (C.b j₀) T₂ x : ℝ) : ℂ) • η₀ x := ⟨_, rfl⟩
  have hζ : IsContinuousForm S (sub0 Γ (C.par j₀).P) L ζ := by rw [hζdef]; exact form0_cutoff_smul hΦ C hK j₀ T₂ hη₀
  have hζs : ∀ w, ζ w ≠ 0 → 0 + M < C.b j₀ w := by
    intro w hw
    by_contra hlt
    apply hw
    have h0 : cut μ Φ (C.b j₀) T₂ w = 0 := cut_zero _ _ w (fun z hz hT => by
      have := lipU j₀ w z (hm3 z (hKs2 hz))
      exact hlt (by linarith))
    rw [hζdef]; simp [h0]
  obtain ⟨η, hηdef⟩ : ∃ η : Frm G Gf ι, η = ext Γ (C.b j₀) 0 ζ := ⟨_, rfl⟩
  have hη : IsContinuousForm S Γ L η := by rw [hηdef]; exact hext 0 le_rfl ζ hζ hζs
  have hsη : Form S Γ L (smoothingOperator μ Φ η) := (hSc η hη).1
  have hdη : Form S Γ L (dExt S (smoothingOperator μ Φ η)) := (hCd _ hsη).1
  have hsβ : Form S Γ L (smoothingOperator μ Φ β) := (hSc β (isContinuousForm_of_form hβ)).1
  have e1 : smoothingOperator μ Φ β - dExt S (smoothingOperator μ Φ η) = (-1 : ℂ) • dExt S (smoothingOperator μ Φ η) + smoothingOperator μ Φ β := by
    rw [neg_one_smul]; abel
  have hB0 : 0 ≤ B := by
    by_contra hneg; push Not at hneg
    nlinarith [norm_nonneg (η₀ 1), (hB 1).1, Real.exp_pos (-ε * C.b j₀ 1)]
  have hζb : ∀ w, ‖ζ w‖ ≤ Mχ * ‖η₀ w‖ := fun w => by
    rw [hζdef, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hMχ w) (norm_nonneg _)
  have hηB : ∀ w, ‖η w‖ ≤ Mχ * B ∧ ∀ j', ‖η w‖ ≤ Mχ * B * Real.exp (-ε * C.b j' w) := by
    intro w
    by_cases h : ∃ γ ∈ Γ, 0 < C.b j₀ (γ * w)
    · obtain ⟨γ, hγ, hb⟩ := h
      rw [hηdef, ext_eq C j₀ le_rfl hζ.1.inv hγ hb]
      by_cases hz : ζ (γ * w) = 0
      · rw [hz, norm_zero]
        exact ⟨by positivity, fun j' => by positivity⟩
      · have norms_le_uniformBound := hζs _ hz
        have hpos : 0 < C.b j₀ (γ * w) := by linarith
        have h1 : ‖η₀ (γ * w)‖ ≤ B := (hB (γ * w)).1.trans
          (mul_le_of_le_one_right hB0 (Real.exp_le_one_iff.2 (by nlinarith)))
        refine ⟨(hζb _).trans (mul_le_mul_of_nonneg_left h1 hMχ0), fun j' => ?_⟩
        by_cases hj' : 0 < C.b j' w
        · have := (hB (γ * w)).2 j' γ⁻¹ (Γ.inv_mem hγ) hpos (by rwa [inv_mul_cancel_left])
          rw [inv_mul_cancel_left] at this
          calc ‖ζ (γ * w)‖ ≤ Mχ * ‖η₀ (γ * w)‖ := hζb _
            _ ≤ Mχ * (B * Real.exp (-ε * C.b j' w)) := mul_le_mul_of_nonneg_left this hMχ0
            _ = _ := by ring
        · have : 1 ≤ Real.exp (-ε * C.b j' w) := Real.one_le_exp (by nlinarith)
          calc ‖ζ (γ * w)‖ ≤ Mχ * B := (hζb _).trans (mul_le_mul_of_nonneg_left h1 hMχ0)
            _ ≤ Mχ * B * Real.exp (-ε * C.b j' w) := le_mul_of_one_le_right (by positivity) this
    · rw [hηdef, ext_ne (fun γ hγ h' => h ⟨γ, hγ, h'⟩), norm_zero]
      exact ⟨by positivity, fun j' => by positivity⟩
  have hFβ₁ : Form S Γ L (smoothingOperator μ Φ β - dExt S (smoothingOperator μ Φ η)) := by rw [e1]; exact (hCl _ _ (-1) hdη hsβ).1
  refine ⟨η, max (T + Cl) (max (TE + 1) (T₂ + Cl + 1)), hη, ⟨Mχ * B, fun w => (hηB w).1⟩, hFβ₁, ?_, ?_, ?_, ?_⟩
  · intro x P hP
    have h1 : smoothingOperator μ Φ β x P = 0 := (hSc β (isContinuousForm_of_form hβ)).2.1 k hk x P hP
    have h2 : dExt S (smoothingOperator μ Φ η) x P = 0 := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have hζ0 : ζ = 0 := by rw [hζdef, hk0 rfl]; funext x; simp
        have : η = 0 := by rw [hηdef, hζ0]; exact zero_ext_of C j₀ 0
        rw [this, smoothingOperator_zero, dExt_zero]; rfl
      · have hd1 : HasDegree₂ (k - 1) η := by
          rw [hηdef]; exact ext_phiModuleDegree (fun x P hP => by rw [hζdef]; simp [hη₀d x P hP])
        have := ((hCd _ hsη).2.2.2.2.2.1 (k - 1) ((hSc η hη).2.1 (k - 1) hd1)).1
        rw [Nat.sub_add_cancel hkpos] at this
        exact this x P hP
    simp [h1, h2]
  · have D1 := norm_le_and_norm_le_exp_decay C (Q := Q) (Cq := Cq) (fun j w q hq => lip j w q (hm4 q hq)) hClnn hεβ (smoothingOperator μ Φ)
      (fun x B' h => (hbd β (fun y => (hβ.2 y).cont) x B' h).1) hBβ
    have D2 := norm_le_and_norm_le_exp_decay C (Q := Q) (Cq := Cq) (fun j w q hq => lip j w q (hm4 q hq)) hClnn hε
      (fun c => dExt S (smoothingOperator μ Φ c)) (fun x B' h => (hbd η hη.2 x B' h).2) hηB
    refine ⟨|Cq| * Bβ * Real.exp (εβ * Cl) + |Cq| * (Mχ * B) * Real.exp (ε * Cl), min εβ ε, lt_min hεβ hε,
      fun x => ⟨?_, fun j => ?_⟩⟩
    · show ‖smoothingOperator μ Φ β x - dExt S (smoothingOperator μ Φ η) x‖ ≤ _
      exact (norm_sub_le _ _).trans (add_le_add (D1 x).1 (D2 x).1)
    · show ‖smoothingOperator μ Φ β x - dExt S (smoothingOperator μ Φ η) x‖ ≤ _
      have a1 := dec_mono (norm_nonneg _) (D1 x).1 ((D1 x).2 j) (lt_min hεβ hε) (min_le_left _ _)
      have a2 := dec_mono (norm_nonneg _) (D2 x).1 ((D2 x).2 j) (lt_min hεβ hε) (min_le_right _ _)
      calc _ ≤ ‖smoothingOperator μ Φ β x‖ + ‖dExt S (smoothingOperator μ Φ η) x‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add a1 a2
        _ = _ := by ring
  · rw [e1, (hCl _ _ (-1) hdη hsβ).2.1, (hCd _ hsη).2.2.1, smul_zero, zero_add,
      (hSc β (isContinuousForm_of_form hβ)).2.2.2.1 hβ]
    exact (hSc _ (isContinuousForm_of_form (hCd β hβ).1)).2.2.1 hc
  · rintro x ⟨j, hj, γ, hγ, hb⟩
    rw [← hFβ₁.1.inv γ hγ x]
    generalize γ * x = y at hb ⊢
    have hT₂0 : 0 < T₂ := by rw [hT₂]; linarith
    have hb1 : T + Cl ≤ C.b j y := (le_max_left _ _).trans hb
    have hb2 : TE + 1 ≤ C.b j y := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
    have hb3 : T₂ + Cl + 1 ≤ C.b j y := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
    have hnb : ∀ᶠ g in 𝓝 y.1, y.1⁻¹ * g ∈ U := by
      have := (continuous_const_mul y.1⁻¹).tendsto y.1
      rw [inv_mul_cancel] at this
      exact this hUn
    show smoothingOperator μ Φ β y - dExt S (smoothingOperator μ Φ η) y = 0
    rcases Finset.mem_insert.1 hj with hjj | hjJ
    · rw [hjj] at hb1 hb2 hb3
      rw [← hTE y (by linarith), sub_eq_zero]
      apply dsmoo_congr
      filter_upwards [hnb] with g hg z hz
      have hzK := hKs1 z hz
      have hgz : (g * z, y.2) = (y.1 * (y.1⁻¹ * g * z), y.2) := by simp [mul_assoc]
      have hpos : 0 < C.b j₀ (1 * (g * z, y.2)) := by
        rw [one_mul, hgz]; have := lip j₀ y _ (hm2 _ hg z hzK); linarith
      rw [hηdef, ext_eq C j₀ le_rfl hζ.1.inv (Γ.one_mem) hpos, one_mul, hζdef]
      show η₀ (g * z, y.2) = ((cut μ Φ (C.b j₀) T₂ (g * z, y.2) : ℝ) : ℂ) • η₀ (g * z, y.2)
      rw [cut_one hΦ _ _ _ (fun z' hz' => ?_), Complex.ofReal_one, one_smul]
      show T₂ < C.b j₀ (g * z * z', y.2)
      have e : (g * z * z', y.2) = (y.1 * (y.1⁻¹ * g * z * z'), y.2) := by simp [mul_assoc]
      rw [e]; have := lip j₀ y _ (hm1 _ hg z hzK z' (hKs2 hz')); linarith
    · have hjne : j₀ ≠ j := fun h => hj₀ (h ▸ hjJ)
      have hs0 : smoothingOperator μ Φ β y = 0 := by
        rw [smoothingOperator_congr μ Φ (c' := 0) y (fun z hz => ?_), smoothingOperator_zero]
        · rfl
        · apply hvan
          refine ⟨j, hjJ, 1, Γ.one_mem, ?_⟩
          rw [one_mul]; have := lip j y z (hm3 z (hKs1 z hz)); show T ≤ C.b j (y.1 * z, y.2); linarith
      have hd0 : dExt S (smoothingOperator μ Φ η) y = 0 := by
        rw [dsmoo_congr μ Φ (c' := 0) y ?_, smoothingOperator_zero, dExt_zero]
        · rfl
        filter_upwards [hnb] with g hg z hz
        have hgz : (g * z, y.2) = (y.1 * (y.1⁻¹ * g * z), y.2) := by simp [mul_assoc]
        have hbj : T₂ + 1 ≤ C.b j (g * z, y.2) ∧ T ≤ C.b j (g * z, y.2) := by
          rw [hgz]; have := lip j y _ (hm2 _ hg z (hKs1 z hz)); constructor <;> linarith
        show η (g * z, y.2) = 0
        by_cases h : ∃ γ₁ ∈ Γ, 0 < C.b j₀ (γ₁ * (g * z, y.2))
        · obtain ⟨γ₁, hγ₁, hp⟩ := h
          rw [hηdef, ext_eq C j₀ le_rfl hζ.1.inv hγ₁ hp, hζdef]
          show ((cut μ Φ (C.b j₀) T₂ _ : ℝ) : ℂ) • η₀ (γ₁ * (g * z, y.2)) = 0
          rw [hη₀v _ (fun t ht => ?_), smul_zero]
          apply hvan
          refine ⟨j, hjJ, γ₁⁻¹, Γ.inv_mem hγ₁, ?_⟩
          have hc := C.cmp j₀ j hjne γ₁⁻¹ (Γ.inv_mem hγ₁) (γ₁ * (g * z, y.2)) t ht hp
            (by rw [inv_mul_cancel_left]; linarith [hbj.1])
          rw [inv_mul_cancel_left] at hc
          linarith [hbj.2]
        · rw [hηdef, ext_ne (fun γ hγ h' => h ⟨γ, hγ, h'⟩)]
      rw [hs0, hd0, sub_zero]

theorem decC_of_eta (hE : CuspPrimitiveProperties) : DecayingFormsCompactDifferential := decayingFormsCompactDifferential_of_step (step_of_eta hE)

end CuspHeightOrbitBound
end LocallySymmetricDeRham
end
end
section
namespace LocallySymmetricDeRham

theorem decC_holds : DecayingFormsCompactDifferential := CuspHeightOrbitBound.decC_of_eta cuspPrimitiveProperties_holds

end LocallySymmetricDeRham
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates
open scoped Kronecker InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace NearUniformOrthogonality
section orth
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem orth_false (T : E →L[ℂ] E) (hT : IsCompactOperator T) (f : ℕ → E) (hn : ∀ n, ‖f n‖ = 1)
    (ho : ∀ m n, m ≠ n → ⟪f m, f n⟫_ℂ = 0) (hc : ∀ n, ‖T (f n) - f n‖ ≤ 1 / 2) : False := by
  have hK := hT.isCompact_closure_image_closedBall 1
  obtain ⟨a, -, φ, hφ, hl⟩ := hK.tendsto_subseq (x := fun n => T (f n)) fun n =>
    subset_closure ⟨f n, by simp [hn n], rfl⟩
  have ev := (Metric.tendsto_atTop.1 hl) (1 / 10) (by norm_num)
  obtain ⟨N, hN⟩ := ev
  have h1 := hN N le_rfl
  have h2 := hN (N + 1) (by omega)
  simp only [Function.comp, dist_eq_norm] at h1 h2
  have ne : φ N ≠ φ (N + 1) := (hφ (Nat.lt_succ_self N)).ne
  have e1 : ‖f (φ N) - f (φ (N + 1))‖ ^ 2 = 2 := by
    rw [@norm_sub_sq ℂ, ho _ _ ne, hn, hn]; simp; norm_num
  have e2 : ‖f (φ N) - f (φ (N + 1))‖ ≤ 6 / 5 := by
    have : f (φ N) - f (φ (N + 1)) = -(T (f (φ N)) - f (φ N)) + (T (f (φ (N + 1))) - f (φ (N + 1))) +
        ((T (f (φ N)) - a) - (T (f (φ (N + 1))) - a)) := by abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le (-(T (f (φ N)) - f (φ N))) (T (f (φ (N + 1))) - f (φ (N + 1)))
    have h3 := norm_sub_le (T (f (φ N)) - a) (T (f (φ (N + 1))) - a)
    rw [norm_neg] at this
    linarith [hc (φ N), hc (φ (N + 1))]
  nlinarith [norm_nonneg (f (φ N) - f (φ (N + 1)))]
end orth
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
theorem near_unif (c0 : ℝ) : ∀ᶠ g in 𝓝 (1 : G), ∀ (π : UnitaryContinuousRep G) (c : ℝ), S.CasimirActsByScalar π c → c0 ≤ c →
    ∀ x ∈ SmoothInvariantCochains π w, ∀ p, ‖π.ρ g (x p) - x p‖ ≤ ‖x‖ / 2 := by
  obtain ⟨C1, c1, h1⟩ : ∃ C, 0 ≤ C ∧ ∀ (π : UnitaryContinuousRep G), ∀ x ∈ SmoothInvariantCochains π w, ∀ p a, ‖S.DL π (S.X a) (x p)‖ ≤ C * ‖x‖ := by
    let N := fun a => -(dLam ((S.c a).map Complex.ofReal) ⊗ₖ (1 : Matrix δ δ ℂ) + (1 : Matrix (Finset ι) _ ℂ) ⊗ₖ w.dW (S.X a))
    refine ⟨∑ a, ∑ p, ∑ q, ‖N a p q‖, by positivity, fun π x hx p a => ?_⟩
    have : PP _ _ (D S π (S.X a)) x = matrixTensorOperator (N a) 1 x := by
      have := X_id w hx a
      simp only [N, tenC_eq_tenB, map_neg, map_add, LinearMap.neg_apply, LinearMap.add_apply]
      rw [← tenC_eq_tenB, ← tenC_eq_tenB, ← leftKroneckerOperator_eq, this, aa, ← rightKroneckerOperator_eq]; simp
    rw [← D_coe, ← PP_apply₂, this]
    exact (norm_le_pi_norm _ p).trans ((norm_matrixTensorOperator_le _ (fun _ => rfl) x).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun a => ∑ p, ∑ q, ‖N a p q‖) (fun _ _ => by positivity) (Finset.mem_univ a)) (norm_nonneg _)))
  obtain ⟨C2, c2, h2⟩ : ∃ C, 0 ≤ C ∧ ∀ (π : UnitaryContinuousRep G) (c : ℝ), S.CasimirActsByScalar π c → c0 ≤ c → ∀ x ∈ SmoothInvariantCochains π w, ∀ p i,
      ‖S.DL π (S.Y i) (x p)‖ ≤ C * ‖x‖ := by
    refine ⟨√(Fintype.card κ * C1 ^ 2 + |c0|), by positivity, fun π c hc hc0 x hx p i => ?_⟩
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine (Finset.single_le_sum (f := fun i => ‖S.DL π (S.Y i) (x p)‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ i)).trans ?_
    rw [sum_norm_sq_DL_Y_of_casimir_scalar hc (x p).2]
    have a := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => pow_le_pow_left₀ (norm_nonneg _) (h1 π x hx p a) 2
    have b : ‖(x p).1‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x p) 2
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at a
    have e : -c ≤ |c0| := by linarith [neg_abs_le c0]
    nlinarith [mul_le_mul_of_nonneg_right e (sq_nonneg ‖(x p).1‖), mul_le_mul_of_nonneg_left b (abs_nonneg c0)]
  let φ : ((ι → ℝ) × (κ → ℝ)) →ₗ[ℝ] S.g := (Fintype.linearCombination ℝ S.Y).coprod (Fintype.linearCombination ℝ S.X)
  have sj : Function.Surjective φ := fun Z => by
    obtain ⟨y, x, e⟩ := S.span Z Z.2
    exact ⟨(y, x), Subtype.ext (by simp [φ, Fintype.linearCombination_apply, e])⟩
  have ct : Continuous fun z : (ι → ℝ) × (κ → ℝ) => ∑ i, |z.1 i| * C2 + ∑ a, |z.2 a| * C1 := by fun_prop
  have := (φ.isOpenMap_of_finiteDimensional sj).image_mem_nhds (x := 0)
    ((ct.tendsto' 0 0 (by simp)).eventually_le_const (u := 1 / 2) (by norm_num))
  rw [map_zero] at this
  filter_upwards [S.loc _ this]
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ π c hc hc0 x hx p
  refine (ex_near (x p).2 _).trans ?_
  obtain ⟨D', -, -, h3, -⟩ := jet (x p).2
  have : S.DL π (φ z) (x p) = ∑ i, z.1 i • S.DL π (S.Y i) (x p) + ∑ a, z.2 a • S.DL π (S.X a) (x p) := by
    simp [h3, φ, Fintype.linearCombination_apply]
  rw [this]
  refine (norm_add_le_of_le (norm_sum_le_of_le _ (n := fun i => |z.1 i| * C2 * ‖x‖) fun i _ => ?_)
    (norm_sum_le_of_le _ (n := fun i => |z.2 i| * C1 * ‖x‖) fun i _ => ?_)).trans ?_
  · rw [norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h2 π c hc hc0 x hx p i) (abs_nonneg _)
  · rw [norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h1 π x hx p i) (abs_nonneg _)
  · rw [← Finset.sum_mul _ _ ‖x‖, ← Finset.sum_mul _ _ ‖x‖, ← add_mul]
    exact (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans_eq (by ring)
variable (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
theorem unit_vec {σ : UnitaryContinuousRep G} {W : Submodule ℂ σ.E} (hW : σ.IsClosedInvariant W) {c0 c : ℝ} (hc : S.CasimirActsByScalar (σ.sub hW) c) (h0 : c0 ≤ c)
    (hsm : ∀ x ∈ w.RelativeLieCochains (σ.sub hW), ∀ p, S.SmV (σ.sub hW) (x p)) (hne : w.RelativeLieCochains (σ.sub hW) ≠ ⊥)
    {a : G → ℝ} (ia : Integrable a μ) (ia' : Integrable (fun x => (a x : ℂ)) μ) (a0 : ∀ x, 0 ≤ a x) (a1 : ∫ x, a x ∂μ = 1)
    (hV : ∀ g, a g ≠ 0 → ∀ (π : UnitaryContinuousRep G) (c : ℝ), S.CasimirActsByScalar π c → c0 ≤ c → ∀ x ∈ SmoothInvariantCochains π w, ∀ p, ‖π.ρ g (x p) - x p‖ ≤ ‖x‖ / 2) :
    ∃ f ∈ W, ‖f‖ = 1 ∧ ‖σ.op μ ia' f - f‖ ≤ 1 / 2 := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hne
  let xs : Finset ι × δ → SmoothVectors₄ S (σ.sub hW) := fun p => ⟨x p, hsm x hx p⟩
  have hxs : xs ∈ SmoothInvariantCochains (σ.sub hW) w := hx
  obtain ⟨p1, hp1⟩ : ∃ p, x p ≠ 0 := by
    by_contra h; exact hx0 (funext fun p => by_contra fun e => h ⟨p, e⟩)
  have : Nonempty (Finset ι × δ) := ⟨p1⟩
  obtain ⟨p0, hp0⟩ := Finite.exists_max fun p => ‖x p‖
  have hmax : ‖xs‖ ≤ ‖x p0‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hp0
  have hpos : 0 < ‖x p0‖ := (norm_pos_iff.2 hp1).trans_le (hp0 p1)
  set v : σ.E := (x p0).1 with hv
  have hvn : ‖v‖ = ‖x p0‖ := rfl
  have key : ∀ g, a g ≠ 0 → ‖σ.ρ g v - v‖ ≤ ‖v‖ / 2 := fun g hg => by
    have := (hV g hg (σ.sub hW) c hc h0 xs hxs p0).trans (div_le_div_of_nonneg_right hmax (by norm_num))
    exact this
  have n1 : ‖σ.op μ ia' v - v‖ ≤ ‖v‖ / 2 := near ia a0 a1 (σ.op_int ia' v) key
  refine ⟨(‖v‖⁻¹ : ℂ) • v, W.smul_mem _ (x p0).2, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (by rw [hvn]; exact hpos.ne')]
  · rw [map_smul, ← smul_sub, norm_smul, norm_inv, Complex.norm_real, norm_norm]
    rw [inv_mul_le_iff₀ (by rw [hvn]; exact hpos)]
    linarith
theorem gap_fin {σ : UnitaryContinuousRep G} (hcomp : ∀ (a : G → ℂ) (h : Integrable a μ), Continuous a → HasCompactSupport a →
      IsCompactOperator (σ.op μ h)) {Z : ℕ → Submodule ℂ σ.E} (hZ : ∀ m, σ.IsClosedInvariant (Z m)) (c : ℕ → ℝ)
    (ho : ∀ m m', m ≠ m' → Z m ⟂ Z m') (hc : ∀ m, S.CasimirActsByScalar (σ.sub (hZ m)) (c m)) (c0 : ℝ)
    (hsm : ∀ m, ∀ x ∈ w.RelativeLieCochains (σ.sub (hZ m)), ∀ p, S.SmV (σ.sub (hZ m)) (x p)) :
    {m | c0 ≤ c m ∧ w.RelativeLieCochains (σ.sub (hZ m)) ≠ ⊥}.Finite := by
  by_contra hinf
  obtain ⟨a, a1, a2, a3, a4⟩ := LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.approx S.toLG μ (near_unif w c0)
  have ia : Integrable (fun x => a (S.r x)) μ := by simpa using (a1.cont.integrable_of_hasCompactSupport (μ := μ) a1.2).re
  have ia' : Integrable (fun x => ((a (S.r x) : ℝ) : ℂ)) μ := ia.ofReal
  have hT := hcomp _ ia' a1.cont a1.2
  have hu : ∀ m : {m | c0 ≤ c m ∧ w.RelativeLieCochains (σ.sub (hZ m)) ≠ ⊥}, ∃ f ∈ Z m, ‖f‖ = 1 ∧ ‖σ.op μ ia' f - f‖ ≤ 1 / 2 := fun m =>
    unit_vec w μ (hZ m) (hc m) m.2.1 (hsm m) m.2.2 ia ia' (fun _ => a2 _) a3 a4
  choose f f1 f2 f3 using hu
  let e := Set.Infinite.natEmbedding _ hinf
  refine orth_false _ hT (fun n => f (e n)) (fun n => f2 _) (fun m n hmn => ?_) fun n => f3 _
  exact Submodule.isOrtho_iff_inner_eq.1 (ho _ _ fun h => hmn (e.injective (Subtype.ext h))) _ (f1 _) _ (f1 _)
end NearUniformOrthogonality
end LocallySymmetricDeRham
end
end
section
open scoped InnerProductSpace
open Filter Topology
noncomputable section
namespace LocallySymmetricDeRham
namespace SmoothRepresentativeWeakClosed
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem sq_sum_orth (f : ℕ → E) (hf : ∀ m m', m ≠ m' → ⟪f m, f m'⟫_ℂ = 0) (s : Finset ℕ) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, @norm_add_sq ℂ, ih, inner_sum,
      Finset.sum_eq_zero (fun i hi => hf a i (fun h => ha (h ▸ hi)))]
    simp

theorem hasSum_sq (f : ℕ → E) (hf : ∀ m m', m ≠ m' → ⟪f m, f m'⟫_ℂ = 0) {u : E} (h : HasSum f u) :
    HasSum (fun m => ‖f m‖ ^ 2) (‖u‖ ^ 2) := by
  have h2 := (h.norm).pow 2
  unfold HasSum at h2 ⊢
  simpa only [sq_sum_orth f hf] using h2

theorem summable_of_sq [CompleteSpace E] (f : ℕ → E) (hf : ∀ m m', m ≠ m' → ⟪f m, f m'⟫_ℂ = 0)
    (hs : Summable fun m => ‖f m‖ ^ 2) : Summable f := by
  have hV : OrthogonalFamily ℂ (fun m => ↥(ℂ ∙ f m)) fun m => (ℂ ∙ f m).subtypeₗᵢ := by
    refine OrthogonalFamily.of_pairwise fun m m' hmm => ?_
    show (ℂ ∙ f m) ⟂ (ℂ ∙ f m')
    rw [Submodule.isOrtho_span]
    intro a ha b hb
    rw [Set.mem_singleton_iff] at ha hb
    subst ha hb
    exact hf m m' hmm
  have := (hV.summable_iff_norm_sq_summable fun m => ⟨f m, Submodule.mem_span_singleton_self _⟩).2 hs
  simpa using this

theorem prim {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [CompleteSpace Y] (d : ℕ → Y →ₗ[ℂ] X) (δ : ℕ → X →ₗ[ℂ] Y) (lam : ℕ → ℝ) {gap : ℝ}
    (hg : 0 < gap) (vm : ℕ → X) {v : X} (hv : HasSum vm v) (hvo : ∀ m m', m ≠ m' → ⟪vm m, vm m'⟫_ℂ = 0)
    (huo : ∀ m m', m ≠ m' → ⟪δ m (vm m), δ m' (vm m')⟫_ℂ = 0)
    (hadj : ∀ m, ⟪δ m (vm m), δ m (vm m)⟫_ℂ = ⟪d m (δ m (vm m)), vm m⟫_ℂ)
    (hK : ∀ m, d m (δ m (vm m)) = (lam m : ℂ) • vm m) (hgap : ∀ m, vm m ≠ 0 → gap ≤ lam m) :
    ∃ (um : ℕ → Y) (u : Y), (∀ m, um m = ((lam m : ℂ)⁻¹) • δ m (vm m) ∧ d m (um m) = vm m) ∧ HasSum um u ∧
      ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 / gap := by
  set um : ℕ → Y := fun m => ((lam m : ℂ)⁻¹) • δ m (vm m) with hum
  have key : ∀ m, d m (um m) = vm m ∧ ‖um m‖ ^ 2 ≤ ‖vm m‖ ^ 2 / gap := by
    intro m
    by_cases h0 : vm m = 0
    · simp [um, h0]
    · have hl : 0 < lam m := hg.trans_le (hgap m h0)
      have hl0 : (lam m : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
      refine ⟨by simp only [um]; rw [map_smul, hK, smul_smul, inv_mul_cancel₀ hl0, one_smul], ?_⟩
      have h1 : ‖δ m (vm m)‖ ^ 2 = lam m * ‖vm m‖ ^ 2 := by
        have := hadj m
        rw [hK, inner_self_eq_norm_sq_to_K, inner_smul_left, inner_self_eq_norm_sq_to_K] at this
        simp only [Complex.conj_ofReal] at this
        exact Complex.ofReal_injective (by push_cast; exact this)
      have h2 : ‖um m‖ ^ 2 = ‖vm m‖ ^ 2 / lam m := by
        simp only [um, norm_smul, mul_pow, h1, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
        field_simp
      rw [h2]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hg (hgap m h0)
  have hsv := hasSum_sq vm hvo hv
  have huo' : ∀ m m', m ≠ m' → ⟪um m, um m'⟫_ℂ = 0 := fun m m' h => by
    simp [um, inner_smul_left, inner_smul_right, huo m m' h]
  have hsu : Summable fun m => ‖um m‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun m => (key m).2) (hsv.div_const gap).summable
  have hu := (summable_of_sq um huo' hsu).hasSum
  exact ⟨um, _, fun m => ⟨rfl, (key m).1⟩, hu, hasSum_le (fun m => (key m).2) (hasSum_sq um huo' hu) (hsv.div_const gap)⟩

end SmoothRepresentativeWeakClosed
end LocallySymmetricDeRham
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates UnitaryBaseChange.HarmonicModuleAction
open scoped Kronecker InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace NearUniformOrthogonality
variable {G A : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {δ : Type} [Fintype δ] [DecidableEq δ]
def opE (μ : Measure G) (σ : UnitaryContinuousRep G) (a : G → ℂ) (v : σ.E) : σ.E := ∫ z, a z • σ.ρ z v ∂μ
def weakSmoothedDifferential (S : Sym G A ι κ) (μ : Measure G) (σ : UnitaryContinuousRep G) (a : G → ℂ) (x : Finset ι × δ → σ.E) : Finset ι × δ → σ.E := fun p =>
  -∑ i, ∑ q, (eps ℂ i ⊗ₖ (1 : Matrix δ δ ℂ)) p q • opE μ σ (RightDerivative₂ S.toLG (S.Y i) a) (x q)
variable {S : Sym G A ι κ} (w : S.CoefficientSystem δ) (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {σ : UnitaryContinuousRep G}
theorem opE_eq_op_of_integrable {a : G → ℂ} (ia : Integrable a μ) (v : σ.E) : opE μ σ a v = σ.op μ ia v := rfl
theorem ibp {a : G → ℂ} (h : IsLocallySmooth S.toLG a) (hc : HasCompactSupport a) (Y : S.g) {v : σ.E} (hv : v ∈ SmoothVectors₄ S σ) :
    opE μ σ (RightDerivative₂ S.toLG Y a) v = -opE μ σ a (S.DL σ Y v) := by
  have ia : Integrable a μ := h.cont.integrable_of_hasCompactSupport hc
  have ib : Integrable (RightDerivative₂ S.toLG Y a) μ := (h.integral_rightDeriv_eq_zero μ hc Y).1
  refine ext_inner_left ℂ fun u => ?_
  have hl : IsLocallySmooth S.toLG (fun z => ⟪u, σ.ρ z v⟫_ℂ) :=
    IsLocallySmooth.comp (L := S.toLG) hv (Θ := fun e => ⟪u, e⟫_ℂ) ((innerSL ℂ u).restrictScalars ℝ).contDiff
  have hf : IsLocallySmooth S.toLG (fun z => a z * ⟪u, σ.ρ z v⟫_ℂ) :=
    IsLocallySmooth.comp2 h hl (Θ := fun p : ℂ × ℂ => p.1 * p.2) (contDiff_fst.mul contDiff_snd)
  have hcf : HasCompactSupport (fun z => a z * ⟪u, σ.ρ z v⟫_ℂ) := hc.mul_right
  have e := (hf.integral_rightDeriv_eq_zero μ hcf Y).2
  have e1 : RightDerivative₂ S.toLG Y (fun z => a z * ⟪u, σ.ρ z v⟫_ℂ) =
      fun z => ⟪u, RightDerivative₂ S.toLG Y a z • σ.ρ z v⟫_ℂ + ⟪u, a z • σ.ρ z (S.DL σ Y v)⟫_ℂ := funext fun z => by
    have d1 := h.hR Y z
    have d2 : HasDerivAt (fun t => ⟪u, σ.ρ (z * S.ex Y t) v⟫_ℂ) ⟪u, σ.ρ z (S.DL σ Y v)⟫_ℂ 0 :=
      cL (innerSL ℂ u) (hD hv Y z)
    have d3 := (d1.mul d2).deriv
    have e0 : z * S.toLG.ex Y 0 = z := by rw [S.toLG.ex_zero, mul_one]
    simp only [e0] at d3
    simp only [inner_smul_right]
    exact d3
  rw [e1] at e
  have i1 := (innerSL ℂ u).integrable_comp (σ.op_int ib v)
  have i2 := (innerSL ℂ u).integrable_comp (σ.op_int ia (S.DL σ Y v))
  simp only [innerSL_apply_apply] at i1 i2
  rw [integral_add i1 i2, integral_inner (σ.op_int ib v), integral_inner (σ.op_int ia _)] at e
  rw [inner_neg_right]
  exact eq_neg_of_add_eq_zero_left e
include μ in
theorem op_zero {v : σ.E} (h : ∀ a : G → ℂ, IsLocallySmooth S.toLG a → HasCompactSupport a → opE μ σ a v = 0) : v = 0 := by
  by_contra hv
  have hp : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hV : {g : G | ‖σ.ρ g v - v‖ ≤ ‖v‖ / 2} ∈ 𝓝 (1 : G) :=
    (((σ.cont v).sub continuous_const).norm.tendsto' 1 0 (by simp [σ.one])).eventually_le_const (by linarith)
  obtain ⟨a, a1, a2, a3, a4⟩ := LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.approx S.toLG μ hV
  have ia : Integrable (fun x => a (S.r x)) μ := by simpa using (a1.cont.integrable_of_hasCompactSupport (μ := μ) a1.2).re
  have := near ia (fun _ => a2 _) a3 (σ.op_int ia.ofReal v) (v := v) (δ := ‖v‖ / 2) fun g hg => a4 g hg
  have e := h (fun x => ((a (S.r x) : ℝ) : ℂ)) (fun x => ⟨_, a1.1, .of_forall fun _ => rfl⟩) a1.2
  have e' : ∫ x, ((a (S.r x) : ℝ) : ℂ) • σ.ρ x v ∂μ = 0 := e
  rw [e', zero_sub, norm_neg] at this
  linarith
theorem dW0 (hw : ∀ x, w.W x = 1) (Z) : w.dW Z = 0 := Matrix.ext fun a b =>
  (w.hasDerivAtCoefficient Z a b).unique (by simpa [hw] using hasDerivAt_const (0 : ℝ) ((1 : Matrix δ δ ℂ) a b))
theorem differential_apply_of_dW_eq_zero (h0 : ∀ Z, w.dW Z = 0) (x : Finset ι × δ → SmoothVectors₄ S σ) (p) :
    (dd σ w x p).1 = ∑ i, ∑ q, (eps ℂ i ⊗ₖ (1 : Matrix δ δ ℂ)) p q • S.DL σ (S.Y i) (x q).1 := by
  have := congrFun (d_val w x) p
  rw [val_ap] at this
  rw [← this]
  simp [Sym.CoefficientSystem.d, h0, matrixTensorOperator_apply, val_ap, Finset.sum_apply]
theorem ds_apply_of_dW_eq_zero (h0 : ∀ Z, w.dW Z = 0) (x : Finset ι × δ → SmoothVectors₄ S σ) (p) :
    (ds σ w x p).1 = -∑ i, ∑ q, ((eps ℂ i)ᵀ ⊗ₖ (1 : Matrix δ δ ℂ)) p q • S.DL σ (S.Y i) (x q).1 := by
  simp [ds, bb, h0, leftKroneckerOperator_eq, matrixTensorOperator_apply, LinearMap.sum_apply, Finset.sum_apply, PP_apply₂, D_coe]
theorem coe_opE_subrepresentation {W : Submodule ℂ σ.E} (hW : σ.IsClosedInvariant W) {a : G → ℂ} (ia : Integrable a μ) (v : W) :
    ((opE μ (σ.sub hW) a v : W) : σ.E) = opE μ σ a v := opV hW μ ia v
theorem dWa_sub {W : Submodule ℂ σ.E} (hW : σ.IsClosedInvariant W) {a : G → ℂ} (h : IsLocallySmooth S.toLG a) (hc : HasCompactSupport a)
    (x : Finset ι × δ → W) (p) : ((weakSmoothedDifferential S μ (σ.sub hW) a x p : W) : σ.E) = weakSmoothedDifferential S μ σ a (fun q => (x q).1) p := by
  have ib : ∀ i, Integrable (RightDerivative₂ S.toLG (S.Y i) a) μ := fun i => (h.integral_rightDeriv_eq_zero μ hc _).1
  simp only [weakSmoothedDifferential, Submodule.coe_neg, Submodule.coe_sum, Submodule.coe_smul, coe_opE_subrepresentation μ hW (ib _)]
theorem weakSmoothedDifferential_eq_opE (h0 : ∀ Z, w.dW Z = 0) {a : G → ℂ} (h : IsLocallySmooth S.toLG a) (hc : HasCompactSupport a)
    (x : Finset ι × δ → SmoothVectors₄ S σ) (p) : weakSmoothedDifferential S μ σ a (fun q => (x q).1) p = opE μ σ a (dd σ w x p).1 := by
  have ia : Integrable a μ := h.cont.integrable_of_hasCompactSupport hc
  rw [differential_apply_of_dW_eq_zero w h0, opE_eq_op_of_integrable μ ia, weakSmoothedDifferential]
  simp only [map_sum, map_smul, ibp μ h hc _ (x _).2, smul_neg, Finset.sum_neg_distrib, neg_neg]
  rfl
end NearUniformOrthogonality
end LocallySymmetricDeRham
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates UnitaryBaseChange.HarmonicModuleAction
open scoped Kronecker InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace NearUniformOrthogonality
section hil
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {Z : ℕ → Submodule ℂ E}
  [∀ m, (Z m).HasOrthogonalProjection]
theorem orth_P (ho : ∀ m m', m ≠ m' → Z m ⟂ Z m') (v : E) (m m' : ℕ) (h : m ≠ m') :
    ⟪(Z m).starProjection v, (Z m').starProjection v⟫_ℂ = 0 :=
  Submodule.isOrtho_iff_inner_eq.1 (ho m m' h) _ ((Z m).starProjection_apply_mem v) _ ((Z m').starProjection_apply_mem v)
theorem hs_proj (ho : ∀ m m', m ≠ m' → Z m ⟂ Z m') (hd : (⨆ m, Z m).topologicalClosure = ⊤) (v : E) :
    HasSum (fun m => (Z m).starProjection v) v := by
  have hs : Summable fun m => ‖(Z m).starProjection v‖ ^ 2 := by
    refine summable_of_sum_range_le (c := ‖v‖ ^ 2) (fun _ => by positivity) fun n => ?_
    rw [← SmoothRepresentativeWeakClosed.sq_sum_orth _ (orth_P ho v)]
    have : ∑ m ∈ Finset.range n, (Z m).starProjection v = PartialProjectionSum Z n v := by simp [PartialProjectionSum]
    rw [this]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_Qn_le ho n v) 2
  have h := (SmoothRepresentativeWeakClosed.summable_of_sq _ (orth_P ho v) hs).hasSum
  have := tendsto_nhds_unique h.tendsto_sum_nat (by simpa [PartialProjectionSum] using tendsto_Qn_of_dense ho hd v)
  rwa [this] at h
theorem inner_P (W : Submodule ℂ E) [W.HasOrthogonalProjection] (v : E) :
    ⟪v, W.starProjection v⟫_ℂ = ((‖W.starProjection v‖ ^ 2 : ℝ) : ℂ) := by
  have := W.starProjection_inner_eq_zero v _ (W.starProjection_apply_mem v)
  rw [inner_sub_left, sub_eq_zero] at this
  rw [this, inner_self_eq_norm_sq_to_K]; simp
end hil
theorem fin_pos {s : Set ℕ} (hs : s.Finite) (f : ℕ → ℝ) (h : ∀ m ∈ s, 0 < f m) : ∃ g, 0 < g ∧ g ≤ 1 ∧ ∀ m ∈ s, g ≤ f m := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨g, g0, g1, hg⟩ := ih fun m hm => h m (Set.mem_insert_of_mem _ hm)
    refine ⟨min g (f a), lt_min g0 (h a (Set.mem_insert _ _)), (min_le_left _ _).trans g1, fun m hm => ?_⟩
    rcases hm with rfl | hm
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hg m hm)
variable {G A : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {δ : Type} [Fintype δ] [DecidableEq δ]
  {S : Sym G A ι κ} (w : S.CoefficientSystem δ) (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {σ : UnitaryContinuousRep G}
theorem coe_rE_subrepresentation {W : Submodule ℂ σ.E} (hW : σ.IsClosedInvariant W) (k : G) (v : W) :
    ((rE (σ.sub hW) k v : W) : σ.E) = σ.ρ k (v : σ.E) := rfl
theorem lift_P {W : Submodule ℂ σ.E} (hW : σ.IsClosedInvariant W) [W.HasOrthogonalProjection] {x} (hx : x ∈ w.RelativeLieCochains σ) :
    (fun p => (W.orthogonalProjectionOnto (x p) : W)) ∈ w.RelativeLieCochains (σ.sub hW) := (mem_Co w).2 fun k hk => funext fun p => Subtype.ext (by
  have h := congrFun ((mem_Co w).1 hx k hk) p
  rw [matrixTensorOperator_apply] at h
  have e : ∀ q, W.starProjection (σ.ρ k (x q)) = σ.ρ k (W.starProjection (x q)) := fun q => P_comm hW k (x q)
  have h2 := congrArg W.starProjection h
  simp only [map_sum, map_smul, rE_apply₂, e] at h2
  rw [matrixTensorOperator_apply]
  simp only [Submodule.coe_sum, Submodule.coe_smul]
  exact h2)
theorem coe_Co {W : Submodule ℂ σ.E} (hW : σ.IsClosedInvariant W) {y : Finset ι × δ → W} (hy : y ∈ w.RelativeLieCochains (σ.sub hW)) :
    (fun p => (y p : σ.E)) ∈ w.RelativeLieCochains σ := (mem_Co w).2 fun k hk => funext fun p => by
  have h := congrArg Subtype.val (congrFun ((mem_Co w).1 hy k hk) p)
  rw [matrixTensorOperator_apply] at h ⊢
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h
  exact h
theorem opE_starProjection (W : Submodule ℂ σ.E) [W.HasOrthogonalProjection] (hW : σ.IsClosedInvariant W) {b : G → ℂ} (ib : Integrable b μ) (v : σ.E) :
    opE μ σ b (W.starProjection v) = W.starProjection (opE μ σ b v) := by
  have e : ∀ z, σ.ρ z (W.starProjection v) = W.starProjection (σ.ρ z v) := fun z => (P_comm hW z v).symm
  simp only [opE, e]
  rw [← ContinuousLinearMap.integral_comp_comm _ (σ.op_int ib v)]
  simp only [map_smul]
theorem dWa_P (W : Submodule ℂ σ.E) [W.HasOrthogonalProjection] (hW : σ.IsClosedInvariant W) {a : G → ℂ} (h : IsLocallySmooth S.toLG a)
    (hc : HasCompactSupport a) (x : Finset ι × δ → σ.E) (p) :
    weakSmoothedDifferential S μ σ a (fun q => W.starProjection (x q)) p = W.starProjection (weakSmoothedDifferential S μ σ a x p) := by
  have ib : ∀ i, Integrable (RightDerivative₂ S.toLG (S.Y i) a) μ := fun i => (h.integral_rightDeriv_eq_zero μ hc _).1
  simp only [weakSmoothedDifferential, map_neg, map_sum, map_smul, opE_starProjection μ W hW (ib _)]
theorem kuga_cl {π : UnitaryContinuousRep G} {c : ℝ} (hc : S.CasimirActsByScalar π c) {x} (hx : x ∈ SmoothInvariantCochains π w) (h0 : dd π w x = 0) :
    dd π w (ds π w x) = ((w.cas - c : ℝ) : ℂ) • x ∧
      ∑ p, ‖ds π w x p‖ ^ 2 = (w.cas - c) * ∑ p, ‖x p‖ ^ 2 := by
  have e : dd π w (ds π w x) = ((w.cas - c : ℝ) : ℂ) • x := by
    have := kuga w hc hx
    rwa [h0, map_zero, add_zero] at this
  refine ⟨e, ?_⟩
  have := ip_dd_eq_ip_ds w x (ds π w x)
  rw [e, map_smul, ip_self_eq_sum_norm_sq, ip_self_eq_sum_norm_sq] at this
  rw [smul_eq_mul] at this
  exact_mod_cast this.symm
theorem codifferential_degree_pred (h0 : ∀ Z, w.dW Z = 0) {π : UnitaryContinuousRep G} (x : Finset ι × δ → SmoothVectors₄ S π) {k : ℕ} (hk : ∀ p : Finset ι × δ, p.1.card ≠ k + 1 → x p = 0)
    (p : Finset ι × δ) (hp : p.1.card ≠ k) : ds π w x p = 0 := by
  refine Subtype.ext ?_
  rw [ds_apply_of_dW_eq_zero w h0]
  refine (neg_eq_zero.2 (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun q _ => ?_))
  by_cases hq : q.1.card = k + 1
  · have : eps ℂ i q.1 p.1 = 0 := by
      by_contra h
      have := eps_deg i _ _ h
      omega
    simp [kroneckerMap_apply, this]
  · have : (x q).1 = 0 := by rw [hk q hq]; rfl
    rw [this]
    have : S.DL π (S.Y i) 0 = 0 := by simp [Sym.DL]
    simp [this]
theorem absPrim (h0 : ∀ Z, w.dW Z = 0) (hcomp : ∀ (a : G → ℂ) (h : Integrable a μ), Continuous a → HasCompactSupport a →
      IsCompactOperator (σ.op μ h)) {Z : ℕ → Submodule ℂ σ.E} (hZ : ∀ m, σ.IsClosedInvariant (Z m)) [∀ m, (Z m).HasOrthogonalProjection]
    (c : ℕ → ℝ) (ho : ∀ m m', m ≠ m' → Z m ⟂ Z m') (hd : (⨆ m, Z m).topologicalClosure = ⊤)
    (hc : ∀ m, S.CasimirActsByScalar (σ.sub (hZ m)) (c m))
    (hspec : ∀ m, (∀ x ∈ w.RelativeLieCochains (σ.sub (hZ m)), ∀ p, S.SmV (σ.sub (hZ m)) (x p)) ∧ (w.RelativeLieCochains (σ.sub (hZ m)) ≠ ⊥ → c m ≤ w.cas))
    {x : Finset ι × δ → σ.E} (hx : x ∈ w.RelativeLieCochains σ)
    (hcl : ∀ a : G → ℂ, IsLocallySmooth S.toLG a → HasCompactSupport a → ∀ p, weakSmoothedDifferential S μ σ a x p = 0)
    (horth : ∀ y ∈ w.RelativeLieCochains σ, (∀ p, y p ∈ WeakCasimirEigenspace S σ w.cas) → ∑ p, ⟪x p, y p⟫_ℂ = 0) (k : ℕ)
    (hk : ∀ p : Finset ι × δ, p.1.card ≠ k + 1 → x p = 0) :
    ∃ u ∈ w.RelativeLieCochains σ, (∀ p : Finset ι × δ, p.1.card ≠ k → u p = 0) ∧
      ∀ a : G → ℂ, IsLocallySmooth S.toLG a → HasCompactSupport a → ∀ p, weakSmoothedDifferential S μ σ a u p = opE μ σ a (x p) := by
  let xm : ∀ m, Finset ι × δ → (σ.sub (hZ m)).E := fun m p => (Z m).orthogonalProjectionOnto (x p)
  have xmC : ∀ m, xm m ∈ w.RelativeLieCochains (σ.sub (hZ m)) := fun m => lift_P w (hZ m) hx
  let X : ∀ m, Finset ι × δ → SmoothVectors₄ S (σ.sub (hZ m)) := fun m p => ⟨xm m p, (hspec m).1 _ (xmC m) p⟩
  have XC : ∀ m, X m ∈ SmoothInvariantCochains (σ.sub (hZ m)) w := xmC
  have Xc : ∀ m p, (((X m p).1 : Z m) : σ.E) = (Z m).starProjection (x p) := fun m p => rfl
  have Xn : ∀ m p, ‖X m p‖ = ‖(Z m).starProjection (x p)‖ := fun m p => rfl
  have ddX : ∀ m, dd (σ.sub (hZ m)) w (X m) = 0 := fun m => funext fun p => Subtype.ext (by
    refine op_zero (S := S) μ fun a ha hac => ?_
    rw [← weakSmoothedDifferential_eq_opE w μ h0 ha hac (X m) p]
    refine Subtype.ext ?_
    rw [dWa_sub μ (hZ m) ha hac]
    have := dWa_P μ (Z m) (hZ m) ha hac x p
    rw [hcl a ha hac p, map_zero] at this
    exact this)
  have lamP : ∀ m, c m = w.cas → X m = 0 := fun m hm => by
    have := horth _ (coe_Co w (hZ m) (xmC m)) fun p => coe_mem_Zc_of_subrep (hZ m) (by rw [← hm]; exact mem_Zc_of_casimirActsByScalar (hc m) _)
    have e : ∀ p, ⟪x p, ((xm m p : Z m) : σ.E)⟫_ℂ = ((‖(Z m).starProjection (x p)‖ ^ 2 : ℝ) : ℂ) := fun p => inner_P _ _
    simp only [e] at this
    have h2 : ∑ p, ‖(Z m).starProjection (x p)‖ ^ 2 = 0 := by exact_mod_cast this
    refine funext fun p => ?_
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).1 h2 p (Finset.mem_univ p)
    have h4 : (Z m).starProjection (x p) = 0 := by simpa using h3
    exact Subtype.ext (Subtype.ext h4)
  obtain ⟨gp, gp0, gp1, hgp⟩ : ∃ gp : ℝ, 0 < gp ∧ gp ≤ 1 ∧ ∀ m, X m ≠ 0 → gp ≤ w.cas - c m := by
    have hF := gap_fin w μ hcomp hZ c ho hc (w.cas - 1) fun m => (hspec m).1
    obtain ⟨gp, g0, g1, hg⟩ := fin_pos (hF.subset (t := {m | w.cas - 1 ≤ c m ∧ w.RelativeLieCochains (σ.sub (hZ m)) ≠ ⊥ ∧ c m ≠ w.cas})
      fun m hm => ⟨hm.1, hm.2.1⟩) (fun m => w.cas - c m) fun m hm =>
        sub_pos.2 (lt_of_le_of_ne ((hspec m).2 hm.2.1) hm.2.2)
    refine ⟨gp, g0, g1, fun m hm => ?_⟩
    have hne : w.RelativeLieCochains (σ.sub (hZ m)) ≠ ⊥ := fun hb => hm (funext fun p => Subtype.ext (by
      have : xm m ∈ (⊥ : Submodule ℂ _) := hb ▸ xmC m
      exact congrFun ((Submodule.mem_bot ℂ).1 this) p))
    have hcm : c m ≠ w.cas := fun h => hm (lamP m h)
    by_cases h : w.cas - 1 ≤ c m
    · exact hg m ⟨h, hne, hcm⟩
    · push Not at h; linarith
  let um : ∀ m, Finset ι × δ → SmoothVectors₄ S (σ.sub (hZ m)) := fun m => ((w.cas - c m : ℝ) : ℂ)⁻¹ • ds _ w (X m)
  have UC : ∀ m, um m ∈ SmoothInvariantCochains (σ.sub (hZ m)) w := fun m => Submodule.smul_mem _ _ (ds_mem_smoothInvariantCochains w (XC m))
  have key : ∀ m, dd _ w (um m) = X m ∧ ∑ p, ‖um m p‖ ^ 2 ≤ (∑ p, ‖X m p‖ ^ 2) / gp := fun m => by
    by_cases hm : X m = 0
    · have : um m = 0 := by simp only [um, hm, map_zero, smul_zero]
      simp [this, hm]
    have hl : 0 < w.cas - c m := gp0.trans_le (hgp m hm)
    have hl0 : ((w.cas - c m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    obtain ⟨k1, k2⟩ := kuga_cl w (hc m) (XC m) (ddX m)
    refine ⟨by simp only [um]; rw [map_smul, k1, smul_smul, inv_mul_cancel₀ hl0, one_smul], ?_⟩
    have e : ∑ p, ‖um m p‖ ^ 2 = (∑ p, ‖X m p‖ ^ 2) / (w.cas - c m) := by
      have : ∀ p, ‖um m p‖ ^ 2 = ((w.cas - c m)⁻¹) ^ 2 * ‖ds _ w (X m) p‖ ^ 2 := fun p => by
        simp only [um, Pi.smul_apply, norm_smul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
      simp only [this, ← Finset.mul_sum, k2]
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => by positivity) gp0 (hgp m hm)
  let f : ℕ → Finset ι × δ → σ.E := fun m p => (((um m p).1 : Z m) : σ.E)
  have fZ : ∀ m p, f m p ∈ Z m := fun m p => ((um m p).1).2
  have fo : ∀ p m m', m ≠ m' → ⟪f m p, f m' p⟫_ℂ = 0 := fun p m m' h =>
    Submodule.isOrtho_iff_inner_eq.1 (ho m m' h) _ (fZ m p) _ (fZ m' p)
  have sA : Summable fun m => ∑ p, ‖X m p‖ ^ 2 := summable_sum fun p _ =>
    (SmoothRepresentativeWeakClosed.hasSum_sq _ (orth_P ho (x p)) (hs_proj ho hd (x p))).summable
  have fs : ∀ p, Summable fun m => ‖f m p‖ ^ 2 := fun p => by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) (sA.div_const gp)
    exact (Finset.single_le_sum (f := fun p => ‖um m p‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ p)).trans (key m).2
  have hu : ∀ p, HasSum (fun m => f m p) (∑' m, f m p) := fun p => (SmoothRepresentativeWeakClosed.summable_of_sq _ (fo p) (fs p)).hasSum
  refine ⟨fun p => ∑' m, f m p, (mem_Co w).2 fun k hk => funext fun p => ?_, fun p hp => ?_, fun a ha hac p => ?_⟩
  · have h1 : HasSum (fun m => matrixTensorOperator (LC S k ⊗ₖ w.W k) (rE σ k) (f m) p)
        (matrixTensorOperator (LC S k ⊗ₖ w.W k) (rE σ k) (fun p => ∑' m, f m p) p) := by
      simp only [matrixTensorOperator_apply]
      exact hasSum_sum fun q _ => ((σ.L k).hasSum (hu q)).const_smul _
    have h2 : ∀ m, matrixTensorOperator (LC S k ⊗ₖ w.W k) (rE σ k) (f m) p = f m p := fun m =>
      congrFun ((mem_Co w).1 (coe_Co w (hZ m) (y := fun q => (um m q).1) (UC m)) k hk) p
    simp only [h2] at h1
    exact h1.unique (hu p)
  · have h1 : ∀ m, f m p = 0 := fun m => by
      have : ds _ w (X m) p = 0 := codifferential_degree_pred w h0 (X m) (fun q hq => Subtype.ext (Subtype.ext (by
        show (Z m).starProjection (x q) = 0
        rw [hk q hq, map_zero]))) p hp
      simp only [f, um, Pi.smul_apply, this, smul_zero]; rfl
    simp only [h1, tsum_zero]
  · have ia : Integrable a μ := ha.cont.integrable_of_hasCompactSupport hac
    have ib : ∀ i, Integrable (RightDerivative₂ S.toLG (S.Y i) a) μ := fun i => (ha.integral_rightDeriv_eq_zero μ hac _).1
    have h1 : HasSum (fun m => weakSmoothedDifferential S μ σ a (f m) p) (weakSmoothedDifferential S μ σ a (fun p => ∑' m, f m p) p) := by
      simp only [weakSmoothedDifferential]
      exact (hasSum_sum fun i _ => hasSum_sum fun q _ => ((σ.op μ (ib i)).hasSum (hu q)).const_smul _).neg
    have h2 : HasSum (fun m => opE μ σ a ((Z m).starProjection (x p))) (opE μ σ a (x p)) :=
      (σ.op μ ia).hasSum (hs_proj ho hd (x p))
    have h3 : ∀ m, weakSmoothedDifferential S μ σ a (f m) p = opE μ σ a ((Z m).starProjection (x p)) := fun m => by
      have e := congrArg Subtype.val (weakSmoothedDifferential_eq_opE w μ h0 ha hac (um m) p)
      rw [dWa_sub μ (hZ m) ha hac, coe_opE_subrepresentation μ (hZ m) ia, (key m).1] at e
      exact e
    simp only [h3] at h1
    exact h1.unique h2
end NearUniformOrthogonality
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates UnitaryBaseChange.HarmonicModuleAction
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham
namespace NearUniformOrthogonality
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} (g : Glob G Gf)
section repr
abbrev cuspidalContinuousToHilbert (φ : C2S g.Γ g.μ g.D g.𝒩) : g.π.E := EisensteinContinuation.N.jH (cuspidalL2Space_closed_invariant g.hD) φ
abbrev rC (h : g.H) : C2S g.Γ g.μ g.D g.𝒩 →ₗ[ℂ] C2S g.Γ g.μ g.D g.𝒩 := EisensteinContinuation.N.rtL (cuspidalL2Space_closed_invariant g.hD) h
theorem rho_j (h : g.H) (φ : C2S g.Γ g.μ g.D g.𝒩) : g.π.ρ h (cuspidalContinuousToHilbert g φ) = cuspidalContinuousToHilbert g (rC g h φ) := EisensteinContinuation.N.π0_j _ g.hD h φ
variable {g}
theorem repr_inj {v v' : g.π.E} {f : G × Gf → ℂ} (a : Repr g v f) (b : Repr g v' f) : v = v' := by
  obtain ⟨φ, rfl, p⟩ := a
  obtain ⟨φ', rfl, p'⟩ := b
  have : φ = φ' := Subtype.ext (funext fun x => (p x).trans (p' x).symm)
  rw [this]
theorem repr_zero : Repr g 0 (fun _ => 0) := ⟨0, map_zero _, fun _ => rfl⟩
theorem repr_rho {v : g.π.E} {f : G × Gf → ℂ} (a : Repr g v f) (h : g.H) :
    Repr g (g.π.ρ h v) fun y => f (g.e (g.e.symm y * h)) := by
  obtain ⟨φ, rfl, p⟩ := a
  exact ⟨rC g h φ, (rho_j g h φ).symm, fun x => by
    show _ = f (g.e (g.e.symm (g.e x) * h))
    rw [g.e.symm_apply_apply, ← p]; rfl⟩
theorem repr_sum {J : Type} (s : Finset J) (b : J → ℂ) {v : J → g.π.E} {f : J → G × Gf → ℂ}
    (a : ∀ j, Repr g (v j) (f j)) : Repr g (∑ j ∈ s, b j • v j) fun y => ∑ j ∈ s, b j * f j y := by
  choose φ e p using a
  refine ⟨∑ j ∈ s, b j • φ j, ?_, fun x => ?_⟩
  · simp only [map_sum, map_smul, e]
  · simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, p, smul_eq_mul]
theorem repr_inner {v v' : g.π.E} {f f' : G × Gf → ℂ} (a : Repr g v f) (b : Repr g v' f') :
    ⟪v', v⟫_ℂ = ∫ x in g.D, f (g.e x) * conj (f' (g.e x)) ∂g.μ ∧
      Integrable (fun x => f (g.e x) * conj (f' (g.e x))) (g.μ.restrict g.D) := by
  obtain ⟨φ, rfl, p⟩ := a
  obtain ⟨φ', rfl, p'⟩ := b
  simp only [← p, ← p']
  refine ⟨?_, ?_⟩
  · refine (EisensteinContinuation.N.inner_hilbertEmbedding (cuspidalL2Space_closed_invariant g.hD) φ _).trans (integral_congr_ae ?_)
    filter_upwards [EisensteinContinuation.N.jH_ae_eq_restrict (cuspidalL2Space_closed_invariant g.hD) φ'] with y hy
    rw [hy]
  · have h1 : MemLp φ.1 2 (g.μ.restrict g.D) := φ.2.2.2.1
    have h2 : MemLp φ'.1 2 (g.μ.restrict g.D) := φ'.2.2.2.1
    exact h1.integrable_mul h2.star
end repr
def LevelVectors (L : ArithmeticGroupCohomology.Level ℂ Gf) : Submodule ℂ g.π.E where
  carrier := {v | ∀ t : L.K, g.π.ρ (g.j2 t) v = (L.χ t : ℂ) • v}
  zero_mem' t := by simp
  add_mem' ha hb t := by rw [map_add, ha t, hb t, smul_add]
  smul_mem' c v hv t := by rw [map_smul, hv t, smul_comm]
theorem ci_LW (L : ArithmeticGroupCohomology.Level ℂ Gf) : g.π1.IsClosedInvariant (LevelVectors g L) := ⟨by
    have : (LevelVectors g L : Set g.π.E) = ⋂ t : L.K, {v | g.π.ρ (g.j2 t) v = (L.χ t : ℂ) • v} := by ext; simp [LevelVectors]
    rw [this]
    exact isClosed_iInter fun t => isClosed_eq (g.π.ρ (g.j2 t)).continuous (continuous_const_smul _),
  fun x v hv t => by
    show g.π.ρ (g.j2 t) (g.π.ρ (g.j1 x) v) = (L.χ t : ℂ) • g.π.ρ (g.j1 x) v
    rw [← rcomm, hv t, map_smul]⟩
theorem e_j1 (y : G × Gf) (z : G) : g.e (g.e.symm y * g.j1 z) = (y.1 * z, y.2) := by
  have : g.e (g.j1 z) = (z, 1) := g.e.apply_symm_apply (z, 1)
  rw [map_mul, this, g.e.apply_symm_apply]; ext <;> simp
theorem e_j2 (y : G × Gf) (z : Gf) : g.e (g.e.symm y * g.j2 z) = (y.1, y.2 * z) := by
  have : g.e (g.j2 z) = (1, z) := g.e.apply_symm_apply (1, z)
  rw [map_mul, this, g.e.apply_symm_apply]; ext <;> simp
variable {g}
section form
variable {L : ArithmeticGroupCohomology.Level ℂ Gf} {c : Frm G Gf ι} {v : Finset ι → g.π.E}
theorem v_lev (hc : IsEquivariantForm₃ S (latticeImage g) L c) (hv : ∀ P, Repr g (v P) fun x => c x P) (P) : v P ∈ LevelVectors g L := fun t => by
  have h1 := repr_rho (hv P) (g.j2 t)
  have h2 := repr_sum {()} (fun _ => (L.χ t : ℂ)) (fun _ => hv P)
  simp only [Finset.sum_singleton] at h2
  have e : (fun y => c (g.e (g.e.symm y * g.j2 t)) P) = fun y => (L.χ t : ℂ) * c y P := funext fun y => by
    rw [e_j2, hc.lev t y]; simp
  simp only [] at h1
  rw [e] at h1
  exact repr_inj h1 h2
theorem v_deg {k : ℕ} (hk : HasDegree₂ k c) (hv : ∀ P, Repr g (v P) fun x => c x P) {P : Finset ι} (hP : P.card ≠ k) : v P = 0 :=
  repr_inj (hv P) (by
    have e : (fun x => c x P) = fun _ => 0 := funext fun y => hk y P hP
    rw [e]
    exact repr_zero)
theorem v_K (hc : IsEquivariantForm₃ S (latticeImage g) L c) (hv : ∀ P, Repr g (v P) fun x => c x P) {k} (hk : k ∈ S.K) :
    matrixTensorOperator (complexify₂ (Lam (S.adp k))) (g.π1.ρ k).toLinearEquiv.toLinearMap v = v := funext fun P => by
  have h2 := repr_sum Finset.univ (fun Q => complexify₂ (Lam (S.adp k)) P Q) fun Q => repr_rho (hv Q) (g.j1 k)
  refine repr_inj (f := fun x => c x P) ?_ (hv P)
  have e : (fun x => c x P) = fun y => ∑ Q, complexify₂ (Lam (S.adp k)) P Q * c (g.e (g.e.symm y * g.j1 k)) Q := funext fun y => by
    have := congrFun (hc.eqK k hk y) P
    simp only [e_j1]
    rw [← this]
    simp only [Matrix.mulVec, dotProduct]
  rw [e]
  exact h2
end form
variable {δ : Type} [Fintype δ] [DecidableEq δ] [Unique δ] (w : S.CoefficientSystem δ)
theorem tenC_kronecker_eq_tenC_exteriorPower (hw : ∀ x, w.W x = 1) {π : UnitaryContinuousRep G} (k : G) (y : Finset ι → π.E) (p : Finset ι × δ) :
    matrixTensorOperator (LC S k ⊗ₖ w.W k) (rE π k) (fun q => y q.1) p = matrixTensorOperator (complexify₂ (Lam (S.adp k))) (π.ρ k).toLinearEquiv.toLinearMap y p.1 := by
  obtain ⟨P, d⟩ := p
  rw [matrixTensorOperator_apply, matrixTensorOperator_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [Fintype.sum_unique]
  have : (default : δ) = d := Subsingleton.elim _ _
  simp [Matrix.kroneckerMap_apply, hw, this, SmoothVectorEstimates.LC, rE_apply₂]
theorem dWa_eq (a : G → ℂ) (y : Finset ι → g.π.E) (p : Finset ι × δ) :
    weakSmoothedDifferential S g.μG g.π1 a (fun q => y q.1) p = SmoothRepresentativeWeakClosed.dW S g a y p.1 := by
  obtain ⟨P, d⟩ := p
  simp only [weakSmoothedDifferential, SmoothRepresentativeWeakClosed.dW]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [Fintype.sum_unique]
  have : (default : δ) = d := Subsingleton.elim _ _
  simp only [this, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
  rfl
end NearUniformOrthogonality
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates UnitaryBaseChange.HarmonicModuleAction
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham
namespace NearUniformOrthogonality
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ} {δ : Type} [Fintype δ] [DecidableEq δ]
  [Unique δ] (w : S.CoefficientSystem δ) (g : Glob G Gf)
theorem orth_all (hEx : EulerPoincareExists) (hSp : EulerPoincareCasimirEigenvalue) (hId : EulerPoincareHomotopicToIdentity) {s₀ : G} {M : AutomorphicComparison.Rp Gf}
    {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {I : Module.End ℂ M.Y} (hH : IsHarm g w s₀ M i I)
    {h : M.Y →ₗ[ℂ] Frm G Gf ι} (hh : HarmonicRepresentative (S := S) g i h) {c : Frm G Gf ι} {v : Finset ι → g.π.E}
    (hv : ∀ P, Repr g (v P) fun x => c x P) (hor : ∀ y, formInnerProduct₂ g c (h y) = 0)
    {U : Subgroup Gf} (hUo : IsOpen (U : Set Gf)) {yc : Finset ι × δ → g.π.E} (hC : yc ∈ w.RelativeLieCochains g.π1)
    (hy : ∀ p, yc p ∈ FixedWeakEigenspace g w U) : ∑ P, ⟪v P, yc (P, default)⟫_ℂ = 0 := by
  obtain ⟨hm, -⟩ := char g w hEx hSp hId U hUo hC hy
  obtain ⟨y', e⟩ := (hH.range yc).2 ⟨hm.1, fun p => ⟨(hm.2 p).1, (hm.2 p).2.1, (hm.2 p).2.2⟩⟩
  have r : ∀ P, Repr g (yc (P, default)) fun x => h y' x P := fun P => by
    rw [← e]; exact hh.rep y' P
  have h1 : ∑ P, ⟪yc (P, default), v P⟫_ℂ = 0 := by
    have := hor y'
    rw [formInnerProduct₂, integral_finset_sum _ fun P _ => (repr_inner (hv P) (r P)).2] at this
    simpa only [fun P => (repr_inner (hv P) (r P)).1] using this
  have h2 := congrArg (starRingEnd ℂ) h1
  simpa only [map_sum, inner_conj_symm, map_zero] using h2
theorem core (hEx : EulerPoincareExists) (hId : EulerPoincareHomotopicToIdentity) (hSp : EulerPoincareCasimirEigenvalue) (hDec : EulerPoincareDecomposition) (hw : ∀ x, w.W x = 1) {s₀ : G} {M : AutomorphicComparison.Rp Gf}
    {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {I : Module.End ℂ M.Y} (hH : IsHarm g w s₀ M i I)
    {h : M.Y →ₗ[ℂ] Frm G Gf ι} (hh : HarmonicRepresentative (S := S) g i h) {L : ArithmeticGroupCohomology.Level ℂ Gf} (hOL : OpenLev L) {c : Frm G Gf ι} {k : ℕ}
    {v : Finset ι → g.π.E} (hc : Form S (latticeImage g) L c) (hk : HasDegree₂ (k + 1) c) (hv : ∀ P, Repr g (v P) fun x => c x P)
    (hwk : ∀ a : G → ℂ, HasCompactSupport a → UnitaryBaseChange.IsLocallySmoothRestriction S.toLG a → SmoothRepresentativeWeakClosed.dW S g a v = 0) (hor : ∀ y, formInnerProduct₂ g c (h y) = 0) :
    ∃ u : Finset ι → g.π.E, (∀ P, P.card ≠ k → u P = 0) ∧ (∀ (t : L.K) P, g.π.ρ (g.j2 t) (u P) = (L.χ t : ℂ) • u P) ∧
      (∀ k' ∈ S.K, matrixTensorOperator (complexify₂ (Lam (S.adp k'))) (g.π1.ρ k').toLinearEquiv.toLinearMap u = u) ∧
      ∀ a : G → ℂ, HasCompactSupport a → UnitaryBaseChange.IsLocallySmoothRestriction S.toLG a → SmoothRepresentativeWeakClosed.dW S g a u = SmoothRepresentativeWeakClosed.opC g a v := by
  have := g.hG
  obtain ⟨-, U, hUo, -, hUL, hU1⟩ := hOL
  have hW := ci_LW g L
  have hWU : LevelVectors g L ≤ LevelFixedVectors₄ g U := fun v hv u hu => by
    have := hv ⟨u, hUL hu⟩
    rw [hU1 u hu] at this
    simpa using this
  have vW := v_lev hc.1 hv
  have hcomp : ∀ (a : G → ℂ) (h : Integrable a g.μG), Continuous a → HasCompactSupport a →
      IsCompactOperator ((g.π1.sub hW).op g.μG h) := fun a ha h1 h2 => isCompactOperator_sub_op g U hUo hW hWU ha h1 h2
  obtain ⟨Z, hZ, cc, -, ho, hd, hcs, hfd, -, -⟩ := (hDec G A ι κ S g.μG inferInstance inferInstance).1 (g.π1.sub hW) hcomp
  obtain ⟨V, hVo, hKV, hV⟩ := hSp hId G A ι κ S g.μG inferInstance inferInstance
  obtain ⟨Φ, hΦ, hsupp⟩ := (hEx G A ι κ S g.μG inferInstance inferInstance).1 V hVo hKV
  have hspec : ∀ m, (∀ x ∈ w.RelativeLieCochains ((g.π1.sub hW).sub (hZ m)), ∀ p, S.SmV ((g.π1.sub hW).sub (hZ m)) (x p)) ∧
      (w.RelativeLieCochains ((g.π1.sub hW).sub (hZ m)) ≠ ⊥ → cc m ≤ w.cas) := fun m => by
    obtain ⟨a, -, b, -⟩ := hV Φ hΦ hsupp δ w _ (cc m) (hcs m) (hfd m δ w)
    exact ⟨a, b⟩
  haveI : ∀ m, (Z m).HasOrthogonalProjection := fun m => (hZ m).hop
  let x : Finset ι × δ → (g.π1.sub hW).E := fun p => ⟨v p.1, vW _⟩
  have hx : x ∈ w.RelativeLieCochains (g.π1.sub hW) := (mem_Co w).2 fun k' hk' => funext fun p => Subtype.ext (by
    have e := tenC_kronecker_eq_tenC_exteriorPower w hw (π := g.π1) k' v p
    rw [v_K hc.1 hv hk'] at e
    rw [matrixTensorOperator_apply] at e ⊢
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    exact e)
  have hcl : ∀ a : G → ℂ, IsLocallySmooth S.toLG a → HasCompactSupport a → ∀ p, weakSmoothedDifferential S g.μG (g.π1.sub hW) a x p = 0 := fun a ha hac p =>
    Subtype.ext (by
      have e := dWa_sub g.μG hW ha hac x p
      refine e.trans ?_
      rw [dWa_eq (g := g) a v p, hwk a hac ha]; rfl)
  have horth : ∀ y ∈ w.RelativeLieCochains (g.π1.sub hW), (∀ p, y p ∈ WeakCasimirEigenspace S (g.π1.sub hW) w.cas) → ∑ p, ⟪x p, y p⟫_ℂ = 0 := fun y hy hz => by
    have := orth_all w g hEx hSp hId hH hh hv hor hUo (coe_Co w hW hy) fun p => ⟨coe_mem_Zc_of_subrep hW (hz p), hWU (y p).2⟩
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    exact this
  obtain ⟨u', hu1, hu2, hu3⟩ := absPrim w g.μG (dW0 w hw) hcomp hZ cc ho hd hcs hspec hx hcl horth k
    fun p hp => Subtype.ext (v_deg hk hv hp)
  have ue : (fun q : Finset ι × δ => ((u' q : LevelVectors g L) : g.π.E)) = fun q => ((u' (q.1, default) : LevelVectors g L) : g.π.E) :=
    funext fun ⟨Q, d⟩ => by rw [show d = default from Subsingleton.elim _ _]
  refine ⟨fun P => (u' (P, default)).1, fun P hP => ?_, fun t P => (u' (P, default)).2 t, fun k' hk' => funext fun P => ?_,
    fun a hac ha => funext fun P => ?_⟩
  · exact congrArg Subtype.val (hu2 (P, default) hP)
  · have e := tenC_kronecker_eq_tenC_exteriorPower w hw (π := g.π1) k' (fun P => (u' (P, default)).1) (P, default)
    rw [← e, ← ue]
    have h2 := congrArg Subtype.val (congrFun ((mem_Co w).1 (show u' ∈ _ from hu1) k' hk') (P, default))
    rw [matrixTensorOperator_apply] at h2 ⊢
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    exact h2
  · have ia : Integrable a g.μG := IsLocallySmooth.cont (L := S.toLG) ha |>.integrable_of_hasCompactSupport hac
    have e := congrArg Subtype.val (hu3 a ha hac (P, default))
    rw [dWa_sub g.μG hW ha hac, coe_opE_subrepresentation g.μG hW ia, ue] at e
    exact (dWa_eq (g := g) (δ := δ) a (fun P => (u' (P, default)).1) (P, default)).symm.trans e
end NearUniformOrthogonality
theorem primL2_holds : SmoothRepresentativeWeakClosed.PrimL2 := by
  intro hE hCa hSm G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hLG δ _ _ _ w g s₀ M i I hw hSmt hH h hh L hOL c k v hc hk hB hv hwk hor
  exact NearUniformOrthogonality.core w g hE.1 hE.2.1 hE.2.2.1 hE.2.2.2 hw hH hh hOL hc hk hv hwk hor
end LocallySymmetricDeRham
end
end
section
namespace LocallySymmetricDeRham
theorem eulerPoincareProperties_holds : EulerPoincareProperties := ⟨UnitaryBaseChange.eulerPoincareExists_holds, UnitaryBaseChange.eulerPoincare_homotopic_id, UnitaryBaseChange.eulerPoincare_casimir_eigenvalue, UnitaryBaseChange.eulerPoincare_decomposition⟩
theorem flowC_holds : GeodesicActionProperties := FlowProjection.flowC_of_flowTop_of_flowCartanHomotopy flowTop_holds (flowCartanHomotopy_holds flowTop_holds)
theorem hodge_holds : Hodge := SmoothRepresentativeWeakClosed.hodge_of_parts SmoothRepresentativeWeakClosed.weakCl_holds primL2_holds SmoothRepresentativeWeakClosed.smoothDecayingRepresentative_holds
theorem surjC_holds : CuspidalClassesHarmonic := surjC_of_poincareLemma_of_retractAcyclic poincareLemmaSymmetricSpace_holds cmp_holds retractAcyclic_holds
theorem deRhamInputs_holds₂ : DeRhamInputs₂ :=
  ⟨eulerPoincareProperties_holds, star_holds, calc_holds, flowC_holds, smoothingOperatorProperties_holds, decC_holds, dual_holds, hRepC_holds, hodge_holds⟩
end LocallySymmetricDeRham
end
