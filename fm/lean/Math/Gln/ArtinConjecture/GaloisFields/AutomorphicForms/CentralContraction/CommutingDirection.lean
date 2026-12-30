import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Reciprocity.RegularWeight.RealGroups.ComplexPlace.ExteriorContraction
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.FlowIndependence
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.SmoothLocalSections
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyGL2.ThreeTermRecurrence
set_option autoImplicit false
open scoped Matrix Topology Classical Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData latticeImage Repr IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.HarmonicClassKunneth
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ}

structure Cen (p : ParabolicData S) : Prop where
  top : ∀ x, x ∈ p.P
  lp : ∀ Z : S.g, Z.1 ∈ p.lp
  commutesWithExp : ∀ t x, x * S.ex p.A0 t = S.ex p.A0 t * x
  commute_centralDirection : ∀ Z : A, Z * p.A0.1 = p.A0.1 * Z

variable {p : ParabolicData S} (hp : Cen p)
include hp
theorem ex_inv (t : ℝ) : S.r (S.ex p.A0 (-t)) * S.r (S.ex p.A0 t) = 1 := by
  rw [S.r_ex, S.r_ex, neg_smul]
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)] <;> simp [Commute.refl, NormedSpace.expSeries_radius_eq_top]

theorem commute_r_exp_commutingDirection (t : ℝ) (Z : S.g) : Z.1 * S.r (S.ex p.A0 t) = S.r (S.ex p.A0 t) * Z.1 := by
  rw [S.r_ex]
  exact (Commute.exp_right (show Commute Z.1 (t • p.A0.1) from Commute.smul_right (hp.commute_centralDirection Z.1) t)).eq

theorem D_one {D : ℝ → Matrix ι ι ℝ} (hD : p.IsAdjointFlowMatrix D) (t : ℝ) : D t = 1 := by
  refine LocallySymmetricDeRham.FlowProjection.mat_ext fun y => ?_
  obtain ⟨Z, hZ, hK⟩ := p.lie y
  have h1 := LocallySymmetricDeRham.FlowProjection.proj_eq S (hD t y Z hZ hK)
  have h2 := LocallySymmetricDeRham.FlowProjection.proj_eq S hK
  rw [mul_assoc, commute_r_exp_commutingDirection hp t Z, ← mul_assoc, ex_inv hp, one_mul] at h1
  rw [Matrix.one_mulVec]
  exact h1.symm.trans h2

theorem adp_mulVec_a {k : G} (hk : k ∈ S.K) : S.adp k *ᵥ p.a = p.a := by
  refine LocallySymmetricDeRham.FlowProjection.vecY_injective (S := S) ?_
  rw [← LocallySymmetricDeRham.FlowProjection.conj_Y hk, ← p.hA]
  rw [LocallySymmetricDeRham.FlowProjection.commA p (hp.top k) hk, mul_assoc, LocallySymmetricDeRham.FlowProjection.r_mul_inv, mul_one]

theorem compactPart_mem (x : G) : p.kk x ∈ S.K := (p.iw x).choose_spec.2.choose_spec.1

theorem xi_eq (x : G) : p.xi x = p.a := by
  have h := adp_mulVec_a hp (compactPart_mem hp x)
  show (S.adp (p.kk x))ᵀ *ᵥ p.a = p.a
  conv_lhs => rw [← h]
  rw [Matrix.mulVec_mulVec, S.adjointP_orthogonal _ (compactPart_mem hp x), Matrix.one_mulVec]

theorem flow_eq (t : ℝ) (x : G × Gf) : p.flow t x = (x.1 * S.ex p.A0 t, x.2) := by
  refine Prod.ext ?_ rfl
  show x.1 * (p.kk x.1)⁻¹ * S.ex p.A0 t * p.kk x.1 = _
  rw [mul_assoc, mul_assoc, ← hp.commutesWithExp t (p.kk x.1), inv_mul_cancel_left]

theorem contractFlowGenerator_eq (c : AutomorphicCohomology.Frm G Gf ι δ) :
    AutomorphicCohomology.contractFlowGenerator p c = fun x => (contr p.a ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ c x := by
  funext x; simp only [AutomorphicCohomology.contractFlowGenerator, xi_eq hp]

theorem pull_eq {D : ℝ → Matrix ι ι ℝ} (hD : p.IsAdjointFlowMatrix D) (w : S.CoefficientSystem δ) (t : ℝ) (c : AutomorphicCohomology.Frm G Gf ι δ) (x : G × Gf) :
    AutomorphicCohomology.pull w p D t c x = (complexify₂ (Lam (1 : Matrix ι ι ℝ)) ⊗ₖ w.W (S.ex p.A0 t)) *ᵥ c (x.1 * S.ex p.A0 t, x.2) := by
  simp only [AutomorphicCohomology.pull, D_one hp hD, flow_eq hp, Matrix.transpose_one, Matrix.mul_one,
    S.adjointP_orthogonal _ (compactPart_mem hp x.1), inv_mul_cancel_left]

theorem pull_per {D : ℝ → Matrix ι ι ℝ} (hD : p.IsAdjointFlowMatrix D) (w : S.CoefficientSystem δ) (Γ : Subgroup (G × Gf)) (R : ℝ)
    (hΓ : ((S.ex p.A0 R, 1) : G × Gf) ∈ Γ) (hW : w.W (S.ex p.A0 R) = 1) (c : AutomorphicCohomology.Frm G Gf ι δ)
    (hc : ∀ γ ∈ Γ, ∀ x, c (γ * x) = c x) : AutomorphicCohomology.pull w p D R c = c := by
  funext x
  have e : ((x.1 * S.ex p.A0 R, x.2) : G × Gf) = (S.ex p.A0 R, 1) * x := by
    rw [hp.commutesWithExp]; exact Prod.ext rfl (one_mul _).symm
  rw [pull_eq hp hD, e, hc _ hΓ, hW, UnitaryBaseChange.Lam_one]
  simp [complexify₂]

theorem exact_contraction_of_exact (hF : AutomorphicCohomology.GeodesicAction) (hC : AutomorphicCohomology.Calc) (w : S.CoefficientSystem δ) (hLG : HasCompactOpenSubgroupBasis Gf) (Γ : Subgroup (G × Gf))
    (L : ArithmeticGroupCohomology.Level ℂ Gf) (R : ℝ) (hR : R ≠ 0)
    (hΓ : ((S.ex p.A0 R, 1) : G × Gf) ∈ Γ) (hW : w.W (S.ex p.A0 R) = 1)
    (β g : AutomorphicCohomology.Frm G Gf ι δ) (hβ : AutomorphicCohomology.Form w Γ L β) (hg : AutomorphicCohomology.Form w Γ L g) (dg : AutomorphicCohomology.dExt w g = 0)
    (hzg : ∀ x, (contr p.a ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ g x = 0)
    (hgβ : ∀ x, (contr p.a ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ AutomorphicCohomology.dExt w β x = g x) : AutomorphicCohomology.IsExactForm w Γ L g := by
  obtain ⟨D, hD, -, -, -, -, hmain⟩ := hF G A ι κ Gf δ S w hLG p
  obtain ⟨-, hmain⟩ := hmain Γ L fun γ _ => hp.top γ.1
  have d0 : AutomorphicCohomology.dExt w (0 : AutomorphicCohomology.Frm G Gf ι δ) = 0 := by
    funext x; simp [AutomorphicCohomology.dExt, AutomorphicCohomology.rightDerivative, Pi.zero_def, ← Pi.zero_def, Matrix.mulVec_zero]
  have h0 : ∀ t, AutomorphicCohomology.htpy w p D t g = 0 := fun t => by
    funext x
    simp only [AutomorphicCohomology.htpy, pull_eq hp hD, contractFlowGenerator_eq hp, hzg, Matrix.mulVec_zero, intervalIntegral.integral_zero, Pi.zero_apply]
  have hconst : ∀ t, AutomorphicCohomology.pull w p D t g = g := fun t => by
    have e := (hmain g t hg).2.2.2
    have hh : AutomorphicCohomology.htpy w p D t (AutomorphicCohomology.dExt w g) = 0 := by
      funext x
      simp [AutomorphicCohomology.htpy, pull_eq hp hD, contractFlowGenerator_eq hp, dg]
    rw [h0, hh, d0, add_zero] at e
    exact sub_eq_zero.1 e.symm
  have e := (hmain β R hβ).2.2.2
  have hh : AutomorphicCohomology.htpy w p D R (AutomorphicCohomology.dExt w β) = (R : ℂ) • g := by
    funext x
    have ec : AutomorphicCohomology.contractFlowGenerator p (AutomorphicCohomology.dExt w β) = g := by rw [contractFlowGenerator_eq hp]; exact funext hgβ
    simp only [AutomorphicCohomology.htpy, ec, hconst, intervalIntegral.integral_const, sub_zero]
    rw [Pi.smul_apply, Complex.coe_smul]
  rw [hh, pull_per hp hD w Γ R hΓ hW β hβ.1.inv, sub_self] at e
  have hf := (hmain β R hβ).2.1
  obtain ⟨hlin, -⟩ := hC G A ι κ Gf δ S w hLG Γ L
  obtain ⟨h1, h2, -⟩ := hlin (AutomorphicCohomology.htpy w p D R β) (AutomorphicCohomology.htpy w p D R β) (-(R : ℂ)⁻¹ - 1) hf hf
  refine ⟨_, h1, h2.trans ?_⟩
  rw [eq_neg_of_add_eq_zero_left e]
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR
  funext x q
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  field_simp
  ring
omit hp

theorem repr_op {g : Glob G Gf} (P : AutomorphicCohomology.ExteriorContractionOperators.Mx ι) (c : Finset ι × δ → g.π.E) (f : AutomorphicCohomology.Frm G Gf ι δ)
    (h : ∀ q, Repr g (c q) fun x => f x q) (q : Finset ι × δ) :
    Repr g (AutomorphicCohomology.ExteriorContractionOperators.op P c q) fun x => ((complexify₂ P ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ f x) q := by
  have e : AutomorphicCohomology.ExteriorContractionOperators.op P c q = ∑ r, (complexify₂ P ⊗ₖ (1 : Matrix δ δ ℂ)) q r • c r := by
    simp [AutomorphicCohomology.ExteriorContractionOperators.op, matrixTensorOperator]
  rw [e]
  exact LocallySymmetricDeRham.NearUniformOrthogonality.repr_sum Finset.univ _ h

theorem contr_eq_cpx_ez_transpose (z : ι → ℝ) : contr z = complexify₂ (AutomorphicCohomology.ExteriorContractionOperators.ez z)ᵀ := by
  ext P Q
  simp only [contr, AutomorphicCohomology.ExteriorContractionOperators.ez, complexify₂, Matrix.map_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← UnitaryBaseChange.eps_map Complex.ofRealHom i]
  rfl

theorem contr_kronecker_mulVec_twice_eq_zero (z : ι → ℝ) (v : Finset ι × δ → ℂ) :
    (contr z ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ ((contr z ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ v) = 0 := by
  have h : contr z * contr z = 0 := by
    set C := contr z * contr z with hC
    have e : C + C = 0 := by
      rw [hC]
      simp only [contr, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [mul_comm (z i : ℂ), ← smul_add, ← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.transpose_add,
        UnitaryBaseChange.eps_eps, Matrix.transpose_zero, smul_zero]
    rwa [← two_smul ℂ, smul_eq_zero, or_iff_right (two_ne_zero : (2 : ℂ) ≠ 0)] at e
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, h, Matrix.zero_kronecker, Matrix.zero_mulVec]
end ArtinGaloisProofs.HarmonicClassKunneth
