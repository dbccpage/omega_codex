import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.IdempotentColumns
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.PolydiscRestriction

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Lg
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Rho AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.UniformSenBounds.Core AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Ti Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z) {L : LeafData s.S}
  {Y : leafFunctionData s.S L} {n : ℕ} (hn : L.n0 ≤ n) {D : senModuleData s.S L Y}
  {C C' : Matrix (Fin D.R) (Fin D.R) s.S.PS} {N : leafBundle s.S L Y} {eqv : Fin N.B.n ≃ Fin (D.R + D.R)}

theorem idempotent_col_mem_sections_atEveryPrime (N : leafBundle s.S L Y) (n : ℕ) (b : Fin N.B.n) :
    (fun a => N.B.e (Y.rho n) a b) ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n) :=
  ⟨fun a => N.B.e_mem _ (Y.rho_mem n) a b,
    funext fun a => congrFun (congrFun (N.B.e_idem _ (Y.rho_mem n)) a) b⟩
include hn

theorem mem_subbundleTowerSections_of_mem_sections_atEveryPrime {v : Fin N.B.n → s.S.PS} (hv : v ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n)) :
    (fun a => Y.jt n (v a)) ∈ subbundleTowerSections N n (N.B.e (Y.rho n)) :=
  ⟨fun a => Y.levelRestriction_mem₂ n hn _ (hv.1 a), funext fun a => by
    rw [← polydisc_jt_mulVec Y hn _ _ (N.B.e_mem _ (Y.rho_mem n)) hv.1, hv.2]⟩

theorem supNorm_leafCoord_atEveryPrime : s.S.snorm (Y.jt n Y.sF) = ‖s.S.vr‖ * (p : ℝ) ^ n := by
  have hX : (MvPowerSeries.X 0 : s.S.PS) ∈ s.S.PolydiscTateAlgebra ⊤ :=
    ⟨MvPowerSeries.isRestricted_monomial _ _ _, fun _ => Subfield.mem_top _⟩
  have hC : (MvPowerSeries.C (((p : s.G.CC) ^ n)⁻¹) : s.S.PS) ∈ s.S.PolydiscTateAlgebra ⊤ :=
    ⟨MvPowerSeries.isRestricted_C _ _, fun _ => Subfield.mem_top _⟩
  have hg : s.S.gauss (MvPowerSeries.X 0) = ‖s.S.vr‖ :=
    AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_X (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_rad_pos s.S) 0
  rw [Y.levelRestriction_leafCoord n hn, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_mono s.S s.hN 0 (mul_mem hC hX),
    AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_C_mul₂, hg, norm_inv, norm_pow, s.G.norm_p, inv_pow, inv_inv, mul_comm]

theorem vectorSpectralNorm_idempotent_col_le_atEveryPrime (hRe : realizesInCoordinates D C C' N eqv) (k : Fin D.R) :
    vectorSpectralNorm s.S (firstCoordinates eqv fun a => Y.jt n (N.B.e (Y.rho n) a (eqv.symm (Fin.natAdd D.R k)))) ≤
      ‖s.S.vr‖ * (p : ℝ) ^ n := by
  refine Real.iSup_le (fun i => ?_) (by positivity)
  show s.S.snorm (Y.jt n (N.B.e (Y.rho n) (eqv.symm (Fin.castAdd D.R i)) _)) ≤ _
  rw [bundle_idempotent_apply_atEveryPrime s hRe, senBlockIdempotent_castAdd_natAdd, Matrix.smul_apply, Matrix.one_apply]
  split_ifs
  · rw [smul_eq_mul, mul_one, supNorm_leafCoord_atEveryPrime s hn]
  · rw [smul_zero, polydisc_jt_zero Y hn]
    refine (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.tate_snorm_le_qnorm s.S 0).trans ?_
    rw [AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.qnorm_zero]
    positivity

theorem planeRestriction_sum_smul_atEveryPrime {N' k : ℕ} (t : Finset (Fin N')) (f : Fin N' → s.S.PS) (W : Fin N' → Fin k → s.S.PS)
    (hf : ∀ j, f j ∈ tateAlgebraEqualRadius s.G.CC s.S.g (Y.rho n)) (hW : ∀ j a, W j a ∈ tateAlgebraEqualRadius s.G.CC s.S.g (Y.rho n))
    (a : Fin k) : rhoAtEveryPrime s n (Y.jt n ((∑ j ∈ t, f j • W j) a)) =
      ∑ j ∈ t, rhoAtEveryPrime s n (Y.jt n (f j)) * rhoAtEveryPrime s n (Y.jt n (W j a)) := by
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [polydisc_jt_sum Y hn _ _ fun j _ => mul_mem (hf j) (hW j a), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_mul, ← Y.jt_mul n hn _ (hf j) _ (hW j a)]

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Lg

end
