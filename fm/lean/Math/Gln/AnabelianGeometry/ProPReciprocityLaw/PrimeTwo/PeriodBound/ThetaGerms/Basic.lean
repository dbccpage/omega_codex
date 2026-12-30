import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.ChartStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.CrystallineComparison.HeatEquation
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Dictionary
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.FrameShape
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.ClassicalPropertiesProofs
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.LevelInvertible

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc

open Filter Topology Matrix MvPowerSeries MumfordTateTateForms.LG ProP.Family
open ProP.Count (Mat)
open ProP.Comparison (HasTaylor hasTaylor hasTaylor_apply)
open Complex (I)
open MumfordTateTateForms (tc)

variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {Z : LevelRing.Lin n g} {c : Fin g → ℕ}
  {v : Fin n → ℂ}

namespace Germs

theorem eq_of_eq_on_real {f f' : (Fin n → ℂ) → ℂ} (hf : ∀ z, AnalyticAt ℂ f z)
    (hf' : ∀ z, AnalyticAt ℂ f' z) (h : ∀ x, f (MumfordTateTateForms.rc x) = f' (MumfordTateTateForms.rc x)) (z) : f z = f' z := by
  let line (t : ℂ) (i) : ℂ := (z i).re + (z i).im * t
  have an (t) : AnalyticAt ℂ line t := .pi fun i => by fun_prop
  have real : Tendsto Complex.ofReal (𝓝[≠] 0) (𝓝[≠] 0) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun _ => Complex.ofReal_ne_zero.2
  have := AnalyticOnNhd.eq_of_frequently_eq (fun t _ => (hf _).comp (an t)) (fun t _ => (hf' _).comp (an t))
    (real.frequently (.of_forall fun t => by
      have e : line t = MumfordTateTateForms.rc fun i => (z i).re + (z i).im * t := by ext; simp [line, MumfordTateTateForms.rc]
      simp only [Function.comp_apply, e, h]))
  simpa [line] using congrFun this I

theorem map_riemannForm {R A : Type} [Ring R] [Ring A] (φ : R →+* A) :
    (riemannForm R g).map φ = riemannForm A g := by
  simp [riemannForm, ← submatrix_map, fromBlocks_map, Matrix.map_neg]

theorem thetaGerm_zero_label (Ω : Mat g ℂ) (N β) :
    thetaGerm Ω N 0 β = complexWeyl (fun i => (β i : ℕ) / 4) (complexTheta Ω) := by
  ext u
  simp [thetaGerm, complexWeyl, ← Pi.zero_def]

theorem thetaGerm_real (Ω : Mat g ℂ) (N β x) : thetaGerm Ω N 0 β (MumfordTateTateForms.rc x) = coord Ω x β := by
  rw [thetaGerm_zero_label, complexWeyl, coord, ← map_riemannForm Complex.ofRealHom]
  congr 1
  · simp [dotProduct, mulVec, MumfordTateTateForms.rc]
  · simp [complexTheta, theta, MumfordTateTateForms.rc]

theorem thetaGerm_eq_weyl (Ω : Mat g ℂ) (N m β) :
    thetaGerm Ω N m β = complexWeyl (MumfordTateTateForms.rq N (8 • m)) (thetaGerm Ω 1 0 β) := by
  rw [thetaGerm_zero_label, thetaGerm]
  congr 1
  ext i
  simp [MumfordTateTateForms.rq]

theorem thetaGerm_apply_zero (Ω : Mat g ℂ) (N m β) : thetaGerm Ω N m β 0 = torsionPoint Ω N m β := by
  have e : MumfordTateTateForms.rq N (8 • m) = MumfordTateTateForms.rc fun i => 8 * m i / N := by ext; simp [MumfordTateTateForms.rq, MumfordTateTateForms.rc]
  rw [thetaGerm_eq_weyl, e]
  simp [complexWeyl, thetaGerm_real, torsionPoint]

theorem torsionPoint_zero (Ω : Mat g ℂ) (N) : torsionPoint Ω N 0 = null Ω := by
  simp [torsionPoint, null, ← Pi.zero_def]

theorem analyticAt_germ {Ω : Mat g ℂ} (h : IsPeriodMatrix Ω) (N m β u) :
    AnalyticAt ℂ (thetaGerm Ω N m β) u :=
  Two.Comparison.analyticAt_thetaGerm (Ω := fun _ => Ω) h (fun _ _ => analyticAt_const) analyticAt_id N m β

theorem analyticAt_mulVec {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℂ) (u) : AnalyticAt ℂ (M *ᵥ ·) u :=
  M.mulVecLin.toContinuousLinearMap.analyticAt u

theorem hasTaylor_thetaJet {Ω : Mat g ℂ} (h : IsPeriodMatrix Ω) (T N m β) :
    HasTaylor (fun u => thetaGerm Ω N m β (T *ᵥ u)) (thetaJet Ω T N m β) :=
  hasTaylor ((analyticAt_germ h N m β _).comp (analyticAt_mulVec T 0))

theorem constantCoeff_thetaJet {Ω : Mat g ℂ} (h : IsPeriodMatrix Ω) (T N m β) :
    constantCoeff (thetaJet Ω T N m β) = torsionPoint Ω N m β := by
  rw [(hasTaylor_thetaJet h T N m β).constantCoeff_eq, mulVec_zero, thetaGerm_apply_zero]

theorem periodMatrix_mulVec_castAdd₂ (u k) :
    (((2 * Real.pi * I : ℂ) • Φ.per v) *ᵥ u) (Fin.castAdd g k) = (Φ.P v *ᵥ u) k := by
  simp only [mulVec, dotProduct, period_eq_two_pi_I_mul_periodMatrix, Matrix.smul_apply, smul_eq_mul]

theorem periodMatrix_mulVec_natAdd (u k) :
    (((2 * Real.pi * I : ℂ) • Φ.per v) *ᵥ u) (Fin.natAdd g k) = (Φ.η v *ᵥ u) k := by
  simp only [mulVec, dotProduct, eta_eq_two_pi_I_mul_periodMatrix, Matrix.smul_apply, smul_eq_mul]

theorem form_mulVec (T E : Mat n ℂ) (x u) : (T *ᵥ x) ⬝ᵥ E *ᵥ T *ᵥ u = x ⬝ᵥ (Tᵀ * E * T) *ᵥ u := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]

theorem legendre (pre : LevelRing.Pre Φ) (hv : v ∈ Φ.T) (x u) :
    (Φ.η v *ᵥ u) ⬝ᵥ (Φ.P v *ᵥ x) - (Φ.η v *ᵥ x) ⬝ᵥ (Φ.P v *ᵥ u) =
      2 * Real.pi * I * (x ⬝ᵥ riemannForm ℂ g *ᵥ u) := by
  have h := form_mulVec ((2 * Real.pi * I : ℂ) • Φ.per v) (MumfordTateTateForms.StandardAlternatingMatrix₂ ℂ g) x u
  rw [(pre.dom.2.2 v hv).2, standardRiemannForm_eq_riemannForm, Two.Comparison.riemannForm_eq,
    smul_mulVec _ (riemannForm ℂ g), dotProduct_smul, dotProduct_comm,
    dotProduct_comm (Two.Comparison.topCharacteristic₂ _)] at h
  refine Eq.trans ?_ h
  simp only [dotProduct, Two.Comparison.topCharacteristic_apply, Two.Comparison.bottom_apply, periodMatrix_mulVec_castAdd₂,
    periodMatrix_mulVec_natAdd]

end Germs

open Germs in
theorem germsInChart : GermsInChart := by
  intro K₀ n g Φ Z c l _ hS hF
  have pre := (LevelRing.preRow _ _ _ Φ Z c l hS hF).1
  obtain ⟨β, ν, _, _, hν, -, shape⟩ := LevelRing.shapeRow_of LevelRing.stk _ _ _ Φ Z c hS pre
  refine ⟨β, ν, hν, fun v hv => ⟨(shape v hv).1, fun N m i u => ?_⟩⟩
  have an (x) : AnalyticAt ℂ (Φ.Ψ i · v 0) x := by
    simp only [Raw.Ψ, add_zero]
    refine .mul (ContDiffAt.analyticAt ?_)
      ((hF.an.2.2 i (v, Φ.P v *ᵥ x) ⟨hv, trivial⟩).comp₂ analyticAt_const (analyticAt_mulVec (Φ.P v) x))
    simp only [dotProduct, mulVec, Pi.smul_apply]
    fun_prop
  have origin := eq_of_eq_on_real (f' := fun x => ν v * thetaGerm (Z v) 1 0 (β i) x) an
    (fun x => analyticAt_const.mul (analyticAt_germ (hS.sieg v hv).1 ..)) fun x => by
      rw [(shape v hv).2.2.2.2.2.1, thetaGerm_real, x0_eq_coord]
  rw [thetaGerm_eq_weyl, complexWeyl, mul_left_comm, ← origin, add_comm u]
  generalize MumfordTateTateForms.rq N (8 • m) = x
  simp only [Raw.Ψ, ← mul_assoc, ← Complex.exp_add, add_zero, mulVec_add]
  congr 2
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_eq_mul]
  linear_combination -legendre pre hv x u / 2

namespace Germs

section series
variable {A B : Type} [CommRing A] [CommRing B] (M : Mat (g + g) A) (f : MvPowerSeries (Fin g) A)

def rowForm (i : Fin (g + g)) : MvPowerSeries (Fin (g + g)) A := ∑ j, C (M i j) * X j

theorem hasSubst_rowForm : HasSubst fun k : Fin g => rowForm M (k.castAdd g) :=
  hasSubst_of_constantCoeff_zero fun _ => by simp [rowForm]

theorem map_rowForm (φ : A →+* B) (i) : (rowForm M i).map φ = rowForm (M.map φ) i := by simp [rowForm]

variable [Algebra ℚ A] [Algebra ℚ B]

def gaussForm : MvPowerSeries (Fin (g + g)) A :=
  C (algebraMap ℚ A (-2⁻¹)) * ∑ k : Fin g, rowForm M (k.natAdd g) * rowForm M (k.castAdd g)

theorem hasSubst_gaussForm : HasSubst fun _ : Unit => gaussForm M :=
  hasSubst_of_constantCoeff_zero fun _ => by simp [gaussForm, rowForm]

def frameJet : MvPowerSeries (Fin (g + g)) A :=
  subst (fun _ => gaussForm M) (PowerSeries.exp A) * subst (fun k : Fin g => rowForm M (k.castAdd g)) f

theorem map_frameJet (φ : A →+* B) : (frameJet M f).map φ = frameJet (M.map φ) (f.map φ) := by
  rw [frameJet, map_mul, map_subst (hasSubst_gaussForm M), map_subst (hasSubst_rowForm M),
    show MvPowerSeries.map φ (PowerSeries.exp A) = _ from PowerSeries.map_exp φ]
  simp only [frameJet, gaussForm, map_mul, map_sum, map_rowForm, RingHom.map_rat_algebraMap]

theorem frameJet_smul (a : A) : frameJet M (a • f) = a • frameJet M f := by
  rw [frameJet, subst_smul (hasSubst_rowForm M), mul_smul_comm, frameJet]

def frameJetCoeffPolynomial (d : Fin (g + g) →₀ ℕ) : MvPolynomial (Fin (g + g) × Fin (g + g) ⊕ (Fin g →₀ ℕ)) ℚ :=
  coeff d (frameJet (of fun i j => .X (.inl (i, j))) fun α => .X (.inr α))

theorem coeff_frameJet (d) : coeff d (frameJet M f) =
    MvPolynomial.aeval (Sum.elim (fun s => M s.1 s.2) (coeff · f)) (frameJetCoeffPolynomial d) := by
  rw [frameJetCoeffPolynomial, ← AlgHom.coe_toRingHom, ← coeff_map]
  refine Eq.trans ?_ (congrArg (coeff d) (map_frameJet ..).symm)
  have e := MvPolynomial.aeval_X (R := ℚ) (Sum.elim (fun s : _ × _ => M s.1 s.2) (coeff · f))
  refine congrArg (coeff d) (congrArg₂ (fun M f => frameJet (A := A) M f) (Matrix.ext fun i j => ?_)
    (MvPowerSeries.ext fun α => ?_))
  exacts [(e (.inl (i, j))).symm, (e (.inr α)).symm]

theorem coeff_frameJet_mem (R : Subalgebra ℚ A) (hM : ∀ i j, M i j ∈ R) (hf : ∀ α, coeff α f ∈ R) (d) :
    coeff d (frameJet M f) ∈ R := by
  rw [coeff_frameJet]
  exact MvPolynomial.eval₂_mem (fun _ _ => R.algebraMap_mem _) (Sum.rec (fun _ => hM _ _) hf)

end series

theorem hasTaylor_exp : HasTaylor (fun z : Unit → ℂ => Complex.exp (z ())) (PowerSeries.exp ℂ) := by
  have h := hasTaylor (hasTaylor_apply ()).analyticAt.cexp'
  refine ⟨h.1, PowerSeries.exp_unique_of_derivative_eq_self ((h.hasTaylor_pderiv ()).unique h (.of_forall fun z => ?_))
    (h.constantCoeff_eq.trans Complex.exp_zero)⟩
  simp [MumfordTateTateForms.partialDerivAt, (hasFDerivAt_apply (𝕜 := ℂ) () z).cexp.fderiv]

theorem hasTaylor_rowForm (M : Mat (g + g) ℂ) (i) : HasTaylor (fun u => (M *ᵥ u) i) (rowForm M i) :=
  .sum .univ fun j => (hasTaylor_apply j).const_mul (M i j)

theorem hasTaylor_frameJet (M : Mat (g + g) ℂ) {F : (Fin g → ℂ) → ℂ} {f} (h : HasTaylor F f) :
    HasTaylor (fun u => Complex.exp (-(∑ k : Fin g, (M *ᵥ u) (k.natAdd g) * (M *ᵥ u) (k.castAdd g)) / 2) *
      F fun k => (M *ᵥ u) (k.castAdd g)) (frameJet M f) := by
  have row := hasTaylor_rowForm M
  have form := (HasTaylor.sum .univ fun k : Fin g => (row (k.natAdd g)).mul (row (k.castAdd g))).const_mul
    (algebraMap ℚ ℂ (-2⁻¹))
  refine ((hasTaylor_exp.comp (fun _ => form) (by ext; simp)).mul
    (h.comp (fun k => row (k.castAdd g)) (by ext; simp))).congr (.of_forall fun u => ?_)
  simp [div_eq_inv_mul]

end Germs

open Germs in
theorem jetsInChart [Fact l.Prime] (hS : LevelRing.Std Φ Z c) (hF : Φ.Fam l) :
    ∃ (β : Φ.ι ≃ Quarter g) (ν : Fn n), AnalyticOnNhd ℂ ν Φ.T ∧ ∀ v ∈ Φ.T, ν v ≠ 0 ∧
      (∀ N m i, ν v * torsionPoint (Z v) N m (β i) = Φ.Y N m i v) ∧
      ∀ T N m i, ν v • thetaJet (Z v) T N m (β i) =
        frameJet ((2 * Real.pi * I : ℂ) • Φ.per v * T) (tc (Φ.Ψ i (MumfordTateTateForms.rq N (8 • m)) v)) := by
  obtain ⟨β, ν, hν, h⟩ := germsInChart _ _ _ Φ Z c l hS hF
  refine ⟨β, ν, hν, fun v hv => ⟨(h v hv).1, fun N m i => ?_, fun T N m i => ?_⟩⟩
  · rw [← thetaGerm_apply_zero, (h v hv).2]
    simp [Raw.Y]
  rw [smul_eq_C_mul]
  refine ((hasTaylor_thetaJet (hS.sieg v hv).1 ..).const_mul _).unique
    (hasTaylor_frameJet _ (hasTaylor (analyticOnNhd_flatTheta_univ hF i _ hv 0 trivial))) (.of_forall fun u => ?_)
  simp only [(h v hv).2, ← mulVec_mulVec, periodMatrix_mulVec_castAdd₂, periodMatrix_mulVec_natAdd, dotProduct]

theorem Germs.coeff_taylorSeries_chartTheta (hv : v ∈ Φ.T) (N m i α) : coeff α (tc (Φ.Ψ i (MumfordTateTateForms.rq N (8 • m)) v)) =
    ((∏ k, (α k).factorial : ℕ) : ℂ)⁻¹ * dz Φ N m i α ⟨v, hv⟩ :=
  (inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (by positivity)) _).symm

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc
