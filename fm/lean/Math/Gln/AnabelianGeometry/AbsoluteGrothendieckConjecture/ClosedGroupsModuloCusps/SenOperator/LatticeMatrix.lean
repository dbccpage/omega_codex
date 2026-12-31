import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.CocyclePrimitives
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.WeightForms

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.Sen AbsoluteGrothendieck.OpenSubgroupModule.Sec
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology
open AbsoluteGrothendieck.L0 (form chi toV)
open AbsoluteGrothendieck.T0 (LogarithmicVectorField WtF acZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem b0_form {h : ℕ} (f : padicRationalSpace p h →+ ℂ_[p]) (hf : Continuous f) (a : Fin h → ℤ_[p]) :
    f (toV p a) = form (fun i => f (Pi.single i 1)) a := by
  have h1 : f (toV p a) = ∑ i, (rankOneBaseCp p).ι (a i) * f (Pi.single i 1) :=
    AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single f hf (toV p a)
  rw [h1, sc_iota]
  rfl

theorem coe_latticeAction_eq_act {h : ℕ} {act : OpenInertiaAction p h}
    (hl : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1) (σ : padicInertiaSubgroup p)
    (a : Fin h → ℤ_[p]) : toV p (acZ p act σ a) = act σ (toV p a) := by
  have h1 : toV p a = ∑ i, ((a i : ℤ_[p]) : ℚ_[p]) • (Pi.single i 1 : padicRationalSpace p h) := by
    funext j
    simp [toV, Finset.sum_apply, Pi.single_apply]
  have h2 : ∀ i j, ((openActionMatrixEntry p act σ i j : ℤ_[p]) : ℚ_[p]) = act σ (Pi.single i 1) j := fun i j => by
    have hx : ‖act σ (Pi.single i 1) j‖ ≤ 1 := hl σ _ (fun k => by
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]) j
    exact congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) (dif_pos hx)
  rw [h1, map_sum]
  funext j
  simp only [toV, acZ, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← h2]
  exact map_sum (PadicInt.Coe.ringHom (p := p)) _ _ |>.trans (Finset.sum_congr rfl fun i _ => map_mul _ _ _)

theorem b0_form_single {h : ℕ} (c : Fin h → ℂ_[p]) (i : Fin h) : form c (Pi.single i 1 : Fin h → ℤ_[p]) = c i := by
  simp [form, Pi.single_apply, apply_ite (GaussFieldAbelConverse.zc p)]

theorem b0_form_sum {h n : ℕ} (μ : Fin n → ℂ_[p]) (cb : Fin n → Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) :
    form (∑ k, μ k • cb k) a = ∑ k, μ k * form (cb k) a := by
  simp only [form, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem b0_tate (hp : 3 ≤ p) {h : ℕ} {act : OpenInertiaAction p h} {cb : Fin h → Fin h → ℂ_[p]} {wb : Fin h → ℤ}
    (hli : LinearIndependent ℂ_[p] cb)
    (hw : ∀ k, ∀ σ ∈ act.G, ∀ a, form (cb k) (acZ p act σ a) =
      chi p (σ : padicAbsGaloisGroup p) ^ wb k * (σ : padicAbsGaloisGroup p) • form (cb k) a)
    {w : ℤ} {μ : Fin h → ℂ_[p]} (hc : WtF p act w (∑ k, μ k • cb k)) (k : Fin h) (hk : wb k ≠ w) : μ k = 0 := by
  obtain ⟨H, hH, hle, hc⟩ := hc
  refine sc_uniq hp hH (w := w - wb k) (sub_ne_zero.2 hk.symm) fun σ hσ => ?_
  have hχ : chi p (σ : padicAbsGaloisGroup p) ≠ 0 := by
    have : IsUnit (chi p (σ : padicAbsGaloisGroup p)) := (Units.isUnit _).map (GaussFieldAbelConverse.zc p)
    exact this.ne_zero
  set s : padicAbsGaloisGroup p := (σ : padicAbsGaloisGroup p) with hs
  have h1 := Fintype.linearIndependent_iff.1 hli
    (fun k => s⁻¹ • (μ k * chi p s ^ wb k - chi p s ^ w * s • μ k)) (funext fun i => by
      have h2 := hc σ hσ (Pi.single i 1)
      rw [b0_form_sum, b0_form_sum, sc_smul_sum] at h2
      simp only [hw _ σ (hle hσ), b0_form_single, sc_smul_mul] at h2
      have h3 : ∑ k, (μ k * chi p s ^ wb k - chi p s ^ w * s • μ k) * s • cb k i = 0 := by
        rw [Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h2
        rw [← h2]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have h4 := congrArg (fun x : ℂ_[p] => s⁻¹ • x) h3
      simp only [sc_smul_sum, sc_smul_zero] at h4
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← h4]
      exact Finset.sum_congr rfl fun _ _ => by rw [sc_smul_mul s⁻¹ _ (s • _), sc_inv_smul]) k
  have h5 := congrArg (fun x : ℂ_[p] => s • x) h1
  have h7 := sc_inv_smul s⁻¹ (μ k * chi p s ^ wb k - chi p s ^ w * s • μ k)
  rw [inv_inv] at h7
  simp only [h7, sc_smul_zero] at h5
  rw [sc_smul_zero, zpow_sub₀ hχ]
  have h6 : chi p s ^ wb k ≠ 0 := zpow_ne_zero _ hχ
  field_simp
  linear_combination -h5

variable {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem form_latticeAction_weight_one (hHT : openActionHodgeTateData p d e act c up) (j : Fin (d + 1)) (σ : padicInertiaSubgroup p) (hσ : σ ∈ act.G)
    (a : Fin (d + 1 + e) → ℤ_[p]) : form (fun i => c j (Pi.single i 1)) (acZ p act σ a) =
      chi p (σ : padicAbsGaloisGroup p) ^ (1 : ℤ) * (σ : padicAbsGaloisGroup p) • form (fun i => c j (Pi.single i 1)) a := by
  rw [← b0_form _ (hHT.2.2.1 j), ← b0_form _ (hHT.2.2.1 j), coe_latticeAction_eq_act hHT.1, hHT.2.2.2.2.2.1 σ hσ, zpow_one]
  rfl

theorem form_latticeAction_weight_zero (hHT : openActionHodgeTateData p d e act c up) (l : Fin e) (σ : padicInertiaSubgroup p) (hσ : σ ∈ act.G)
    (a : Fin (d + 1 + e) → ℤ_[p]) : form (fun i => up l (Pi.single i 1)) (acZ p act σ a) =
      chi p (σ : padicAbsGaloisGroup p) ^ (0 : ℤ) * (σ : padicAbsGaloisGroup p) • form (fun i => up l (Pi.single i 1)) a := by
  rw [← b0_form _ (hHT.2.2.2.1 l), ← b0_form _ (hHT.2.2.2.1 l), coe_latticeAction_eq_act hHT.1, hHT.2.2.2.2.2.2.1 σ hσ,
    zpow_zero, one_mul]
  rfl

theorem b0_lat (hp : 3 ≤ p) (hHT : openActionHodgeTateData p d e act c up) :
    ∃ N : Matrix (Fin (d + 1 + e)) (Fin (d + 1 + e)) ℂ_[p], Lat p act N ∧ N * N = N ∧
      (∀ j, N.mulVec (fun i => c j (Pi.single i 1)) = fun i => c j (Pi.single i 1)) ∧
      (∀ l, N.mulVec (fun i => up l (Pi.single i 1)) = 0) ∧
      ∀ t u, isLogHodgeTateDecomposition p d e c up t u → ∀ F, LogarithmicVectorField p N F = senDerivation₂ p d e c t F := by
  classical
  let cb : Fin (d + 1 + e) → Fin (d + 1 + e) → ℂ_[p] :=
    Fin.append (fun j i => c j (Pi.single i 1)) fun l i => up l (Pi.single i 1)
  let wb : Fin (d + 1 + e) → ℤ := Fin.append (fun _ => 1) fun _ => 0
  have hli : LinearIndependent ℂ_[p] cb := Fintype.linearIndependent_iff.2 fun μ hμ => by
    have h0 : (linearFormMatrix c up).mulVec μ = 0 := funext fun i => by
      have := congrFun hμ i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [Pi.zero_apply, ← this]
      show ∑ k, linearFormMatrix c up i k * μ k = _
      refine Finset.sum_congr rfl fun k _ => ?_
      induction k using Fin.addCases <;> simp [linearFormMatrix, appendedLinearForms, cb, mul_comm]
    have h1 := congrArg (linearFormMatrixInv c up).mulVec h0
    rw [Matrix.mulVec_mulVec, linearFormMatrixInv_mul_linearFormMatrix hHT, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact congrFun h1
  have hw : ∀ k, ∀ σ ∈ act.G, ∀ a, form (cb k) (acZ p act σ a) =
      chi p (σ : padicAbsGaloisGroup p) ^ wb k * (σ : padicAbsGaloisGroup p) • form (cb k) a := fun k => by
    induction k using Fin.addCases with
    | left j => simpa only [cb, wb, Fin.append_left] using form_latticeAction_weight_one hHT j
    | right l => simpa only [cb, wb, Fin.append_right] using form_latticeAction_weight_zero hHT l
  let B := basisOfLinearIndependentOfCardEqFinrank' cb hli (by simp)
  have hB : ∀ k, B k = cb k := fun k => by simp [B]
  let N := LinearMap.toMatrix' (B.constr ℂ_[p] fun k => (wb k : ℂ_[p]) • cb k)
  have hN : ∀ k, N.mulVec (cb k) = (wb k : ℂ_[p]) • cb k := fun k => by
    rw [LinearMap.toMatrix'_mulVec, ← hB, Module.Basis.constr_basis, hB]
  have hN1 : ∀ j, N.mulVec (fun i => c j (Pi.single i 1)) = fun i => c j (Pi.single i 1) := fun j => by
    simpa only [cb, wb, Fin.append_left, Int.cast_one, one_smul] using hN (Fin.castAdd e j)
  have hN0 : ∀ l, N.mulVec (fun i => up l (Pi.single i 1)) = 0 := fun l => by
    simpa only [cb, wb, Fin.append_right, Int.cast_zero, zero_smul] using hN (Fin.natAdd (d + 1) l)
  refine ⟨N, ⟨hp, hHT.1, fun a => (hHT.2.1 a).comp continuous_subtype_val,
    ⟨cb, wb, hli, fun k => ⟨act.G, act.G_open, le_rfl, hw k⟩⟩, fun w c' hc => ?_⟩, ?_, hN1, hN0,
    fun t u hL F => ?_⟩
  · obtain ⟨μ, rfl⟩ := sc_span hli c'
    rw [Matrix.mulVec_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : wb k = w
    · rw [Matrix.mulVec_smul, hN, hk, smul_comm]
    · rw [b0_tate hp hli hw hc k hk, zero_smul, smul_zero, Matrix.mulVec_zero]
  · refine Matrix.toLin'.injective (B.ext fun k => ?_)
    rw [hB, Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
    induction k using Fin.addCases with
    | left j => simp only [cb, Fin.append_left, hN1]
    | right l => simp only [cb, Fin.append_right, hN0, Matrix.mulVec_zero]
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    have h3 : ∀ i, logOneAddX₂ p i = ∑ j, C (c j (Pi.single i 1)) * t j + ∑ l, C (up l (Pi.single i 1)) * u l := hL
    have a1 : ∀ j, ∑ m, N i m * c j (Pi.single m 1) = c j (Pi.single i 1) := fun j => congrFun (hN1 j) i
    have a0 : ∀ l, ∑ m, N i m * up l (Pi.single m 1) = 0 := fun l => congrFun (hN0 l) i
    simp only [h3, mul_add, Finset.sum_add_distrib, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin (d + 1 + e))))]
    simp only [← Finset.sum_mul, ← map_sum, a1, a0, map_zero, zero_mul, Finset.sum_const_zero, add_zero]

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator
