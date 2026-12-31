import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.WeightOneInjectivity.ConstantTermFixed
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.CuspClasses.CuspClassLemmas
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.WeightOneConstantTerms.Recovery
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.WeightOneConstantTerms.CuspDerivativeWeight


namespace AbsoluteGrothendieck.W83.WeightOneInjectivity₃
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.ConstantClassPlane.Lft AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.W83.Du AbsoluteGrothendieck.TowerFormsPoints.KY Matrix Topology Filter

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X}

theorem form_ab_eq_sum_constant_term_atEveryPrime (c : Fin M.h → ℂ_[p]) {v : X.F} (hv : v ∈ M.V) :
    form c (M.ab v) = ∑ r, form c (M.ab (M.b r)) * w1_eps_atEveryPrime M v r := by
  simp only [form, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : M.ab v i = _ := (AbsoluteGrothendieck.W82.Eg.sum_constantCoeff_foxDerivative_mul_atEveryPrime M hv (fun v => M.ab v i) (TowerFormsPoints.CU.isHom_ab_apply₅_atEveryPrime M i)).symm
  rw [h1, map_sum (GaussFieldAbelConverse.zc p), Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ => by
    rw [map_mul, w1_eps_atEveryPrime]
    ring

theorem tate_eq_zero_of_chi_mul_smul_eq_atEveryPrime (h : InAtEveryPrime p) (hp : 2 ≤ p) {n : ℕ} (G : GaussField₂ p n) (H : Subgroup (padicInertiaSubgroup p))
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (a : ℂ_[p])
    (ha : ∀ u ∈ H, chi p (u : padicAbsGaloisGroup p) * (u : padicAbsGaloisGroup p) • a = a) : a = 0 :=
  (map_eq_zero G.io).mp (TowerFormsPoints.twistedConjugationAction_holds₆_atEveryPrime p h.w hp n G H (G.io a) 1 hH fun σ u hu => ⟨0, 1, by decide, by
    rw [(hu 0).2.2.1, (hu 1).2.2.1, ← map_mul, ← map_mul, ha _ (hu 0).1, ha _ (hu 1).1]⟩)

theorem weightOne_mul_constantCoeff_eq_atEveryPrime (h : InAtEveryPrime p) (z : PtAtEveryPrime M) :
    w1_Y_atEveryPrime z * M.T.map (MvPowerSeries.constantCoeff (σ := Fin M.h) (R := ℂ_[p])) = w1_Y_atEveryPrime z := by
  classical
  have hp3 := two_le_prime_of_context_atEveryPrime₃ X
  obtain ⟨act, c, up, U, -, ⟨-, hD2, -, -, hD5⟩, hB, -, hGr⟩ := (((h.w.ex.2.2.2 X).2.2 M).2.2.2.2 z).2
  obtain ⟨-, H0, H1, n1, c', hG, -⟩ := id hB
  obtain ⟨H, N, v, w, hHo, hHle, hw, hsp, hv⟩ := exists_spanning_eigenvectors_weight_zero_one hG
  have hA : ∀ σ ∈ H, ∀ j r, (w1_Y_atEveryPrime z * constantTermMatrix (U σ)) j r =
      chi p (σ : padicAbsGaloisGroup p) * (σ : padicAbsGaloisGroup p) • w1_Y_atEveryPrime z j r := fun σ hσ j r => by
    have h0 := hGr.2.1 (hHle hσ)
    have h1 := hGr.2.2.2 ⟨σ, h0⟩ (hHle hσ) _ (M.b r).2 j
    have h2 : X.ρ ⟨σ, h0⟩ (M.b r) ∈ M.V := (hGr.2.2.1 ⟨σ, h0⟩ (hHle hσ) _).2 (M.b r).2
    refine Eq.trans ?_ ((form_ab_eq_sum_constant_term_atEveryPrime _ h2).symm.trans h1)
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r' _ => congrArg (w1_Y_atEveryPrime z j r' * ·) ?_
    have h3 := congrFun (hD5 ⟨σ, h0⟩ (hHle hσ) _ (M.b r).2) r'
    have h4 : M.D (M.b r) = Pi.single r 1 := hD2 r
    rw [w1_eps_atEveryPrime, h3]
    refine Eq.trans ?_ (constantCoeff_mulVec_substAction act σ (U σ) (M.D (M.b r)) r').symm
    rw [h4]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, apply_ite]
  have hl : ∀ l, (w1_Y_atEveryPrime z * M.T.map (MvPowerSeries.constantCoeff (σ := Fin M.h) (R := ℂ_[p]))) *ᵥ v l =
      w1_Y_atEveryPrime z *ᵥ v l := fun l => by
    rw [← Matrix.mulVec_mulVec, senOperator_origin_on_eigenvector_atEveryPrime hp3 h.jet hB H hHo (v l) (w l) fun σ hσ => hv σ hσ l, Matrix.mulVec_smul]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hw l) with h0 | h0
    · rw [h0, Nat.cast_zero, zero_smul]
      funext j
      refine (tate_eq_zero_of_chi_mul_smul_eq_atEveryPrime h hp3 z.G H hHo _ fun σ hσ => ?_).symm
      have h1 := congrFun (congrArg (w1_Y_atEveryPrime z *ᵥ ·) (hv σ hσ l)) j
      simp only [h0, pow_zero, one_smul, Matrix.mulVec_mulVec] at h1
      refine Eq.trans ?_ h1
      simp only [Matrix.mulVec, dotProduct, hA σ hσ, MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGalois_smul_def, map_sum, map_mul, Finset.mul_sum, mul_assoc]
      rfl
    · rw [h0, Nat.cast_one, one_smul]
  refine Matrix.ext_of_mulVec_single fun r => ?_
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).mp (hsp (Pi.single r 1))
  rw [← hμ]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hl]

theorem yC_eq_sum_weightOne_atEveryPrime (z : PtAtEveryPrime M) (w : Fin M.R → PowerSeries z.G.CC) (j : Fin (M.d + 1)) :
    yCAtEveryPrime z w j = ∑ r, z.G.io (w1_Y_atEveryPrime z j r) * W72.ev0 w r := by
  simp only [yCAtEveryPrime, yBAtEveryPrime, GaussField₂.frm, w1_Y_atEveryPrime, Matrix.of_apply, form, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by
    change _ * (_ * z.G.io (GaussFieldAbelConverse.zc p _)) = _
    ring

theorem sum_theta_mul_eq_coeff_one_atEveryPrime (z : PtAtEveryPrime M) (w : Fin M.R → PowerSeries z.G.CC) :
    ∑ j, z.G.θ j * yCAtEveryPrime z w j = PowerSeries.coeff 1 (dd z.β (fun r => M.ab (M.b r)) w) := by
  simp only [yC_eq_sum_weightOne_atEveryPrime, dd, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [PowerSeries.coeff_one_mul, map_sub, map_sub, Pr.constantCoeff_es₂, map_one, sub_self, mul_zero, zero_add]
  simp only [es, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PtAtEveryPrime.β, W72.ev0, w1_Y_atEveryPrime, Matrix.of_apply]
  simp [Finset.sum_mul, mul_assoc, PowerSeries.coeff_one]

end

end AbsoluteGrothendieck.W83.WeightOneInjectivity₃
