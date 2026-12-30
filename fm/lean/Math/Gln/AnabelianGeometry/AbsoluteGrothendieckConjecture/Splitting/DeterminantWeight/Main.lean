import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.DeterminantWeight.Coordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.RadicalRank.FormAtTorsionPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointOrthogonality.WeightOrthogonality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.DeterminantWeightStatement
namespace AbsoluteGrothendieck.WeightTowerSplitting.Det3
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.L0 (chi)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas AbsoluteGrothendieck.WeightTowerSplitting.Pt AbsoluteGrothendieck.WeightTowerSplitting.Det2
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem determinant_weight_on_stable_cycles : Dp_Cut p := by
  intro A act U N T s ⟨hA, hA0, _, hsym, _, hP⟩ ζ hζ hζ1 k M H oH hk hd hJ hM
  have hp : p ≠ 2 := by have := hA0.1.1.1; omega
  obtain ⟨n, hn⟩ := id hζ
  obtain ⟨m, a, w, I, hE, hind, hsp, hcard, hann, -, hpos⟩ := hP ζ hζ
  simp only [if_neg hζ1, add_zero] at hcard
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 (hJ (rhoz_mem_Jz A hA ζ))
  have hρ : c ᵥ* Matrix.of k = A.ρz ζ := by rw [← hc, vecMul_eq_sum]; rfl
  obtain ⟨r0, h0⟩ := Function.ne_iff.1 (rhoz_ne_zero A hA hζ hζ1)
  obtain ⟨ι, hι, hI, hX⟩ := exists_coordinates_det_ne_zero k hk _ _ c hρ r0 h0 a (fun i => (hE i).1) hd hind hsp I fun x hx =>
    (hann x).1 fun z hz => by
      obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 (hJ hz)
      simp [dotProduct_sum, dotProduct_smul, hx]
  set X : Matrix (Fin (2 * neg s + 1)) (Fin (2 * neg s + 1)) ℂ_[p] := Matrix.of fun l j =>
    (Fin.cons (k l r0) (fun j => a (ι j) ⬝ᵥ k l) : Fin (2 * neg s + 1) → ℂ_[p]) j with hXd
  choose G oG _ hG using fun i => (hE i).2
  obtain ⟨K, oK, lK, hK⟩ := AbsoluteGrothendieck.OpenSubgroupModule.Sen.exists_open_subgroup_congruenceLevel hA0.1.1 (n + 1)
  obtain ⟨H4, o4, f4⟩ := pt_fix hp A.h n
  refine ⟨∑ j, w (ι j), H ⊓ K ⊓ H4 ⊓ ⨅ i, G i, X.det⁻¹, sum_weights_le_neg w s hsym hcard ι hι fun i hi => hpos i (hI i hi),
    ((oH.inter oK).inter o4).inter ?_, inv_ne_zero hX, fun σ hσ => ?_⟩
  · show IsOpen ((⨅ i, G i : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p))
    rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite oG
  obtain ⟨⟨⟨h1, h2⟩, h4⟩, h5⟩ := hσ
  have h5' : ∀ i, σ ∈ G i := Subgroup.mem_iInf.1 h5
  have hχ : chi p (σ : padicAbsGaloisGroup p) ≠ 0 := AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂.chi_inertia_ne_zero₂ p σ
  let φ : ℂ_[p] →+* ℂ_[p] := MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] (σ : padicAbsGaloisGroup p)
  have hφ : ∀ x, (σ : padicAbsGaloisGroup p) • x = φ x := fun _ => rfl
  have fζ : ∀ f, φ (ev p ζ f) = ev p ζ f := f4 σ h4 ζ hn
  have hdot : ∀ x y : Fin A.R → ℂ_[p], φ (x ⬝ᵥ y) = (fun r => φ (x r)) ⬝ᵥ fun r => φ (y r) := pt_smul_dot _
  have hcyc : ∀ l, A.dz ζ ⬝ᵥ (fun r => φ (k l r)) = 0 := fun l => by
    have e := hdot (A.dz ζ) (k l)
    rw [hd, map_zero] at e
    rw [show (fun r => φ (A.dz ζ r)) = A.dz ζ from funext fun r => fζ _] at e
    exact e.symm
  have hM' : ∀ l, (U σ).map (ev p ζ) *ᵥ (fun r => φ (k l r)) = ∑ j, M σ l j • k j := hM σ h1
  have hU : (U σ).map (ev p ζ) *ᵥ A.ρz ζ = chi p (σ : padicAbsGaloisGroup p) • A.ρz ζ := by
    have e := congrArg (fun v r => ev p ζ (v r)) (hA0.2.2.1 σ (lK h2))
    simp only [auxiliaryActionDatum] at e
    rw [pt_ev_mulVec hζ] at e
    simp only [pt_ev_sub hn (hK σ h2)] at e
    refine e.trans (funext fun r => ?_)
    rw [Pi.smul_apply, smul_eq_mul, ← torsionEvalHom_apply hζ, map_mul, torsionEvalHom_apply, torsionEvalHom_apply, ap_ev_C hζ,
      show SenOperatorDepthTwo.Top.padicIntToComplexPadic p (inertiaCyclotomicCharVal p σ) = chi p (σ : padicAbsGaloisGroup p) from AbsoluteGrothendieck.FreeProPHodgeTateWeights.padicIntToCp_eq_algebraMap p _]
    rfl
  have hfρ : ∑ l, φ (c l) • (fun r => φ (k l r)) = A.ρz ζ := funext fun r => by
    have e := congrArg φ (congrFun hc r)
    rw [show φ (A.ρz ζ r) = A.ρz ζ r from fζ _] at e
    rw [← e]
    simp [Finset.sum_apply, map_sum]
  have hXφ : (X.map φ).det = φ X.det := (RingHom.map_det φ X).symm
  have hne : φ X.det ≠ 0 := (map_ne_zero φ).2 hX
  have key := det_eq_mul_prod_mul_det (X.map φ) (M σ * X) (by rw [hXφ]; exact hne) (fun j => chi p (σ : padicAbsGaloisGroup p) ^ w (ι j))
    (fun l j => by
      have e := hG (ι j) σ (h5' _) _ (hcyc l)
      rw [← dotProduct_mulVec, hM', dotProduct_sum] at e
      simp only [hφ, ← hdot, dotProduct_smul, smul_eq_mul] at e
      simpa [mul_apply, hXd] using e)
    (fun l => φ (c l)) (A.ρz ζ r0) (chi p (σ : padicAbsGaloisGroup p)) h0
    (by rw [← hfρ]; simp [vecMul, dotProduct, hXd, Finset.sum_apply])
    (fun j => by
      have e := congrArg φ (hE (ι j)).1
      rw [← hc, dotProduct_sum, map_zero, map_sum] at e
      show ∑ l, φ (c l) * (X.map φ) l j.succ = 0
      refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) e
      simp [hXd, dotProduct_smul])
    (by
      have e := congrFun hU r0
      rw [← hfρ, mulVec_sum] at e
      simp only [mulVec_smul, hM'] at e
      rw [hfρ] at e
      simpa [vecMul, dotProduct, mul_apply, hXd, Finset.sum_apply] using e)
  have hz : ∏ j, chi p (σ : padicAbsGaloisGroup p) ^ w (ι j) = chi p (σ : padicAbsGaloisGroup p) ^ ∑ j, w (ι j) := by
    induction (Finset.univ : Finset (Fin (2 * neg s))) using Finset.induction_on with
    | empty => simp
    | insert j t hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ hχ]
  rw [det_mul, hXφ, hz] at key
  rw [hφ, map_inv₀, zpow_add_one₀ hχ]
  field_simp
  linear_combination key

end
end AbsoluteGrothendieck.WeightTowerSplitting.Det3
