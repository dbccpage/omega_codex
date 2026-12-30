import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Assembly.HypothesisDefs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.KuriharaHypotheses
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Normality
namespace ArtinSoluble.L.Rep
open R hiding Setting
open Polynomial Iwasawa
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D.toR} [X.Principal] {b : Bool} {θ : System D.K.toSubgroup (BoundaryRing D X.Λ)}
  {S : Set (Place p)}

namespace Minors
theorem H_probe_eq_map_of_isSys (h : IsSys X b θ) (q : D.Probe) (g : D.GK) : θ.H q.w = (X.H (g.1 • q.w)).map (algebraMap _ _) := by
  have h0 := q.notMem D.isGoodModulus_basePlaces
  have h1 : D.toΓ (g * q.φK * g⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]; exact q.toT_eq_one_of_mem_decomposition q.notMem_pPlaces q.isDeep.isFrob.mem_D
  have h2 (A : Type) [CommRing A] : D.branch A b (g * q.φK * g⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]; exact D.branch_Kω b (D.K1_le_Kω q.φ_mem_K1)
  rw [← h.normRel.H_smul _ h0 _ g.2, h.H_eq _ (mt (D.isGoodModulus_basePlaces.stable.smul_mem_iff g.2).1 h0) (q.isDeep.deep.smul g.2)
    (g * q.φK * g⁻¹) (q.isDeep.isFrob.smul g.2), h1, h2, map_one, Units.val_one, one_mul, C_1, one_mul, comp_X]

theorem map_heckePolynomial_auxiliaryPrime_eq_prod (hX : HeckeLaws X) (q : D.Probe) :
    (X.H q.w).map (Ideal.Quotient.mk X.𝔓) = ∏ j, (1 - C (X.θ (D.ξ j q.φ) : X.Λbar) * Polynomial.X) := by
  rw [hX.H_axis _ (q.notMem D.isGoodModulus_basePlaces) q.φK q.isDeep.isFrob, Slice.V_eq, D.V_K1 _ (g := q.φK) q.φ_mem_K1,
    LawsAux.charpolyRev_diagonal]
  rfl

theorem eval_one_H_probe_eq_zero (hX : HeckeLaws X) (q : D.Probe) (hs : ∀ g ∈ D.K.toSubgroup, X.H (g • q.w) = X.H q.w) : (X.H q.w).eval 1 = 0 := by
  have h0 := q.notMem D.isGoodModulus_basePlaces
  have hc := hX.H_c _ h0
  obtain ⟨n, hn, h⟩ := q.c_fixes
  have e : D.c • q.w = (D.c * n⁻¹ * D.c⁻¹) • q.w := by
    conv_rhs => rw [← Place.mem_D.1 h, ← mul_smul]
    congr 1; group
  rw [e, hs _ (D.conj_mem_K D.c_mem_F (inv_mem (D.N_le_K hn)))] at hc
  let _ : Invertible (1 : X.Λ) := invertibleOne
  have h1 := eval₂_reflect_mul_pow (RingHom.id X.Λ) 1 p _ (hX.H_natDegree _ h0)
  rw [hc] at h1
  by_contra hne
  have ha : (X.H q.w).coeff p = 1 := by simpa [hne] using h1
  have hξ : ∏ j, D.ξ j q.φ = 1 := by
    have : ∏ j, D.ξ j q.φ = (∏ j, D.ξ j q.φ)⁻¹ := by
      rw [← Finset.prod_inv_distrib, ← Equiv.prod_comp (Equiv.neg (ZMod p))]
      exact Finset.prod_congr rfl fun j _ => q.ξ_neg_φ j
    exact self_eq_inv.1 this
  have h2 := coeff_prod_of_natDegree_le (s := Finset.univ) (fun j : ZMod p => 1 - C (X.θ (D.ξ j q.φ) : X.Λbar) * Polynomial.X) 1
    (fun j _ => by compute_degree)
  rw [← map_heckePolynomial_auxiliaryPrime_eq_prod hX, Finset.card_univ, ZMod.card, mul_one, coeff_map, ha, map_one] at h2
  have h3 : (1 : X.Λbar) = -1 := by
    refine h2.trans ?_
    have : ∏ j, (X.θ (D.ξ j q.φ) : X.Λbar) = 1 := by rw [← Units.coe_prod, ← map_prod, hξ]; simp
    simp [coeff_one, Finset.prod_neg, this, D.p_odd.neg_one_pow]
  have : Fact (2 < p) := ⟨by have := D.seven_le; omega⟩
  exact CharP.neg_one_ne_one X.Λbar p h3.symm

theorem derivative_eval_one_not_mem_of_simple (hX : HeckeLaws X) {y : D.Pt X.toSliceRing} {q : D.Probe} (h : D.Simple y q) :
    algebraMap X.Λbar _ (Ideal.Quotient.mk X.𝔓 ((X.H q.w).derivative.eval 1)) ∉ y.asIdeal := by
  have : Ideal.Quotient.mk X.𝔓 ((X.H q.w).derivative.eval 1) = -∏ j ∈ Finset.univ.erase 0, (1 - (X.θ (D.ξ j q.φ) : X.Λbar)) := by
    rw [← eval_one_map, ← derivative_map, map_heckePolynomial_auxiliaryPrime_eq_prod hX, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 0)]
    simp [q.ξ_zero_φ, eval_prod]
  rw [this, map_neg, neg_mem_iff, map_prod, Ideal.IsPrime.prod_mem_iff]
  rw [R.Setting.simple_iff] at h
  rintro ⟨j, hj, e⟩
  rw [map_sub, map_one] at e
  exact h j (Finset.ne_of_mem_erase hj) (sub_mem_comm_iff.1 e)

theorem aug_euler {K : Subgroup (𝔾 p)} {A : Type} [CommRing A] (θ : System K A) (w φ) : aug A _ (θ.euler S w φ) = (θ.H w).eval 1 := by
  rw [System.euler, ← aeval_algHom_apply]; simp

theorem π_algebraMap (a : X.Λ) : (boundaryRingReduction X).π (algebraMap _ _ a) =
    algebraMap (Iwasawa X.Λbar D.Γ) _ (algebraMap X.Λbar _ (Ideal.Quotient.mk X.𝔓 a)) := by
  rw [IsScalarTower.algebraMap_apply X.Λ (Iwasawa X.Λ D.Γ), boundaryRing_pi_algebraMap, SliceRing.reduction_π, mapCoeff_algebraMap]

theorem π_eval (hX : HeckeLaws X) (h : IsSys X b θ) {w} (hw : w ∉ D.pR) (hd : w.IsDeep D.K) {φ : D.GK} (hφ : w.IsFrob D.K φ) :
    (boundaryRingReduction X).π ((θ.H w).eval 1) = algebraMap _ _ (1 - (D.VΓ X.toSliceRing).twist (D.branch _ b) φ).det := by
  have : (1 - (D.VΓ X.toSliceRing).twist (D.branch _ b) φ).det =
      (X.V.twist (D.branch _ b) φ).charpolyRev.eval₂ (algebraMap X.Λbar _) (of X.Λbar (D.toΓ φ)) := by
    rw [LawsAux.eval₂_charpolyRev, ← Slice.twistBy_eq_Vtw]; rfl
  rw [this, MatRep.twist_apply, LawsAux.charpolyRev_smul, ← hX.H_axis w hw φ hφ, h.H_eq w hw hd φ hφ, eval_comp, eval₂_comp, eval_map,
    eval₂_map, hom_eval₂, hom_eval₂, eval_mul_X, eval_C, mul_one, eval₂_mul_X, eval₂_C, map_mul, map_mul, D.map_branch, D.map_branch,
    D.map_branch, Edge.coe_univ, boundaryRing_pi_algebraMap, SliceRing.reduction_π, mapCoeff_of]
  exact congrArg (eval₂ · _ _) (RingHom.ext π_algebraMap)
end Minors
open Minors

theorem IsSys.through (h : IsSys X b θ) (hX : HeckeLaws X) (hS : D.IsGoodModulus S) {x : PrimeSpectrum (BoundaryRing D X.Λbar)}
    (hx : D.MemOpenSet (under x)) {B : Type} [CommRing B] {f : Iwasawa (BoundaryRing D X.Λ) (Cl D.K.toSubgroup S) →+* B}
    (hf : ∀ r, (boundaryRingReduction X).π (aug _ _ r) ∉ x.asIdeal → IsUnit (f r)) {Q} (hQ : (⊤ : D.Layer).Splits Q)
    (hs : ∀ q ∈ Q, D.Simple (under x) q ∧ toCl _ S q.φK = 1) : θ.Through S (fun q : Q => q.1.toMarked) f := by
  have le : D.pR ⊆ S := Set.union_subset hS.pPlaces_subset hS.R_subset
  have hH (q : D.Probe) : θ.H q.w = (X.H q.w).map (algebraMap _ _) := by rw [H_probe_eq_map_of_isSys h q 1, OneMemClass.coe_one, one_smul]
  have h1 (q : Q) : f (of _ (cl D.K S q.1.φ)) = 1 := by
    rw [show cl D.K S q.1.φ = 1 from (cl_coe q.1.φK).trans (hs q q.2).2, map_one, map_one]
  refine ⟨⟨D.p_ne_two, D.K_complex, h.normRel.mono hS.toIsLevel le, .isRichPrimeClass_of_frobenius_mem (hx.rich_isHarmlessFrobenius le_rfl) hS.toIsLevel
    fun a ha haU q hq _ hw hk => hf _ ?_⟩, fun q => q.1.isDeep, fun q => q.1.notMem hS,
    fun q q' g hg e => Subtype.ext (hQ.distinct q q.2 q' q'.2 ⟨g, hg, e⟩), fun q => ?_, fun q => ?_⟩
  · let φ : D.GK := ⟨q.φ, hq.isFrob.1⟩
    let a' : D.GK := ⟨a, haU⟩
    have h1 : D.VΓ X.toSliceRing (a'⁻¹ * φ) = 1 :=
      (R.Setting.VΓ_isRep subset_rfl).ramKer (isLevel_pPlaces _).stable (ramKer_mono le_rfl hS.pPlaces_subset hk)
    have h2 : D.VΓ X.toSliceRing φ = D.VΓ X.toSliceRing a' := by rw [← mul_inv_cancel_left a' φ, map_mul, h1, mul_one]
    rw [aug_euler, π_eval hX h (fun k => hw (le k)) hq.deep (φ := φ) hq.isFrob, MatRep.twist_apply, h2]
    exact R.Setting.IsHarmlessFrobenius.det_notMem (g := a') ha (D.branch_sq _ _)
  · rw [System.apply_euler, h1, hH, eval_one_map, eval_one_map, eval_one_H_probe_eq_zero hX q.1 fun g hg => map_injective _
      (FaithfulSMul.algebraMap_injective X.Λ (BoundaryRing D X.Λ)) ((H_probe_eq_map_of_isSys h q.1 ⟨g, hg⟩).symm.trans (hH _)), map_zero, map_zero]
  · rw [System.apply_cofactor, h1, hH, derivative_map, derivative_map, eval_one_map, eval_one_map, neg_one_mul, IsUnit.neg_iff]
    refine hf _ ?_
    rw [AlgHom.commutes, Algebra.algebraMap_self_apply, π_algebraMap]
    exact derivative_eval_one_not_mem_of_simple hX (hs q q.2).1

end ArtinSoluble.L.Rep
