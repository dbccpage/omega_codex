import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineExtensions.FundamentalExactSequence
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.FrobeniusOnPeriodRings
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.ResidueDegrees

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped TensorProduct
open PadicHodge PadicHodge.G PadicHodge.W ArtinSoluble.P ArtinGalois.TateSenFontaineInputs Filter Topology

attribute [-instance] DworkFamily.St.instAlgebraPadicIntBdR DworkFamily.St.instCommRingBdR

namespace ArtinGaloisProofs.CrystallineDeRhamInclusion
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def tQ (k : ℕ) : Qp p ⊗[ℤ_[p]] BdRPlus p := (1 : Qp p) ⊗ₜ (tD p ^ k)

theorem isUnit_pQ_tQ (k : ℕ) : IsUnit (pQ (p := p) (tQ (p := p) k) : BdRScalarExtension p) := by
  change IsUnit (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p) (ιD (tD p ^ k)))
  refine IsUnit.map _ ?_
  rw [map_pow]
  exact ((tU p).isUnit).pow k

theorem one_tmul (a b : BdRPlus p) :
    ((1 : Qp p) ⊗ₜ[ℤ_[p]] a) * ((1 : Qp p) ⊗ₜ[ℤ_[p]] b) = (1 : Qp p) ⊗ₜ (a * b) :=
  (Algebra.TensorProduct.tmul_mul_tmul (R := ℤ_[p]) _ _ _ _).trans (by rw [one_mul])

theorem tQ_add_index (k l : ℕ) : tQ (p := p) (k + l) = tQ k * tQ l := by
  refine ((one_tmul _ _).trans ?_).symm
  rw [← pow_add]; rfl

theorem tmap_galois_tQ (g : Γ p) (k : ℕ) : algClosureTensorMap (σP g) (tQ (p := p) k) = (epsL g : Qp p) ^ k • tQ k := by
  obtain ⟨χ, hχ⟩ : ∃ χ : ℤ_[p], (epsL g : Qp p) = algebraMap ℤ_[p] (Qp p) χ := ⟨_, rfl⟩
  have e : σDp g (tD p ^ k) = (χ ^ k) • tD p ^ k := by
    rw [map_pow, galois_tBdRPlus, mul_pow, Algebra.smul_def, map_pow, hχ]
    exact congrArg (fun z => z ^ k * tD p ^ k) (algClosureToBdRPlus_padicInt χ)
  change ((1 : Qp p) ⊗ₜ[ℤ_[p]] (σDp g (tD p ^ k))) = _
  rw [e, ← TensorProduct.smul_tmul, tQ, TensorProduct.smul_tmul', hχ, ← map_pow, Algebra.smul_def]
  simp

theorem tens_rep (z : BdRScalarExtension p) : ∃ (k : ℕ) (u : Qp p ⊗[ℤ_[p]] BdRPlus p), pQ (p := p) u = pQ (p := p) (tQ k) * z := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul a y =>
    obtain ⟨k, u, hu⟩ := D_rep y
    refine ⟨k, a ⊗ₜ u, ?_⟩
    change a ⊗ₜ[ℤ_[p]] dD p u = ((1 : Qp p) ⊗ₜ[ℤ_[p]] ιD (tD p ^ k)) * (a ⊗ₜ y)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_pow, hu]
    rfl
  | add x y hx hy =>
    obtain ⟨k, u, hu⟩ := hx
    obtain ⟨l, v, hv⟩ := hy
    refine ⟨k + l, tQ l * u + tQ k * v, ?_⟩
    rw [tQ_add_index, map_add, map_mul, map_mul, map_mul, hu, hv]
    ring

theorem evP_tQ_mul (δ : Γ p) (k : ℕ) (x : Qp p ⊗[ℤ_[p]] BdRPlus p) : evP δ (tQ k * x) = tD p ^ k * evP δ x := by
  rw [map_mul]
  congr 1
  refine (evP_tmul δ 1 _).trans ?_
  rw [map_one, map_one, one_mul]

theorem exists_eq_tQ_mul_of_tD_pow_dvd_evP : ∀ (K : ℕ) (u : Qp p ⊗[ℤ_[p]] BdRPlus p),
    (∀ δ, tD p ^ K ∣ evP δ u) → ∃ u', u = tQ K * u'
  | 0, u, _ => ⟨u, by simp [tQ, ← Algebra.TensorProduct.one_def]⟩
  | K + 1, u, h => by
    obtain ⟨y, rfl⟩ := exists_eq_xB_mul_of_thD_evP_eq_zero (x := u) fun δ =>
      (thetaBdR_eq_zero_iff_xi_dvd _).2 ((tBdRPlus_associated_xi.dvd_iff_dvd_left).1 ((dvd_pow_self _ K.succ_ne_zero).trans (h δ)))
    obtain ⟨c, hc⟩ : tD p ∣ xiBdRPlus p := tBdRPlus_associated_xi.dvd
    have e : ((1 : Qp p) ⊗ₜ[ℤ_[p]] xiBdRPlus p) * y = tQ 1 * (((1 : Qp p) ⊗ₜ[ℤ_[p]] c) * y) := by
      rw [← mul_assoc]
      refine congrArg (fun z => z * y) ?_
      refine (Eq.trans ?_ (one_tmul _ _).symm)
      rw [pow_one, hc]
    rw [e] at h ⊢
    obtain ⟨u', hu⟩ := exists_eq_tQ_mul_of_tD_pow_dvd_evP K (((1 : Qp p) ⊗ₜ[ℤ_[p]] c) * y) fun δ => by
      have h1 := h δ
      rw [evP_tQ_mul, pow_one, pow_succ'] at h1
      exact (mul_dvd_mul_iff_left (tBdRPlus_associated_xi.ne_zero_iff.2 xB_ne_zero)).1 h1
    refine ⟨u', ?_⟩
    rw [hu, ← mul_assoc, ← tQ_add_index, add_comm]

variable (hT1 : @TateSenSemilinearTwist p _) (hT2 : @TateWeightUnique p _) {H : Subgroup (Γ p)} {η : Γ p → (Qp p)ˣ}
include hT1 hT2

theorem per_fil (ho : IsOpen (H : Set (Γ p))) (hη : IsChar H η) (hw : ∀ s, ∃ m : ℤ, 0 < m ∧ wt η s = m)
    (z : BdRScalarExtension p) (hz : ∀ g ∈ H, ((η g)⁻¹ : (Qp p)ˣ).val • algClosureTensorMap (σD g) z = z) :
    ∃ u, pQ (tQ 1 * u) = z := by
  obtain ⟨k, u, hu⟩ := tens_rep z
  have hinv : ∀ g ∈ H, (((η g)⁻¹ * epsL g ^ (-(k : ℤ)) : (Qp p)ˣ) : Qp p) • algClosureTensorMap (σP g) u = u := fun g hg => by
    refine pQ_injective ?_
    rw [map_smul, ← pQ_equivariant, hu, map_mul, pQ_equivariant, tmap_galois_tQ, map_smul, smul_mul_assoc, smul_smul]
    conv_rhs => rw [← hz g hg]
    rw [mul_smul_comm]
    congr 1
    simp
  obtain ⟨u', hu'⟩ := exists_eq_tQ_mul_of_tD_pow_dvd_evP (k + 1) u fun δ => per_dvd hT1 hT2 ho hη hw k u hinv δ
  refine ⟨u', (isUnit_pQ_tQ k).mul_left_cancel ?_⟩
  rw [← hu, hu', ← map_mul, ← mul_assoc]
  rw [tQ_add_index]

theorem eq_zero_of_mem_EBe_of_invariant_of_wt_pos (hT3 : @FundamentalExactSequenceAlgebraic p _) (hR : @FontaineRegularityCharacters p _) (ho : IsOpen (H : Set (Γ p))) (hη : IsChar H η)
    (hw : ∀ s, ∃ m : ℤ, 0 < m ∧ wt η s = m) (x : BdRScalarExtension p) (hx : x ∈ EBe p)
    (hinv : ∀ g ∈ H, (η g : Qp p) • algClosureTensorMap (σD g) x = x) : x = 0 := by
  by_contra h0
  obtain ⟨y, hy, rfl⟩ := mem_EBe_iff.1 hx
  have hper : HasBePeriod H (ofChar η) := by
    refine ⟨(jQ y) ⊗ₜ (1 : Qp p), ?_, fun h => h0 ?_, fun g hg => ?_⟩
    · obtain ⟨w, rfl⟩ := fix_tens.1 hy
      clear h0 hx hinv hy
      induction w with
      | zero => simp
      | tmul a b =>
        refine Submodule.subset_span ⟨BcrisToBdR (b : Bcris p), JB_mem_Be b.2, a, ?_⟩
        have e : jQ ((BeM p).subtype.lTensor (Qp p) (a ⊗ₜ b)) = a • ((1 : Qp p) ⊗ₜ[ℤ_[p]] BcrisToBdR (b : Bcris p)) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl
        rw [e]
        refine ((TensorProduct.smul_tmul (R := Qp p) a ((1 : Qp p) ⊗ₜ[ℤ_[p]] BcrisToBdR (b : Bcris p) : BdRScalarExtension p) (1 : Qp p)).trans ?_)
        rw [smul_eq_mul, mul_one]
      | add u v hu hv => rw [map_add, map_add, TensorProduct.add_tmul]; exact add_mem hu hv
    · simpa using congrArg (TensorProduct.rid (Qp p) (BdRScalarExtension p)) h
    · rw [ArtinSoluble.P.deRhamTensorRep, TensorProduct.map_tmul]
      simp only [ofChar, twist, AlgHom.toLinearMap_apply]
      rw [show ((η g : Qp p) • (1 : Γ p → Module.End (Qp p) (Qp p)) g) 1 = (η g : Qp p) • (1 : Qp p) by simp,
        ← TensorProduct.smul_tmul, hinv g hg]
  obtain ⟨n, r, ⟨b, hb⟩, hc⟩ := hR H η ho hη hper
  obtain rfl : n = 1 := by simpa using (Module.finrank_eq_card_basis b).symm
  have hr : ∀ g ∈ H, (r g).val 0 0 = (η g : Qp p) := fun g hg => by
    have e := b.repr.map_smul (η g : Qp p) (b 0)
    rw [smul_eq_mul] at e
    rw [hb g hg, LinearMap.toMatrix_apply]
    simp [ofChar, twist, e]
  obtain ⟨f, hf⟩ := PeriodModule.ResidueDegreeRestriction.exists_residueDegree_multiple ho
  obtain ⟨A, W, hW, hφ⟩ := (EichlerShimuraIwahori.laws_holds p).ex 1 H r f hf hc
  have hw1 : ∀ g ∈ H, (η g : Qp p) • algClosureTensorMap (σB g) (W.val 0 0) = W.val 0 0 := fun g hg => by
    have := congrFun (congrFun (hW g hg) 0) 0
    simp only [act, Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, hr g hg] at this
    rwa [← Algebra.smul_def] at this
  have hu : IsUnit (W.val 0 0) := by
    have := congrFun (congrFun W.mul_inv 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at this
    exact IsUnit.of_mul_eq_one _ this
  obtain ⟨w, hwe⟩ := hu
  rw [← hwe] at hw1
  have hφw : (coeffTensorMap (Qp p) φB)^[f] (w : EichlerShimuraIwahori.BQ p) = (w : EichlerShimuraIwahori.BQ p) * algebraMap (Qp p) _ (A 0 0) := by
    have := congrFun (congrFun hφ 0) 0
    simpa [Matrix.mul_apply, ← hwe] using this
  have hyinv : ∀ g ∈ H, (η g : Qp p) • algClosureTensorMap (σB g) y = y := fun g hg => by
    refine jQ_injective ?_
    rw [map_smul, ← jQ_equivariant, hinv g hg]
  have hwi : ∀ g ∈ H, ((η g)⁻¹ : (Qp p)ˣ).val • algClosureTensorMap (σB g) ((w⁻¹ : (EichlerShimuraIwahori.BQ p)ˣ) : EichlerShimuraIwahori.BQ p) = (w⁻¹ : (EichlerShimuraIwahori.BQ p)ˣ) := fun g hg => by
    refine w.isUnit.mul_left_cancel ?_
    rw [Units.mul_inv]
    nth_rewrite 1 [← hw1 g hg]
    rw [smul_mul_smul_comm, Units.mul_inv, ← map_mul, Units.mul_inv, map_one, one_smul]
  have hd := ((EichlerShimuraIwahori.fixPhi p) H f ho hf).1 (y * ((w⁻¹ : (EichlerShimuraIwahori.BQ p)ˣ) : EichlerShimuraIwahori.BQ p)) fun g hg => by
    change algClosureTensorMap (σB g) _ = _
    rw [map_mul]
    conv_rhs => rw [← hyinv g hg, ← hwi g hg, smul_mul_smul_comm, Units.mul_inv, one_smul]
  rw [iterate_map_mul, Function.iterate_fixed hy f] at hd
  have hc1 : A 0 0 = 1 := by
    by_contra hne
    refine h0 ?_
    have h2 : y * (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (A 0 0 - 1)) = 0 := by
      have h3 : (coeffTensorMap (Qp p) φB)^[f] ((w⁻¹ : (EichlerShimuraIwahori.BQ p)ˣ) : EichlerShimuraIwahori.BQ p) * (coeffTensorMap (Qp p) φB)^[f] (w : EichlerShimuraIwahori.BQ p) = 1 := by
        rw [← iterate_map_mul, Units.inv_mul, iterate_map_one]
      rw [hφw] at h3
      have h4 := congrArg (fun t => t * ((w : EichlerShimuraIwahori.BQ p) * algebraMap (Qp p) _ (A 0 0))) hd
      simp only [mul_assoc] at h4
      rw [h3, mul_one, ← mul_assoc _ (w : EichlerShimuraIwahori.BQ p), Units.inv_mul, one_mul] at h4
      rw [map_sub, map_one, mul_sub, mul_one, ← h4, sub_self]
    rw [((Ne.isUnit (sub_ne_zero.2 hne)).map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p))).mul_left_eq_zero.1 h2, map_zero]
  let F : EichlerShimuraIwahori.BQ p → EichlerShimuraIwahori.BQ p := coeffTensorMap (Qp p) φB
  let z : ℕ → EichlerShimuraIwahori.BQ p := fun i => F^[i] ((w⁻¹ : (EichlerShimuraIwahori.BQ p)ˣ) : EichlerShimuraIwahori.BQ p)
  let v := ∏ i ∈ Finset.range f, z i
  have hzu : ∀ i, IsUnit (z i) := fun i => by
    change IsUnit (F^[i] _)
    induction i with
    | zero => exact (w⁻¹).isUnit
    | succ i ih => rw [Function.iterate_succ_apply']; exact ih.map _
  have hzf : z f = z 0 := by
    refine w.isUnit.mul_left_cancel ?_
    change (w : EichlerShimuraIwahori.BQ p) * F^[f] _ = (w : EichlerShimuraIwahori.BQ p) * F^[0] _
    nth_rewrite 1 [show (w : EichlerShimuraIwahori.BQ p) = F^[f] (w : EichlerShimuraIwahori.BQ p) by
      rw [show F^[f] (w : EichlerShimuraIwahori.BQ p) = _ from hφw, hc1, map_one, mul_one]]
    rw [← iterate_map_mul, Units.mul_inv, iterate_map_one, Function.iterate_zero_apply, Units.mul_inv]
  have hv : coeffTensorMap (Qp p) φB v = v := by
    refine (hzu 0).mul_right_cancel ?_
    change coeffTensorMap (Qp p) φB (∏ i ∈ Finset.range f, z i) * z 0 = (∏ i ∈ Finset.range f, z i) * z 0
    rw [map_prod]
    conv_rhs => rw [← hzf, ← Finset.prod_range_succ, Finset.prod_range_succ']
    refine congrArg (fun t => t * z 0) (Finset.prod_congr rfl fun i _ => ?_)
    exact (Function.iterate_succ_apply' F i _).symm
  have hfil : ∀ i, ∃ u, pQ (tQ 1 * u) = jQ (z i) := fun i => by
    refine per_fil hT1 hT2 ho hη hw _ fun g hg => ?_
    rw [jQ_equivariant, ← map_smul]
    refine congrArg jQ ?_
    change _ • algClosureTensorMap (σB g) (F^[i] _) = F^[i] _
    induction i with
    | zero => exact hwi g hg
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      change _ • algClosureTensorMap (σB g) (coeffTensorMap (Qp p) φB _) = coeffTensorMap (Qp p) φB _
      rw [σ_φ, ← map_smul, ih]
  choose u hu' using hfil
  have hv' : jQ v = pQ (∏ i ∈ Finset.range f, tQ 1 * u i) := by
    rw [map_prod, map_prod]
    exact Finset.prod_congr rfl fun i _ => (hu' i).symm
  obtain ⟨a, ha⟩ := e_inter hT3 (mem_EBe_iff.2 ⟨v, hv, rfl⟩) (mem_EBp_iff.2 ⟨_, hv'.symm⟩)
  rw [ha, ← AlgHom.commutes (pQ (p := p))] at hv'
  have h5 := congrArg (fun t => thD p (evP 1 t)) (pQ_injective hv')
  have ha0 : a = 0 := by
    rw [Algebra.TensorProduct.algebraMap_apply] at h5
    simp only [evP_tmul, map_one, mul_one, map_prod, evP_tQ_mul, map_mul, map_pow] at h5
    rw [thetaBdR_algClosureToBdRPlus, Finset.prod_eq_zero (i := 0) (Finset.mem_range.2 hf.1)
      (by rw [tQ, evP_tmul, map_mul, pow_one, (thetaBdR_eq_zero_iff_xi_dvd _).2 tBdRPlus_associated_xi.symm.dvd, mul_zero, zero_mul])] at h5
    simpa [PadicComplex.coe_eq] using h5
  have hvu : IsUnit v := Finset.prod_induction _ IsUnit (fun a b => IsUnit.mul) isUnit_one fun i _ => hzu i
  have := hvu.map (jQ (p := p))
  rw [ha, ha0, map_zero, isUnit_zero_iff] at this
  exact h0 (eq_zero_of_zero_eq_one this _)

end
end ArtinGaloisProofs.CrystallineDeRhamInclusion
