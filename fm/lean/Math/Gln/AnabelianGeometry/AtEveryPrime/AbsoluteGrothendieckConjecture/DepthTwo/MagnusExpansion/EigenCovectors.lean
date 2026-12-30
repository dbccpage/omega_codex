import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.EigenCovectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.SenConverseStatement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorDepthTwo

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem senConverseOfKernelInvariants_holds_atEveryPrime : senConverseOfKernelInvariantsAtEveryPrime p := by
  intro I _ _ Hr H1 U Θ _ hH1 _ _ _ hSS hKer
  classical
  obtain ⟨m0, ev, kk, hev, hspan⟩ := hSS
  choose H' hH'o hH'le hH' using fun l : Fin m0 => hKer (kk l)
  have hker : ∀ l, infiniteMatrixMulVec p (subIntScalarMatrix p Θ (kk l)) (ev l) = 0 := by
    intro l
    funext i
    have h := congrFun (hev l) i
    simp only [infiniteMatrixMulVec, subIntScalarMatrix, tsum_fintype, sub_mul, Finset.sum_sub_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at h ⊢
    rw [h]
    ring
  choose mm yy tt hyy htt using fun l => hH' l (ev l) (hker l)
  set H'' : Subgroup (padicInertiaSubgroup p) := H1 ⊓ ⨅ l, H' l with hH''
  have hH''o : IsOpen (H'' : Set (padicInertiaSubgroup p)) := by
    rw [hH'', Subgroup.coe_inf, Subgroup.coe_iInf]
    exact hH1.inter (isOpen_iInter_of_finite fun l => hH'o l)
  have hfix : ∀ q : (Σ l, Fin (mm l)), ∀ σ ∈ H'', ∀ i,
      ∑ j, repMatrixComplexPadic p U σ i j * (σ • yy q.1 q.2 j) = cyclotomicCharPow p σ (kk q.1) * yy q.1 q.2 i := by
    intro q σ hσ i
    have hσl : σ ∈ H' q.1 := (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hσ).2) q.1
    have h := congrFun (hyy q.1 q.2 σ hσl) i
    simp only [semilinearMatrixAction, tsum_fintype, repMatrixComplexPadic, cyclotomicTwistRep, padicIntToComplexPadic, Matrix.smul_apply,
      smul_eq_mul, map_mul] at h
    have hu : cyclotomicCharPow p σ (kk q.1) *
        (rankOneBaseCp p).ι ((inertiaCyclotomicChar p σ ^ (-kk q.1) : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
      rw [cyclotomicCharPow, ← map_mul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
        Units.val_one, map_one]
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [repMatrixComplexPadic, padicIntToComplexPadic]
    linear_combination (-((rankOneBaseCp p).ι (U σ i j) * (σ • yy q.1 q.2 j))) * hu
  have hsp : ∀ v : I → ℂ_[p], v ∈ Submodule.span ℂ_[p] (Set.range fun q : (Σ l, Fin (mm l)) => yy q.1 q.2) := by
    intro v
    obtain ⟨t, rfl⟩ := hspan v
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    rw [htt l]
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨l, r⟩, rfl⟩)
  obtain ⟨κ, α, hαi, hαsp, hαli⟩ :=
    exists_linearIndependent' ℂ_[p] (fun q : (Σ l, Fin (mm l)) => yy q.1 q.2)
  have : Finite κ := Finite.of_injective α hαi
  let _ : Fintype κ := Fintype.ofFinite κ
  have htop : ⊤ ≤ Submodule.span ℂ_[p] (Set.range ((fun q : (Σ l, Fin (mm l)) => yy q.1 q.2) ∘ α)) := by
    rw [hαsp]
    intro v _
    exact hsp v
  have hcard : Fintype.card κ = Fintype.card I := by
    have h1 := Module.finrank_eq_card_basis (Module.Basis.mk hαli htop)
    rw [Module.finrank_fintype_fun_eq_card] at h1
    exact h1.symm
  set eb : κ ≃ I := Fintype.equivOfCardEq hcard with heb
  set Z : Matrix I I ℂ_[p] := Matrix.of fun i' j => yy (α (eb.symm i')).1 (α (eb.symm i')).2 j with hZ
  have hZli : LinearIndependent ℂ_[p] Z.row := hαli.comp eb.symm eb.symm.injective
  have hZu : IsUnit Z := Matrix.linearIndependent_rows_iff_isUnit.1 hZli
  set Y : Matrix I I ℂ_[p] := Z.transpose with hY
  have hdet : IsUnit Y.det := by
    rw [hY, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det Z).1 hZu
  set C : Matrix I I ℂ_[p] := Y⁻¹ with hC
  have hYC : Y * C = 1 := Matrix.mul_nonsing_inv Y hdet
  have hCY : C * Y = 1 := Matrix.nonsing_inv_mul Y hdet
  set κ' : I → ℤ := fun l => kk (α (eb.symm l)).1 with hκ'
  have hR : ∀ σ ∈ H'', C * Matrix.of (repMatrixComplexPadic p U σ) =
      Matrix.diagonal (fun l => cyclotomicCharPow p σ (κ' l)) *
        C.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) := by
    intro σ hσ
    set f := MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ with hf
    set M : Matrix I I ℂ_[p] := Matrix.of (repMatrixComplexPadic p U σ) with hM
    have hMY : M * Y.map f = Y * Matrix.diagonal (fun l => cyclotomicCharPow p σ (κ' l)) := by
      ext i l
      rw [Matrix.mul_apply, Matrix.mul_diagonal]
      have h := hfix (α (eb.symm l)) σ hσ i
      simp only [hM, hY, hZ, hf, hκ', Matrix.map_apply, Matrix.of_apply, Matrix.transpose_apply,
        MulSemiringAction.toRingHom_apply]
      rw [mul_comm]
      exact h
    have hmap1 : Y.map f * C.map f = 1 := by
      rw [← Matrix.map_mul, hYC, Matrix.map_one _ f.map_zero f.map_one]
    calc C * M = C * M * (Y.map f * C.map f) := by rw [hmap1, Matrix.mul_one]
      _ = C * (M * Y.map f) * C.map f := by simp only [Matrix.mul_assoc]
      _ = C * (Y * Matrix.diagonal (fun l => cyclotomicCharPow p σ (κ' l))) * C.map f := by rw [hMY]
      _ = Matrix.diagonal (fun l => cyclotomicCharPow p σ (κ' l)) * C.map f := by
        rw [← Matrix.mul_assoc C Y, hCY, Matrix.one_mul]
  refine ⟨H'', hH''o, inf_le_left, Fintype.card I, fun r => C ((Fintype.equivFin I).symm r),
    fun r => κ' ((Fintype.equivFin I).symm r), ?_, ?_⟩
  · intro r σ hσ j'
    have h := congrFun (congrFun (hR σ hσ) ((Fintype.equivFin I).symm r)) j'
    rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.map_apply] at h
    simp only [Matrix.of_apply] at h
    exact h
  · intro d
    refine ⟨fun r => Matrix.vecMul d Y ((Fintype.equivFin I).symm r), ?_⟩
    have key : ∀ j, (∑ l, Matrix.vecMul d Y l * C l j) = d j := by
      intro j
      have h := congrFun (show Matrix.vecMul (Matrix.vecMul d Y) C = d by
        rw [Matrix.vecMul_vecMul, hYC, Matrix.vecMul_one]) j
      simpa only [Matrix.vecMul, dotProduct] using h
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← key j]
    exact (Equiv.sum_comp (Fintype.equivFin I).symm (fun l => Matrix.vecMul d Y l * C l j)).symm

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
