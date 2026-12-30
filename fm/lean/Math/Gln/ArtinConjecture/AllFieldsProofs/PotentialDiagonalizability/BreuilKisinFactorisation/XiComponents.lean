import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BreuilKisinMatrixChain
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Classical
variable {p : ℕ} [Fact p.Prime]

theorem lies_unique {K E : PadicCoeffField p} {σ : Sg E} {τ τ' : SgK K E} (h : Lies σ τ) (h' : Lies σ τ') :
    τ = τ' :=
  AlgHom.ext fun b => σ.injective ((h b).trans (h' b).symm)

theorem exists_lies {K E : PadicCoeffField p} (hs : Splits K E) (σ : Sg E) : ∃ τ : SgK K E, Lies σ τ := by
  let g0 : Qp p →ₐ[ℚ_[p]] Qp p := σ.liftNormal (Qp p)
  have hg0 : ∀ x : E, g0 x = σ x := fun x => AlgHom.liftNormal_commutes σ (Qp p) x
  let g : Qp p ≃ₐ[ℚ_[p]] Qp p := AlgEquiv.ofBijective g0 (Algebra.IsAlgebraic.algHom_bijective g0)
  let s : K →ₐ[ℚ_[p]] Qp p := (g.symm : Qp p →ₐ[ℚ_[p]] Qp p).comp K.val
  refine ⟨s.codRestrict E.toSubalgebra fun b => hs s b, fun b => ?_⟩
  show σ ⟨s b, hs s b⟩ = b
  rw [← hg0]
  show g (g.symm (b : Qp p)) = b
  exact g.apply_symm_apply _

set_option maxHeartbeats 1600000 in
theorem xi_comp (hB : T.BdRPlusProperties p) (hC : T.Cmp p) {K E : PadicCoeffField p} [FiniteDimensional ℚ_[p] K]
    [FiniteDimensional ℚ_[p] E] (hs : Splits K E) (X : DistinguishedElementData K E) (τ : SgK K E) (σ : Sg E) :
    ∃ w : (BdRPlus p)ˣ, cS hC σ (tD (X.ξ τ)) = (if Lies σ τ then aD p (xi p) else 1) * w := by
  obtain ⟨_, -, irr⟩ := hB.dom
  obtain ⟨τ₀, h₀⟩ := exists_lies hs σ
  obtain ⟨u, hu⟩ := X.prod
  have hprod : (∏ τ', cS hC σ (tD (X.ξ τ'))) * cS hC σ (tD u) = aD p (xi p) := by
    have := congrArg (fun r => cS hC σ (tD r)) hu
    simp only [map_mul, map_prod] at this
    rw [this, cS_tmul]
    obtain ⟨fa, -, hfa⟩ := hB.alg
    show algClosureToBdRPlus p (σ 1) * _ = _
    rw [map_one, ← hfa, map_one, one_mul]
  have hθ : thD p (cS hC σ (tD (X.ξ τ₀))) = 0 := (X.ker σ τ₀ _ h₀ (isTh_cS hB hC σ)).1
  have hm : cS hC σ (tD (X.ξ τ₀)) ∈ Ideal.span {aD p (xi p)} := hB.ker ▸ (RingHom.mem_ker.2 hθ)
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 hm
  have ne : aD p (xi p) ≠ 0 := irr.ne_zero
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ τ₀), hw, mul_assoc, mul_assoc] at hprod
  have hu' : IsUnit (w * ((∏ τ' ∈ Finset.univ.erase τ₀, cS hC σ (tD (X.ξ τ'))) * cS hC σ (tD u))) := by
    have := mul_left_cancel₀ ne (hprod.trans (mul_one _).symm)
    rw [this]; exact isUnit_one
  by_cases hl : Lies σ τ
  · obtain rfl := lies_unique hl h₀
    exact ⟨(isUnit_of_mul_isUnit_left hu').unit, by rw [if_pos hl, hw]; rfl⟩
  · have hne : τ ≠ τ₀ := fun e => hl (e ▸ h₀)
    have hpu := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right hu')
    have hd : cS hC σ (tD (X.ξ τ)) ∣ ∏ τ' ∈ Finset.univ.erase τ₀, cS hC σ (tD (X.ξ τ')) :=
      Finset.dvd_prod_of_mem (fun τ' => cS hC σ (tD (X.ξ τ'))) (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)
    have hcu : IsUnit (cS hC σ (tD (X.ξ τ))) := isUnit_of_dvd_unit hd hpu
    exact ⟨hcu.unit, by rw [if_neg hl, one_mul]; rfl⟩

theorem exists_unit_tD_xi_eq_cmp_mul (hB : T.BdRPlusProperties p) (hC : T.Cmp p) {K E : PadicCoeffField p} [FiniteDimensional ℚ_[p] K]
    [FiniteDimensional ℚ_[p] E] (hs : Splits K E) (X : DistinguishedElementData K E) (τ : SgK K E) :
    ∃ v : (BdRPlusWithCoefficients p (OE E))ˣ,
      tD (X.ξ τ) = cmp E hC (fun σ => if Lies σ τ then aD p (xi p) else 1) * v := by
  choose w hw using xi_comp hB hC hs X τ
  let W : (Sg E → BdRPlus p)ˣ := ⟨fun σ => w σ, fun σ => ↑(w σ)⁻¹, funext fun σ => (w σ).mul_inv,
    funext fun σ => (w σ).inv_mul⟩
  refine ⟨Units.map (cmp E hC).toRingHom.toMonoidHom W, ?_⟩
  have e1 : tD (X.ξ τ) = cmp E hC (fun σ => cS hC σ (tD (X.ξ τ))) := by
    show tD _ = cmp E hC ((cmp E hC).symm (tD (X.ξ τ)))
    rw [RingEquiv.apply_symm_apply]
  rw [e1]
  show _ = cmp E hC _ * cmp E hC (fun σ => (w σ : BdRPlus p))
  rw [← map_mul]
  congr 1
  funext σ
  exact hw σ

end ArtinAllFieldsProofs.BreuilKisinMatrixChain
