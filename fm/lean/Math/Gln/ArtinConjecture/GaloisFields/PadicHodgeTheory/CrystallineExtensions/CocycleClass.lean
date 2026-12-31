import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineExtensions.DualInvariants

set_option autoImplicit false
set_option maxHeartbeats 800000

open PadicHodge PadicHodge.G PadicHodge.W ArtinSoluble.P ArtinGalois.TateSenFontaineInputs Filter Topology
open scoped TensorProduct

attribute [-instance] DworkFamily.St.instAlgebraPadicIntBdR DworkFamily.St.instCommRingBdR

namespace ArtinGaloisProofs.CrystallineDeRhamInclusion
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem fix_nhds (a : Qp p) (g₀ : Γ p) : ∀ᶠ g in 𝓝 g₀, g a = g₀ a := by
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {a}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have hU := IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin ℚ_[p] {a})
  have h1 : ∀ᶠ g in 𝓝 g₀, g₀⁻¹ * g ∈ (IntermediateField.adjoin ℚ_[p] {a}).fixingSubgroup :=
    (hU.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp)
  refine h1.mono fun g hg => ?_
  have e := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg a (IntermediateField.mem_adjoin_simple_self _ a)
  have e2 : g₀ ((g₀⁻¹ * g) a) = g₀ a := congrArg g₀ e
  simpa using e2

theorem σC_cont (x : ℂ_[p]) : Continuous fun g : Γ p => σC g x := by
  refine continuous_iff_continuousAt.2 fun g₀ => ?_
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨_, hlt, a, rfl⟩ := (Metric.dense_iff.1 (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p))) x (ε / 3)
    (by linarith)
  rw [Metric.mem_ball, dist_eq_norm] at hlt
  refine (fix_nhds a g₀).mono fun g hg => ?_
  rw [dist_eq_norm]
  have e : σC g x - σC g₀ x = σC g (x - (a : ℂ_[p])) - σC g₀ (x - (a : ℂ_[p])) := by
    rw [map_sub, map_sub, σC_coe, σC_coe, hg]; abel
  rw [e]
  refine lt_of_le_of_lt (norm_sub_le _ _) ?_
  rw [norm_σC, norm_σC, norm_sub_rev]
  exact lt_of_lt_of_le (add_lt_add hlt hlt) (by linarith)

theorem θ_scal (δ : Γ p) (a : Qp p) :
    thD p (evP δ (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] BdRPlus p) a)) = ((δ a : Qp p) : ℂ_[p]) := by
  rw [Algebra.algebraMap_eq_smul_one, evP_smul, map_one, mul_one, thetaBdR_algClosureToBdRPlus]

theorem θ_cont (δ : Γ p) (u : Qp p ⊗[ℤ_[p]] BdRPlus p) :
    Continuous fun g : Γ p => thD p (evP δ (algClosureTensorMap (σP g) u)) := by
  refine continuous_iff_continuousAt.2 fun g₀ => ?_
  obtain ⟨U, hU, hu⟩ := exists_open_subgroup_evP_mul_eq u (g₀⁻¹ * δ)
  have h1 : ∀ᶠ g in 𝓝 g₀, g⁻¹ * g₀ ∈ U :=
    (hU.preimage (continuous_inv.mul continuous_const)).mem_nhds (by simp)
  refine ((σC_cont (thD p (evP (g₀⁻¹ * δ) u))).continuousAt).congr (h1.mono fun g hg => ?_)
  simp only
  rw [evP_tmap_galois, thetaBdR_galois]
  congr 2
  have := hu _ hg
  rw [show g⁻¹ * g₀ * (g₀⁻¹ * δ) = g⁻¹ * δ by group] at this
  exact this.symm

variable {n : ℕ} {H : Subgroup (Γ p)} (r : LRep p n)

theorem vectorAction_mul₂ (hc : IsRepL H r) {a b : Γ p} (ha : a ∈ H) (hb : b ∈ H) (X : Fin n → BdRScalarExtension p) :
    av r (a * b) X = av r a (av r b X) := by
  funext i
  simp only [vectorAction_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul, hc.2.1 a ha b hb, Units.val_mul, Matrix.mul_apply]
  congr 1
  induction X j using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [algClosureTensorMap, sD_mul]
  | add x y h1 h2 => simp only [map_add, h1, h2]

variable {U : Type} [AddCommGroup U] [Module (Qp p) U] {ρ : Γ p → Module.End (Qp p) U}
  (b : Module.Basis (Fin n) (Qp p) U) (hr : ∀ g ∈ H, (r g).val = LinearMap.toMatrix b b (ρ g))

include hr in
theorem co_ρ {g : Γ p} (hg : g ∈ H) (u : U) : co (b.equivFun (ρ g u)) = av r g (co (b.equivFun u)) := by
  rw [av_co_eq_co_mulVec, hr g hg]
  congr 1
  exact (LinearMap.toMatrix_mulVec_repr b b (ρ g) u).symm

include hr in
theorem ex_cls (hT3 : @FundamentalExactSequenceAlgebraic p _) (hc : IsRepL H r) (e : Fin n → BdRScalarExtension p) (he : ∀ i, e i ∈ EBe p)
    (z : Fin n → Qp p ⊗[ℤ_[p]] BdRPlus p)
    (hz : ∀ g ∈ H, av r g e - e = av r g (fun i => pQ (z i)) - fun i => pQ (z i)) :
    ∃ c ∈ Z1 H ρ, ∀ g ∈ H, av r g e - e = co (b.equivFun (c g)) := by
  classical
  let w : Γ p → Fin n → Qp p ⊗[ℤ_[p]] BdRPlus p := fun g i => (∑ j, (r g).val i j • algClosureTensorMap (σP g) (z j)) - z i
  have hw : ∀ g ∈ H, ∀ i, (av r g e - e) i = pQ (w g i) := fun g hg i => by
    rw [hz g hg]
    simp only [Pi.sub_apply, vectorAction_apply, w, map_sub, map_sum, map_smul, pQ_equivariant]
  have hs : ∀ g ∈ H, ∀ i, ∃ a : Qp p, (av r g e - e) i = algebraMap (Qp p) (BdRScalarExtension p) a := fun g hg i => by
    refine e_inter hT3 ?_ ⟨_, (hw g hg i).symm⟩
    rw [Pi.sub_apply, vectorAction_apply]
    exact (EBe p).sub_mem ((EBe p).sum_mem fun j _ => (EBe p).smul_mem _ (tmap_galois_mem_EBe g (he j))) (he i)
  choose s hs using hs
  let c : Γ p → U := fun g => if h : g ∈ H then b.equivFun.symm (s g h) else 0
  have hcv : ∀ g ∈ H, av r g e - e = co (b.equivFun (c g)) := fun g hg => by
    simp only [c, dif_pos hg, LinearEquiv.apply_symm_apply]
    exact funext (hs g hg)
  refine ⟨c, ⟨fun a ha d hd => b.equivFun.injective (co_inj ?_), fun φ => ?_⟩, hcv⟩
  · rw [← hcv _ (H.mul_mem ha hd), map_add]
    have : co (b.equivFun (c a) + b.equivFun (ρ a (c d))) =
        co (b.equivFun (c a)) + co (b.equivFun (ρ a (c d))) := funext fun i => map_add _ _ _
    rw [this, co_ρ r b hr ha, ← hcv a ha, ← hcv d hd, map_sub, vectorAction_mul₂ r hc ha hd]
    abel
  · have hi : ∀ i, ContinuousOn (fun g => b.equivFun (c g) i) H := fun i => by
      refine (UniformSpace.Completion.coe_isometry (α := PadicAlgCl p)).isEmbedding.isInducing.continuousOn_iff.2 ?_
      have hcont : ContinuousOn (fun g => (∑ j, (((r g).val i j : Qp p) : ℂ_[p]) * thD p (evP (1 : Γ p) (algClosureTensorMap (σP g) (z j))))
          - thD p (evP (1 : Γ p) (z i))) H := by
        refine (continuousOn_finsetSum _ fun j _ => ?_).sub continuousOn_const
        exact ((UniformSpace.Completion.continuous_coe (PadicAlgCl p)).comp_continuousOn
          ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hc.2.2))).mul
          (θ_cont 1 (z j)).continuousOn
      refine hcont.congr fun g hg => ?_
      have e1 : pQ (algebraMap (Qp p) _ (b.equivFun (c g) i)) = pQ (w g i) := by
        rw [AlgHom.commutes, ← hw g hg i, hcv g hg]; rfl
      have e2 := congrArg (fun x => thD p (evP (1 : Γ p) x)) (pQ_injective e1)
      simp only [θ_scal, w, map_sub, map_sum, evP_smul, map_mul, thetaBdR_algClosureToBdRPlus] at e2
      simpa using e2
    have : (fun g => φ (c g)) = fun g => ∑ i, b.equivFun (c g) i * φ (b i) := funext fun g => by
      conv_lhs => rw [← b.sum_equivFun (c g)]
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [this]
    exact continuousOn_finsetSum _ fun i _ => (hi i).mul continuousOn_const

end
end ArtinGaloisProofs.CrystallineDeRhamInclusion
