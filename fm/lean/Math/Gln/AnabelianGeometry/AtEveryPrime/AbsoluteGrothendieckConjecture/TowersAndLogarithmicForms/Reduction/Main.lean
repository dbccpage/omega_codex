import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.Reduction.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.Reduction.Lemmas
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroupStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitExtensions.Splitting


namespace AbsoluteGrothendieck.CrossedProductTowers.TowerReduction₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem red_main_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) : ReductionStatementAtEveryPrime p := by
  intro hL G1 H0 F _ _ _ _ _ _ ρ1 ρ n α β x hyp hE hT hn hN
  let c0 : Fin n := ⟨0, by omega⟩
  obtain ⟨u, ρ2, e, u1, u2, u3, e1, e2, e3⟩ := AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions.genusZero_twist_normalizes_cusp_atEveryPrime hyp.1.1 G1 H0 F ρ1 ρ n α β x hyp.1.2.2.1
    hyp.2.1 hE c0
  have hN1 := hN
  obtain ⟨hG, hA, h3, h4, h5⟩ := hE
  have u0 : u 1 = 1 := by simpa using u2 1 1
  let inc : H0 →* G1 := MonoidHom.mk' (fun τ => ⟨_, (h3 τ).1 τ.2⟩) fun _ _ => rfl
  have hinc : Continuous inc := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let ρ' : H0 →* MulAut F := ρ2.comp inc
  have hρ' : ∀ τ y, ρ' τ y = u (inc τ) * ρ τ y * (u (inc τ))⁻¹ := fun τ y => by
    rw [← h4 τ (inc τ) rfl]; exact u3 _ _
  have hA2 : Continuous fun q : G1 × F => ρ2 q.1 q.2 := by
    simp only [u3]
    exact ((u1.comp continuous_fst).mul hA).mul (u1.comp continuous_fst).inv
  have h52 : ∀ c : Fin n, ∃ e : Multiplicative ℤ_[p] →* F, Continuous e ∧ e (Multiplicative.ofAdd 1) = x c ∧
      ∀ σ : G1, ∃ t : F, ρ2 σ (x c) =
        t * e (Multiplicative.ofAdd ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) * t⁻¹ := fun c => by
    obtain ⟨e, a1, a2, a3⟩ := h5 c
    refine ⟨e, a1, a2, fun σ => ?_⟩
    obtain ⟨t, ht⟩ := a3 σ
    exact ⟨u σ * t, by rw [u3, ht]; group⟩
  have hE2 : Ext p ρ2 ρ' x := ⟨hG, hA2, h3, fun τ σ h => by
    rw [show σ = inc τ from Subtype.ext h]; rfl, h52⟩
  have hyp' : MarkedGaloisHypothesesAtEveryPrime p H0 F ρ' α β x := by
    refine ⟨⟨hyp.1.1, hyp.1.2.1, hyp.1.2.2.1, hyp.1.2.2.2.1,
      hA2.comp ((hinc.comp continuous_fst).prodMk continuous_snd), fun U hU => ?_⟩, hyp.2.1, fun c => ?_⟩
    · obtain ⟨H, a1, a2, a3, a4⟩ := hyp.1.2.2.2.2.2 U hU
      obtain ⟨N, b1, b2⟩ := exists_open_subgroup_map_mem hG u1 u0 hU
      refine ⟨H ⊓ N.comap (padicInertiaSubgroup p).subtype, a1.inter (b1.preimage continuous_subtype_val), inf_le_left.trans a2,
        fun σ hσ v => ?_, fun φ hφ => ?_⟩
      · have := b2 (inc σ) hσ.2
        rw [hρ', U.mul_mem_cancel_right (inv_mem this), U.mul_mem_cancel_left this, a3 σ hσ.1]
      · obtain ⟨m, c, ψ, k, d1, d2⟩ := a4 φ hφ
        refine ⟨m, c, ψ, k, fun i => ⟨(d1 i).1, fun σ hσ v h => ?_⟩, d2⟩
        have h6 := (a3 σ hσ.1 v).2 v.2
        rw [← (d1 i).2 σ hσ.1 v h6, ← hom_conj_invariant (d1 i).1 ⟨_, b2 (inc σ) hσ.2⟩ ⟨_, h6⟩]
        exact congrArg _ (Subtype.ext (hρ' σ v))
    · obtain ⟨e, a1, a2, a3⟩ := h52 c
      exact ⟨e, a1, a2, fun σ => a3 (inc σ)⟩
  have hT2 : HasHodgeTateHomology ρ2 := fun V hV φ hφ => by
    obtain ⟨N, b1, b2⟩ := exists_open_subgroup_map_mem hG u1 u0 hV
    refine Submodule.span_mono ?_ (hT V hV φ hφ)
    rintro ψ ⟨a1, k, H, a2, a3⟩
    refine ⟨a1, k, H ⊓ N, a2.inter b1, fun σ hσ v => ?_⟩
    obtain ⟨h6, h7⟩ := a3 σ hσ.1 v
    have h8 := b2 σ hσ.2
    refine ⟨u3 σ v ▸ mul_mem (mul_mem h8 h6) (inv_mem h8), ?_⟩
    rw [← h7, ← hom_conj_invariant a1 ⟨_, h8⟩ ⟨_, h6⟩]
    exact congrArg _ (Subtype.ext (u3 σ v))
  have hN2 : NoStableNoncuspidalProcyclic p ρ2 x := by
    rintro c hc hcx ⟨H, a1, a2⟩
    refine hN c hc hcx ⟨H, a1, fun σ hσ => ?_⟩
    obtain ⟨t, ht⟩ := a2 σ hσ
    refine ⟨(u σ)⁻¹ * t, SetLike.ext fun d => ?_⟩
    have := SetLike.ext_iff.1 ht (u σ * d * (u σ)⁻¹)
    rw [u3, mem_cyc_conj_iff_conj_mem, mem_cyc_conj_iff_conj_mem] at this
    rw [mem_cyc_conj_iff_conj_mem]
    simpa [mul_assoc] using this
  have hW : OnlyWeightsZeroOne p ρ' := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.genus_zero_weights_zero_one_atEveryPrime p H0 F ρ' 0 n α β x hyp' rfl
  have hAt : AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ' (x c0) := ⟨e, e1, e2, fun σ => e3 (inc σ)⟩
  let X : CtxAtEveryPrime p := ⟨H0, F, ρ', 0, n, α, β, x, hyp', hW, hEx.2.2.1 H0 F ρ' 0 n α β x hyp' hW c0 hAt⟩
  let A : ArithAtEveryPrime X := ⟨G1, hG, ρ2, hA2, h3, hE2.2.2.2.1, h52, hT2⟩
  obtain ⟨d, π, ε, i1, i2, i3, i4, i5, i6⟩ := hL X A c0 hAt rfl hn (noStableNoncuspidalClass_of_ext_atEveryPrime hyp' hE2 hN2)
  refine ⟨d, π, ε, i1, i2, i3, i4, fun σ => ⟨(i5 σ).1, ?_⟩, i6⟩
  obtain ⟨T, t1, t2, t3⟩ := (i5 σ).2
  obtain ⟨γ0, hγ0⟩ := i3 (u σ)⁻¹
  refine ⟨T.trans γ0.toRingEquiv, ?_, fun c => ?_, fun γ γ' h => ?_⟩
  · rw [ringEquiv_trans_galois_apply, t1]; exact γ0.commutes _
  · rw [ringEquiv_trans_galois_apply, t2]; exact γ0.commutes _
  · have h6 := t3 γ (γ0⁻¹ * γ' * γ0) fun z => by
      have h7 := h z
      rw [ringEquiv_trans_galois_apply, ringEquiv_trans_galois_apply] at h7
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h7]
      exact γ0.symm_apply_apply _
    rw [map_mul, map_mul, map_inv, hγ0, inv_inv] at h6
    exact mul_left_cancel (mul_right_cancel (h6.trans (u3 σ _)))

end

end AbsoluteGrothendieck.CrossedProductTowers.TowerReduction₂
