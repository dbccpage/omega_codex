import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.Action

namespace AbsoluteGrothendieck.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem formOfWeightFunction_conjugateSubgroup_eq_act_mul (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) (e : T.E)
    (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphisms A V) (hV' : IsOpen (conjugateSubgroup₄ (e : ArithSemidirectProduct₂ A) V : Set X.F)) :
    formOfWeightFunction₂ T.toPre0 (conjugateSubgroup₄ (e : ArithSemidirectProduct₂ A) V) (e3_tr (e : ArithSemidirectProduct₂ A) w) =
      T.act e (formOfWeightFunction₂ T.toPre0 V w) * Dx (T.act e T.x) := by
  have := e3_fd hGal T.toPre0 hV
  have h := (((hOm X A T V hV).1 w hw).2 _ (om_formOfWeightFunction hGal hOm T hV hw)).2.2.2.2 e (conjugateSubgroup₄ (e : ArithSemidirectProduct₂ A) V)
    (e3_tr (e : ArithSemidirectProduct₂ A) w) Dx hDx (fun v v' hv => e3_tr_cond (e : ArithSemidirectProduct₂ A) V w v v' hv)
  exact formOfWeightFunction_eq_of_om hGal hOm T hV' h.1 h.2

theorem e3_nat (H : e3_Hyp X A) (T : Pre A) (hT : T.Tower) (hB : T.Br) (e : T.E) :
    e3_ψ H T hT hB (e : ArithSemidirectProduct₂ A) = (T.act e : T.KK →+* T.KK) := by
  have htop : IsOpen ((⊤ : Subgroup X.F) : Set X.F) := isOpen_univ
  have := e3_fd H.gal T.toPre0 htop
  obtain ⟨Dx, hDx, -⟩ := (H.om X A T ⊤ htop).2
  apply e3_uniq H.gal H.om T hT
  · intro s
    rw [(e3_ψ_good H T hT hB _).1]
    exact (T.semi e s).symm
  · intro V hV w hw w' hw'
    obtain ⟨hV', hwt⟩ := isOpen_conj_and_conj_form_mem H.conj T (e : ArithSemidirectProduct₂ A) hV hw
    obtain ⟨-, hwt'⟩ := isOpen_conj_and_conj_form_mem H.conj T (e : ArithSemidirectProduct₂ A) hV hw'
    rw [(e3_ψ_good H T hT hB _).2 V hV w hw w' hw']
    show _ = T.act e _
    rw [formRatio₂, formRatio₂, formOfWeightFunction_conjugateSubgroup_eq_act_mul H.gal H.om T e Dx hDx hV hw hV', formOfWeightFunction_conjugateSubgroup_eq_act_mul H.gal H.om T e Dx hDx hV hw' hV']
    by_cases hb : formOfWeightFunction₂ T.toPre0 V w' = 0
    · rw [hb, div_zero, map_zero, zero_mul, div_zero]
    · have hc : Dx (T.act e T.x) ≠ 0 := by
        intro hc
        apply hb
        have k := formOfWeightFunction_conjugateSubgroup_eq_act_mul H.gal H.om T e⁻¹ Dx hDx hV' hwt' (by
          rw [InvMemClass.coe_inv, conjugateSubgroup_inv_conjugateSubgroup₂]; exact hV)
        rw [InvMemClass.coe_inv, conjugateSubgroup_inv_conjugateSubgroup₂, e3_tr_inv, formOfWeightFunction_conjugateSubgroup_eq_act_mul H.gal H.om T e Dx hDx hV hw' hV', hc,
          mul_zero, map_zero, zero_mul] at k
        exact k
      rw [mul_div_mul_right _ _ hc, map_div₀]

end
end AbsoluteGrothendieck.CrossedProductTowers.E3
