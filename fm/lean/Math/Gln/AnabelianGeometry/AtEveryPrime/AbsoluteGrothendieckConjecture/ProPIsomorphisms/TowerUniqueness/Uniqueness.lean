import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.TowerUniqueness.Uniqueness
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.Compatibility
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Statement

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.TowerUniqueness
open AbsoluteGrothendieck.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem act_form_ratio₂_atEveryPrime (hGal : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (hConj : ConjugationStatementAtEveryPrime p) (T : PreAtEveryPrime A) (e : T.E)
    {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {w w' : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) (hw' : w' ∈ WeightOneHomomorphismsAtEveryPrime A V) :
    T.act e (formRatio₂AtEveryPrime T.toPre0AtEveryPrime V w w') =
      formRatio₂AtEveryPrime T.toPre0AtEveryPrime (conjugateSubgroup₄AtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) V) (e3_tr_atEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) w) (e3_tr_atEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) w') := by
  have htop : IsOpen ((⊤ : Subgroup X.F) : Set X.F) := isOpen_univ
  have := e3_fd_atEveryPrime hGal T.toPre0AtEveryPrime htop
  obtain ⟨Dx, hDx, -⟩ := (hOm X A T ⊤ htop).2
  obtain ⟨hV', hwt'⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime hConj T (e : ArithSemidirectProduct₂AtEveryPrime A) hV hw'
  symm
  rw [formRatio₂AtEveryPrime, formRatio₂AtEveryPrime, formOfWeightFunction_conjugateSubgroup_eq_act_mul_atEveryPrime hGal hOm T e Dx hDx hV hw hV', formOfWeightFunction_conjugateSubgroup_eq_act_mul_atEveryPrime hGal hOm T e Dx hDx hV hw' hV']
  by_cases hb : formOfWeightFunction₂AtEveryPrime T.toPre0AtEveryPrime V w' = 0
  · rw [hb, div_zero, map_zero, zero_mul, div_zero]
  · have hc : Dx (T.act e T.x) ≠ 0 := by
      intro hc
      apply hb
      have k := formOfWeightFunction_conjugateSubgroup_eq_act_mul_atEveryPrime hGal hOm T e⁻¹ Dx hDx hV' hwt' (by
        rw [InvMemClass.coe_inv, conjugateSubgroup_inv_conjugateSubgroup₂_atEveryPrime]; exact hV)
      rw [InvMemClass.coe_inv, conjugateSubgroup_inv_conjugateSubgroup₂_atEveryPrime, e3_tr_inv_atEveryPrime, formOfWeightFunction_conjugateSubgroup_eq_act_mul_atEveryPrime hGal hOm T e Dx hDx hV hw' hV', hc,
        mul_zero, map_zero, zero_mul] at k
      exact k
    rw [mul_div_mul_right _ _ hc, map_div₀]

theorem tower_uniqueness_of_hypotheses_atEveryPrime (h : InAtEveryPrime p) : Uniqueness₂AtEveryPrime p := by
  intro X A T T' h82 hT hB hT' hB'
  have hG := h.w.w.gal
  have hO := h.w.w.om
  obtain ⟨θ, hs, hr⟩ := e3_theta_atEveryPrime hG hO T T' hT (h82 T T' hT hB hT' hB')
  obtain ⟨η, ks, kr⟩ := e3_theta_atEveryPrime hG hO T' T hT' (h82 T' T hT' hB' hT hB)
  have h1 : θ.comp η = RingHom.id _ := e3_uniq_atEveryPrime hG hO T' hT' _ _
    (fun s => by rw [RingHom.comp_apply, ks, hs]; rfl)
    (fun V hV w hw w' hw' => by rw [RingHom.comp_apply, kr V hV w hw w' hw', hr V hV w hw w' hw']; rfl)
  have h2 : η.comp θ = RingHom.id _ := e3_uniq_atEveryPrime hG hO T hT _ _
    (fun s => by rw [RingHom.comp_apply, hs, ks]; rfl)
    (fun V hV w hw w' hw' => by rw [RingHom.comp_apply, hr V hV w hw w' hw', kr V hV w hw w' hw']; rfl)
  refine ⟨AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom θ η h1 h2) hs, fun e e' he z => ?_⟩
  have h3 : η.comp ((T'.act e' : T'.KK →+* T'.KK).comp θ) = (T.act e : T.KK →+* T.KK) := by
    refine e3_uniq_atEveryPrime hG hO T hT _ _ (fun s => ?_) fun V hV w hw w' hw' => ?_
    · show η (T'.act e' (θ _)) = T.act e _
      rw [hs, T'.semi, ks, T.semi, he]
    · show η (T'.act e' (θ _)) = T.act e _
      obtain ⟨hV', a1⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime h.w.w.conj T (e' : ArithSemidirectProduct₂AtEveryPrime A) hV hw
      obtain ⟨-, a2⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime h.w.w.conj T (e' : ArithSemidirectProduct₂AtEveryPrime A) hV hw'
      rw [hr V hV w hw w' hw', act_form_ratio₂_atEveryPrime hG hO h.w.w.conj T' e' hV hw hw', kr _ hV' _ a1 _ a2,
        act_form_ratio₂_atEveryPrime hG hO h.w.w.conj T e hV hw hw', he]
  have h4 : η (T'.act e' (θ z)) = T.act e z := congrArg (fun f : T.KK →+* T.KK => f z) h3
  have h5 : θ (η (T'.act e' (θ z))) = T'.act e' (θ z) := congrArg (fun f : T'.KK →+* T'.KK => f _) h1
  show θ (T.act e z) = T'.act e' (θ z)
  rw [← h4, h5]

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.TowerUniqueness
