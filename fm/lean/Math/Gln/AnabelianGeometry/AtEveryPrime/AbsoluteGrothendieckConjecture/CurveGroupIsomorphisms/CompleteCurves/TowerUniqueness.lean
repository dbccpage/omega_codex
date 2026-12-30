import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.CompleteCurves.TowerUniqueness
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.GaloisElements

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.CompleteCurves
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.ClosedSurfaceTowers (BaseAtEveryPrime ArithAtEveryPrime)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem z0_nat_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (hConj : ConjugationStatementAtEveryPrime p) (T : PreAtEveryPrime A) (e : T.E)
    {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {w w' : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHomsAtEveryPrime A V) (hw' : w' ∈ SurfaceWeightOneHomsAtEveryPrime A V) :
    T.act e (characterFormRatioAtEveryPrime T.toPre0AtEveryPrime V w w') =
      characterFormRatioAtEveryPrime T.toPre0AtEveryPrime (conjKernelSubgroupAtEveryPrime (e : ArithSemidirectProductAtEveryPrime A) V) (e3_tr_atEveryPrime (e : ArithSemidirectProductAtEveryPrime A) w) (e3_tr_atEveryPrime (e : ArithSemidirectProductAtEveryPrime A) w') := by
  have htop : IsOpen ((⊤ : Subgroup X.F) : Set X.F) := isOpen_univ
  have := e3_fd_atEveryPrime hGal T.toPre0AtEveryPrime htop
  obtain ⟨Dx, hDx, -⟩ := (hOm X A T ⊤ htop).2
  obtain ⟨hV', hwt'⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime hConj T (e : ArithSemidirectProductAtEveryPrime A) hV hw'
  symm
  rw [characterFormRatioAtEveryPrime, characterFormRatioAtEveryPrime, characterForm_conjKernelSubgroup_transport_atEveryPrime hGal hOm T e Dx hDx hV hw hV', characterForm_conjKernelSubgroup_transport_atEveryPrime hGal hOm T e Dx hDx hV hw' hV']
  by_cases hb : characterFormAtEveryPrime T.toPre0AtEveryPrime V w' = 0
  · rw [hb, div_zero, map_zero, zero_mul, div_zero]
  · have hc : Dx (T.act e T.x) ≠ 0 := by
      intro hc
      apply hb
      have k := characterForm_conjKernelSubgroup_transport_atEveryPrime hGal hOm T e⁻¹ Dx hDx hV' hwt' (by
        rw [InvMemClass.coe_inv, conjKernelSubgroup_inv_conjKernelSubgroup_atEveryPrime]; exact hV)
      rw [InvMemClass.coe_inv, conjKernelSubgroup_inv_conjKernelSubgroup_atEveryPrime, e3_tr_inv_atEveryPrime, characterForm_conjKernelSubgroup_transport_atEveryPrime hGal hOm T e Dx hDx hV hw' hV', hc,
        mul_zero, map_zero, zero_mul] at k
      exact k
    rw [mul_div_mul_right _ _ hc, map_div₀]

theorem z0_uniq_atEveryPrime (T T' : PreAtEveryPrime A) (h82 : OpenTowersSameCurvesAtEveryPrime A) (hT : T.Tower) (hB : T.HasOpenGroup) (hT' : T'.Tower) (hB' : T'.HasOpenGroup) :
    ∃ θ : T.KK ≃ₐ[Qb p] T'.KK, ∀ (e : T.E) (e' : T'.E), (e : ArithSemidirectProductAtEveryPrime A) = e' →
      ∀ z : T.KK, θ (T.act e z) = T'.act e' (θ z) := by
  have hG := (closedSurfaceTowers_Gal_atEveryPrime p)
  have hO := (closedSurfaceTowers_Om_atEveryPrime p)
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
      obtain ⟨hV', a1⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime (closedSurfaceTowers_Conj_atEveryPrime p) T (e' : ArithSemidirectProductAtEveryPrime A) hV hw
      obtain ⟨-, a2⟩ := isOpen_conj_and_conj_form_mem_atEveryPrime (closedSurfaceTowers_Conj_atEveryPrime p) T (e' : ArithSemidirectProductAtEveryPrime A) hV hw'
      rw [hr V hV w hw w' hw', z0_nat_atEveryPrime hG hO (closedSurfaceTowers_Conj_atEveryPrime p) T' e' hV hw hw', kr _ hV' _ a1 _ a2,
        z0_nat_atEveryPrime hG hO (closedSurfaceTowers_Conj_atEveryPrime p) T e hV hw hw', he]
  have h4 : η (T'.act e' (θ z)) = T.act e z := congrArg (fun f : T.KK →+* T.KK => f z) h3
  have h5 : θ (η (T'.act e' (θ z))) = T'.act e' (θ z) := congrArg (fun f : T'.KK →+* T'.KK => f _) h1
  show θ (T.act e z) = T'.act e' (θ z)
  rw [← h4, h5]

end

end AbsoluteGrothendieck.CurveGroupIsomorphisms.CompleteCurves
