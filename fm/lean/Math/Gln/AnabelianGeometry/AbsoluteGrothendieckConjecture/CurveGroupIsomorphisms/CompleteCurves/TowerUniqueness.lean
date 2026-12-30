import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.GaloisElements

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.CompleteCurves
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.ClosedSurfaceTowers (Base Arith)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}

theorem z0_nat (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (hConj : ConjugationStatement p) (T : Pre A) (e : T.E)
    {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {w w' : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHoms A V) (hw' : w' ∈ SurfaceWeightOneHoms A V) :
    T.act e (characterFormRatio T.toPre0 V w w') =
      characterFormRatio T.toPre0 (conjKernelSubgroup (e : ArithSemidirectProduct A) V) (e3_tr (e : ArithSemidirectProduct A) w) (e3_tr (e : ArithSemidirectProduct A) w') := by
  have htop : IsOpen ((⊤ : Subgroup X.F) : Set X.F) := isOpen_univ
  have := e3_fd hGal T.toPre0 htop
  obtain ⟨Dx, hDx, -⟩ := (hOm X A T ⊤ htop).2
  obtain ⟨hV', hwt'⟩ := isOpen_conj_and_conj_form_mem hConj T (e : ArithSemidirectProduct A) hV hw'
  symm
  rw [characterFormRatio, characterFormRatio, characterForm_conjKernelSubgroup_transport hGal hOm T e Dx hDx hV hw hV', characterForm_conjKernelSubgroup_transport hGal hOm T e Dx hDx hV hw' hV']
  by_cases hb : characterForm T.toPre0 V w' = 0
  · rw [hb, div_zero, map_zero, zero_mul, div_zero]
  · have hc : Dx (T.act e T.x) ≠ 0 := by
      intro hc
      apply hb
      have k := characterForm_conjKernelSubgroup_transport hGal hOm T e⁻¹ Dx hDx hV' hwt' (by
        rw [InvMemClass.coe_inv, conjKernelSubgroup_inv_conjKernelSubgroup]; exact hV)
      rw [InvMemClass.coe_inv, conjKernelSubgroup_inv_conjKernelSubgroup, e3_tr_inv, characterForm_conjKernelSubgroup_transport hGal hOm T e Dx hDx hV hw' hV', hc,
        mul_zero, map_zero, zero_mul] at k
      exact k
    rw [mul_div_mul_right _ _ hc, map_div₀]

theorem z0_uniq (T T' : Pre A) (h82 : OpenTowersSameCurves A) (hT : T.Tower) (hB : T.HasOpenGroup) (hT' : T'.Tower) (hB' : T'.HasOpenGroup) :
    ∃ θ : T.KK ≃ₐ[Qb p] T'.KK, ∀ (e : T.E) (e' : T'.E), (e : ArithSemidirectProduct A) = e' →
      ∀ z : T.KK, θ (T.act e z) = T'.act e' (θ z) := by
  have hG := (closedSurfaceTowers_Gal p)
  have hO := (closedSurfaceTowers_Om p)
  obtain ⟨θ, hs, hr⟩ := e3_theta hG hO T T' hT (h82 T T' hT hB hT' hB')
  obtain ⟨η, ks, kr⟩ := e3_theta hG hO T' T hT' (h82 T' T hT' hB' hT hB)
  have h1 : θ.comp η = RingHom.id _ := e3_uniq hG hO T' hT' _ _
    (fun s => by rw [RingHom.comp_apply, ks, hs]; rfl)
    (fun V hV w hw w' hw' => by rw [RingHom.comp_apply, kr V hV w hw w' hw', hr V hV w hw w' hw']; rfl)
  have h2 : η.comp θ = RingHom.id _ := e3_uniq hG hO T hT _ _
    (fun s => by rw [RingHom.comp_apply, hs, ks]; rfl)
    (fun V hV w hw w' hw' => by rw [RingHom.comp_apply, hr V hV w hw w' hw', kr V hV w hw w' hw']; rfl)
  refine ⟨AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom θ η h1 h2) hs, fun e e' he z => ?_⟩
  have h3 : η.comp ((T'.act e' : T'.KK →+* T'.KK).comp θ) = (T.act e : T.KK →+* T.KK) := by
    refine e3_uniq hG hO T hT _ _ (fun s => ?_) fun V hV w hw w' hw' => ?_
    · show η (T'.act e' (θ _)) = T.act e _
      rw [hs, T'.semi, ks, T.semi, he]
    · show η (T'.act e' (θ _)) = T.act e _
      obtain ⟨hV', a1⟩ := isOpen_conj_and_conj_form_mem (closedSurfaceTowers_Conj p) T (e' : ArithSemidirectProduct A) hV hw
      obtain ⟨-, a2⟩ := isOpen_conj_and_conj_form_mem (closedSurfaceTowers_Conj p) T (e' : ArithSemidirectProduct A) hV hw'
      rw [hr V hV w hw w' hw', z0_nat hG hO (closedSurfaceTowers_Conj p) T' e' hV hw hw', kr _ hV' _ a1 _ a2,
        z0_nat hG hO (closedSurfaceTowers_Conj p) T e hV hw hw', he]
  have h4 : η (T'.act e' (θ z)) = T.act e z := congrArg (fun f : T.KK →+* T.KK => f z) h3
  have h5 : θ (η (T'.act e' (θ z))) = T'.act e' (θ z) := congrArg (fun f : T'.KK →+* T'.KK => f _) h1
  show θ (T.act e z) = T'.act e' (θ z)
  rw [← h4, h5]

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.CompleteCurves
