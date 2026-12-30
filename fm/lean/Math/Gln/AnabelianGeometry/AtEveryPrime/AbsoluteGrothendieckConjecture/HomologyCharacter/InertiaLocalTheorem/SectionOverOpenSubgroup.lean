import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.InertiaLocalTheorem.SectionOverOpenSubgroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CrossedProducts.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.NonsplitClasses.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.LocalTheoremFromWeights
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.InertiaLocalTheorem.InertiaHypotheses

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.InertiaLocalTheorem
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection AbsoluteGrothendieck.SurfaceGroupCrossedProduct AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Lc
open AbsoluteGrothendieck.L1 (IsCurve1)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy IsInertiaCyclotomicSurfaceExtension)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g : ℕ}
  {a b : Fin g → (⊤ : Subgroup π.ker)}

def arithmeticActionOfSectionAtEveryPrime (hπ : Continuous π) {G3 : Subgroup (padicAbsGaloisGroup p)} (hG3 : IsOpen (G3 : Set (padicAbsGaloisGroup p))) (s : G3 →* E)
    (hsc : Continuous s) (hs : ∀ σ : G3, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = σ)
    (h : (SurfaceGroupGaloisHypothesesAtEveryPrime p (InertiaOfOpenSubgroup p G3) π.ker ((MulAut.conjNormal.comp s : G3 →* MulAut π.ker).comp (inertiaInclusion p G3)) ∧
      SurfSys p ⊤ g a b ∧ AbsoluteGrothendieck.InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ((MulAut.conjNormal.comp s : G3 →* MulAut π.ker).comp (inertiaInclusion p G3)) a b) ∧
      OnlyWeightsZeroOne p ((MulAut.conjNormal.comp s : G3 →* MulAut π.ker).comp (inertiaInclusion p G3))) :
    CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.ArithAtEveryPrime (lc_X_atEveryPrime p π hπ G3 _ a b h) :=
  have hx := Ext_conj_section p π G3 hG3 s hsc hs (Fin.elim0 : Fin 0 → π.ker) (fun c => c.elim0)
  have : CompactSpace π.ker := InertiaExtension.compactSpace_ker_galois_extension p π hπ
  { G1 := G3
    G1_open := hG3
    ρ1 := MulAut.conjNormal.comp s
    cont := hx.2.1
    mem := hx.2.2.1
    res := hx.2.2.2.1
    ht := AbsoluteGrothendieck.PuncturedLineInertia.langFixedVectorBasis_holds p G3 _ π.ker _ _ ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩
      (AbsoluteGrothendieck.ClosedSurfaceTowers.CompleteCurveRecognition.as_fg h.1.1.2.2.1 h.1.2.1) h.1.1.2.2.2.2.2 }

theorem exists_open_section_isCurve_atEveryPrime (hp : 2 ≤ p) (hY : IsInertiaCyclotomicSurfaceExtension p π a b) (hNS : ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π (Fin.elim0 : Fin 0 → π.ker)) :
    ∃ (G3 : Subgroup (padicAbsGaloisGroup p)) (ρ3 : G3 →* MulAut π.ker), SmoothCurveNoNode.Sct π (MulEquiv.refl π.ker) ρ3 ∧
      IsCurve1 p ρ3 (Fin.elim0 : Fin 0 → π.ker) g := by
  have I := CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.completeCurveLocalTheorem₂_Inp_atEveryPrime (CharacterOnH2FromWeights.T.LocalTheoremFromWeights.wf_In_atEveryPrime p)
  have hT := CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.x_Tow_atEveryPrime I (CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.x_Out_atEveryPrime I)
  have hPt := CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.x_Pts_atEveryPrime I (CharacterOnH2FromWeights.T.CompleteCurveLocalTheorem₂.X.x_Out_atEveryPrime I)
  obtain ⟨hΓ, hπ, hsurj, hP, hS, ⟨U, hU, hI0⟩, hWE⟩ := id hY
  obtain ⟨ρ0, ⟨t, ht1, ht2, ht3⟩, -⟩ := existsSectionGaloisExtension_holds p Γ E π hΓ hπ hsurj hP
  have : CompactSpace π.ker := InertiaExtension.compactSpace_ker_galois_extension p π hπ
  let G0 : Subgroup (padicAbsGaloisGroup p) := U ⊓ Γ
  have hG0 : IsOpen (G0 : Set (padicAbsGaloisGroup p)) := hU.inter hΓ
  have hle : InertiaOfOpenSubgroup p G0 ≤ InertiaOfOpenSubgroup p Γ := fun σ hσ => hσ.2
  have hI : ∀ e : E, (π e : padicAbsGaloisGroup p) ∈ G0 → (π e : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p →
      ActsOnSecondHomologyBy p a b (MulAut.conjNormal e) (MarkedGraphOfGroups.chE π e) := fun e h1 h2 => hI0 e h1.1 h2
  let ρ : InertiaOfOpenSubgroup p G0 →* MulAut π.ker := ρ0.comp (Subgroup.inclusion hle)
  have hO : isInertiaSectionConjugation p π G0 ρ := ⟨t.comp (Subgroup.inclusion hle), ht1.comp (continuous_subtype_val.subtype_mk _),
    fun σ => ht2 _, fun σ f => ht3 _ f⟩
  have h := inertia_hypotheses_of_open_subgroup_action_atEveryPrime hp hG0 hπ hP hS hI hWE hO
  have hN := noStableProcyclicClass_inertia_atEveryPrime hp hY hNS inf_le_right hO
  obtain ⟨A, θ, hθ, hθπ, hA⟩ := CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.Lc.lc_cross_atEveryPrime p π hΓ hπ hsurj G0 hG0 inf_le_right ρ hO a b h hWE
  obtain ⟨T, hTw⟩ := hT _ A hN
  obtain ⟨G3, s0, hG3, hs0c, hs0⟩ := CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.surfaceGroupCrossedProduct_Sec_atEveryPrime p _ A T
  let s : G3 →* E := θ.comp s0
  have hsc : Continuous s := hθ.comp hs0c
  have hs : ∀ σ : G3, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = σ := fun σ => (hθπ (s0 σ)).trans (hs0 σ)
  let ρ3 : G3 →* MulAut π.ker := MulAut.conjNormal.comp s
  have hρ3 : ∀ (σ : G3) (v : π.ker), ((ρ3 σ v : π.ker) : E) = s σ * v * (s σ)⁻¹ :=
    fun σ v => MulAut.conjNormal_apply _ _
  have hO3 : isInertiaSectionConjugation p π G3 (ρ3.comp (inertiaInclusion p G3)) :=
    ⟨s.comp (inertiaInclusion p G3), hsc.comp (continuous_subgroupInclusion p G3), fun τ => hs _, fun τ v => MulAut.conjNormal_apply _ _⟩
  have h3 : ∀ e : E, (π e : padicAbsGaloisGroup p) ∈ G3 → (π e : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → (π e : padicAbsGaloisGroup p) ∈ G0 :=
    fun e h1 h2 => (A.mem ⟨π e, h2⟩).2 (by
      have k := (s0 ⟨π e, h1⟩).right.2
      rw [hs0] at k
      exact k)
  have k := inertia_hypotheses_of_open_subgroup_action_atEveryPrime hp hG3 hπ hP hS (fun e h1 h2 => hI e (h3 e h1 h2) h2) hWE hO3
  obtain ⟨m1, m2⟩ := CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.surfaceGroupCrossedProduct_Trf_atEveryPrime p _ _ A (arithmeticActionOfSectionAtEveryPrime hπ hG3 s hsc hs k) (MulEquiv.refl π.ker) continuous_id
    ⟨⊤, isOpen_univ, fun τ τ' _ e => by
      obtain ⟨x, hx1, hx2⟩ := hA τ
      have hπe : π x = π (s τ') := Subtype.ext (hx1.trans ((hs τ').trans e).symm)
      let u : π.ker := ⟨x * (s τ')⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, hπe, mul_inv_cancel]⟩
      have hu : (u : E) = x * (s τ')⁻¹ := rfl
      have key : ∀ y : π.ker, MulAut.conjNormal (H := π.ker) x y = u * ρ3 τ' y * u⁻¹ := fun y => by
        apply Subtype.ext
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hρ3 τ' y, hu, MulAut.conjNormal_apply]
        group
      refine ⟨u, fun y => ?_⟩
      rw [hx2]
      exact key y⟩
  obtain ⟨T', hT'⟩ := m1 T hTw
  exact ⟨G3, ρ3, ⟨hG3, continuous_id, s, hsc, hs, hρ3⟩,
    CharacterOnH2FromWeights.T.ClosedSurfaceTowers.closedSurfaceTowers_End_atEveryPrime p _ (arithmeticActionOfSectionAtEveryPrime hπ hG3 s hsc hs k)
      ⟨T', hT', CharacterOnH2FromWeights.T.UnramifiedTowerOpen.unramifiedTowerOpen_Op_atEveryPrime p _ _ T' hT'⟩ (m2 (hPt _ A hN))⟩

theorem completeCurveLocalTheorem_of_inertiaChiOnH2Iff_atEveryPrime (hI : InertiaChiOnH2IffAtEveryPrime p) : CompleteCurveLocalTheoremFromWeightsAtEveryPrime p := by
  intro hp Γ E _ _ _ _ _ _ π g a b a1 a2 a3 a4 a5
  refine ⟨fun ⟨a6, a7, a8⟩ => ?_, fun h => ?_⟩
  · obtain ⟨G3, ρ3, b1, b2⟩ := exists_open_section_isCurve_atEveryPrime hp ((hI hp Γ E π g a b ⟨a1, a2, a3, a4, a5, a6⟩).2.1 a7) a8
    exact nonsplit_descent_holds_atEveryPrime p hp Γ E π g G3 ρ3 a1 a2 a3 a4 a5.1 b1 b2
  · obtain ⟨h1, h2, -, h3⟩ := localConverseProPExtension_holds_atEveryPrime p hp Γ E π g a b a1 a2 a3 a4 a5 h
    exact ⟨h2, (hI hp Γ E π g a b ⟨a1, a2, a3, a4, a5, h2⟩).1.2 ⟨⊤, isOpen_univ, fun e _ _ => h1 e⟩, h3⟩

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.InertiaLocalTheorem
