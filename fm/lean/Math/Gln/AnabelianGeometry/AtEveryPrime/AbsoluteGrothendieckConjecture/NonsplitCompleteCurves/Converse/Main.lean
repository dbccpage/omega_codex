import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.Converse.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.CompleteCurveRecognition.WeightsFromJets
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Converse.ActionOnForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.Converse.CyclotomicCharacterOnForm

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Cv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]

theorem secondHomology_condition_of_curve_extension_atEveryPrime (hp : 2 ≤ p) (pr : E →* Γ) (hpc : Continuous pr) {g : ℕ} {a0 b0 : Fin g → (⊤ : Subgroup pr.ker)}
    (hab : SurfSys p ⊤ g a0 b0) (hX : CrossedProductExtension.IsCurveE p pr.ker.subtype pr (Fin.elim0 : Fin 0 → pr.ker) g) :
    H2E p pr a0 b0 := by
  classical
  have : CompactSpace pr.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p pr hpc
  obtain ⟨M, _, _, _, _, _, b, S, π, a, ε, Φ, rfl, -, hS, hc, hsu, hk, hσ, hΦi, -, hΦγ, hΦa, -, hε, -⟩ := hX
  obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun V hV => by
    obtain ⟨c, -⟩ := (hS V).1 hV
    exact c.elim0
  have hπ : CurveSurfaceGroup.Grp p ∅ π := ⟨hc, hsu, fun γ => (hk γ).trans (CurveSurfaceGroup.fixesMaxProPUnramifiedOutside_iff₂ ∅ γ)⟩
  intro e l l' hl hl'
  obtain ⟨T, hT⟩ := SmoothCurveNoNode.LocalSection.exists_algebraicClosure_aut_extending (CrossedProductExtension.Fx π) (Φ e)
  have hTM : ∀ z : M, T (algebraMap M (AlgebraicClosure M) z) =
      algebraMap M (AlgebraicClosure M) (a (pr e) z) := fun z => by
    have h1 := hT (algebraMap M (CrossedProductExtension.Fx π) z)
    rw [hΦa] at h1
    exact h1
  exact semilinear_acts_on_form_by_cyclotomic_character_atEveryPrime hp π hπ hε hab (pr e : padicAbsGaloisGroup p) (a (pr e)) (hσ (pr e)).1 T hTM (MulAut.conjNormal e)
    (fun γ γ' h => Subtype.ext (by
      rw [MulAut.conjNormal_apply]
      exact SmoothCurveNoNode.LocalSection.lift_conj_galois_action pr.ker.subtype Φ hΦi hΦγ T e (fun z => (hT z).symm) γ γ' h)) l l' hl hl'

theorem closedSurfaceExtension_converse_atEveryPrime (p : ℕ) [Fact p.Prime] : Conv_Of_atEveryPrime p := by
  intro hNSC hp Γ E _ _ _ _ _ _ π g a b hΓ hπ hsu _ hab hX
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hπ
  obtain ⟨-, G3, H0, ρ3, ρ, hS, hA, hC⟩ := SmoothCurveNoNode.curve_group_section_holds p Γ E π g 0 _ hΓ hπ hsu hX
  obtain ⟨hG, hW, hT, ⟨G4, H4, ρ4, ρ', k1, k2, k3, k4⟩, -, hH⟩ :=
    AbsoluteGrothendieck.ClosedSurfaceTowers.Cv.localTheoremConverse_holds₅_atEveryPrime p hp G3 H0 π.ker ρ3 ρ g hab.1 hA hC
  refine ⟨secondHomology_condition_of_curve_extension_atEveryPrime hp π hπ hab hX, SmoothCurveNoNode.smoothCurve_WE_holds p Γ G3 H0 E π.ker π _ ρ3 ρ hπ hS hA hT hW, ?_, ?_⟩
  · obtain rfl : H4 = ClosedSurfaceGroups.InertiaOfOpenSubgroup p G4 := Subgroup.ext k2.2.2.1
    have hG4 := (AbsoluteGrothendieck.ClosedSurfaceTowers.CompleteCurveRecognition.as_tw_atEveryPrime hG hA (hH a b hab) k1 k2 k3).1
    have h5 : InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ a b := fun σ l l' hl hl' => by
      rw [← hA.2.2.2 σ ⟨_, (hA.2.2.1 σ).1 σ.2⟩ rfl]
      exact hH a b hab _ l l' hl hl'
    have hZ : ∀ f : π.ker, (∀ y, f * y = y * f) → f = 1 :=
      AbsoluteGrothendieck.ClosedSurfaceTowers.Tr.tr_cen_atEveryPrime (⟨H0, π.ker, ρ, g, a, b, ⟨hG, hab, h5⟩, hW⟩ : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p)
    obtain ⟨-, -, s, hsc, hs, hρ⟩ := hS
    let j : ClosedSurfaceGroups.InertiaOfOpenSubgroup p G4 →* G3 := ((padicInertiaSubgroup p).subtype.comp (ClosedSurfaceGroups.InertiaOfOpenSubgroup p G4).subtype).codRestrict G3 fun τ => k1 τ.2
    have hj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    obtain ⟨s', c1, c2, c3⟩ := exists_section_action_eq_conj π hπ hZ (s.comp j) (hsc.comp hj) ρ' hG4.2.2.2.2.1 fun τ => by
      obtain ⟨u, hu⟩ := k3 ⟨_, τ.2⟩ (j τ) rfl
      refine ⟨u, fun y => ?_⟩
      rw [← k2.2.2.2 τ ⟨_, τ.2⟩ rfl, hu, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
      exact congrArg (fun z : E => (u : E) * z * (u : E)⁻¹) (hρ (j τ) y)
    refine ⟨G4, ρ', ⟨k2.1, fun σ hσ => ?_, s', c1, fun σ => ?_, c3⟩, hG4.2.2.2.2.2, k4⟩
    · have := (π (s ⟨σ, k1 hσ⟩)).2
      rwa [hs] at this
    · rw [c2]
      exact hs (j σ)
  · have h := (SmoothCurveNoNode.smoothCurve_NS_holds p Γ G3 E π.ker π _ ρ3 0 Fin.elim0 hπ hS).2 (hNSC hp G3 H0 π.ker ρ3 ρ g hab.1 hA hC)
    convert h using 1

end

end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Cv
