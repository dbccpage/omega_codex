import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.SemidirectProductTransfer.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerTransport.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.SemidirectProductTransfer.SemidirectToCrossed

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Tf
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X X' : BaseAtEveryPrime p}

theorem towers_points_pass_to_semidirect_atEveryPrime : Trf_Cut_atEveryPrime p := by
  intro X X' A A' φ hc hG
  have c2 : Continuous φ.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := φ.toEquiv) hc
  have z1 := AbsoluteGrothendieck.ClosedSurfaceTowers.Tr.tr_cen_atEveryPrime X
  have z2 := AbsoluteGrothendieck.ClosedSurfaceTowers.Tr.tr_cen_atEveryPrime X'
  have hO : intertwinesUpToInner A.ρ1 (fun τ : A'.G1 => A'.ρ1 τ) φ := hG
  have hD : outerActionIsoData A.ρ1 (fun τ : A'.G1 => A'.ρ1 τ) φ := ⟨hc, c2, z1, z2,
    intertwinesUpToInnerNearOne_of_centerFree A.G1_open A'.G1_open A.cont A'.cont A.ρ_one (map_one A'.ρ1) hc z2 hO,
    intertwinesUpToInnerNearOne_of_centerFree A'.G1_open A.G1_open A'.cont A.cont (map_one A'.ρ1) A.ρ_one c2 z1 (out_symm hO)⟩
  refine ⟨fun T hT => ?_, fun hP V' hV' hn => ?_⟩
  · obtain ⟨B', bk, h⟩ := exists_isCorrespondingSubgroup (crossedProductCoordinatesAtEveryPrime A) (semidirectProductCoordinatesAtEveryPrime A') hD T.E
    refine ⟨transportCrossedToSemidirectAtEveryPrime c2 T h, fun z => ?_⟩
    obtain ⟨V, hV, hz⟩ := hT z
    refine ⟨V.comap φ.symm.toMonoidHom, hV.preimage c2, ?_⟩
    have hsub : ∀ g : T.KK, g ∈ T.Frm V → g ∈ (transportCrossedToSemidirectAtEveryPrime c2 T h).Frm (V.comap φ.symm.toMonoidHom) :=
      fun g ⟨w, hw, hg⟩ => ⟨fun v => w (φ.symm v), mem_weightOneHoms_of_mulEquiv_atEveryPrime hD.l2 c2 (fun _ => Iff.rfl) (fun _ => rfl) hV hw,
        form_transportCrossedToSemidirect_atEveryPrime c2 T h (fun _ => Iff.rfl) (fun _ => rfl) hg⟩
    refine IntermediateField.adjoin.mono (Qb p) (E := T.KK) _ _ ?_ hz
    rintro y ⟨g, hg, g', hg', rfl⟩
    exact ⟨g, hsub g hg, g', hsub g' hg', rfl⟩
  have hV : IsOpen ((V'.comap φ.toMonoidHom : Subgroup X.F) : Set X.F) := hV'.preimage hc
  obtain ⟨m, w, Ω, i1, i2, i3, i4, θ, Y, ⟨s1, s2⟩, hθ, hY, hT⟩ := hP _ hV (hn.comap _)
  have hm : ∀ v : X'.F, v ∈ V' ↔ φ.symm v ∈ V'.comap φ.toMonoidHom := fun v => by
    show _ ↔ φ (φ.symm v) ∈ V'
    rw [φ.apply_symm_apply]
  refine ⟨m, fun j v => w j (φ.symm v), Ω, i1, i2, i3, i4, θ, Y,
    ⟨fun j => mem_weightOneHoms_of_mulEquiv_atEveryPrime hD.l2 c2 hm (fun _ => rfl) hV (s1 j), fun u hu => ?_⟩, hθ, ?_, fun T g io hg hg0 h0 => ?_⟩
  · obtain ⟨c, hc⟩ := s2 (fun v => u (φ v)) (mem_weightOneHoms_of_mulEquiv_atEveryPrime hD.l1 hc (fun _ => Iff.rfl) (fun _ => rfl) hV' hu)
    refine ⟨c, fun v hv => ?_⟩
    have := hc (φ.symm v) ((hm v).1 hv)
    rwa [φ.apply_symm_apply] at this
  · rw [AbsoluteGrothendieck.ClosedSurfaceTowers.gVAtEveryPrime, Subgroup.index_comap_of_surjective _ φ.surjective, ← AbsoluteGrothendieck.ClosedSurfaceTowers.Tr.tr_g_atEveryPrime φ hc c2] at hY
    exact hY
  · obtain ⟨B, bk, h⟩ := exists_isCorrespondingSubgroup (semidirectProductCoordinatesAtEveryPrime A') (crossedProductCoordinatesAtEveryPrime A) (outerActionIsoData_symm hD) T.E
    exact hT (transportSemidirectToCrossedAtEveryPrime (φ := φ.symm) hc T h) g io (fun j => form_transportSemidirectToCrossed_atEveryPrime (φ := φ.symm) hc T h (fun _ => Iff.rfl)
      (fun v => congrArg (w j) (φ.symm_apply_apply v).symm) (hg j)) hg0 h0

end

end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Tf
