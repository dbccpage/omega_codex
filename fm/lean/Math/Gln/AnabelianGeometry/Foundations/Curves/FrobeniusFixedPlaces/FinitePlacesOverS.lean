import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusFixedPlaces.StablePlacesOverS

noncomputable section

namespace PadicSections
namespace G
namespace LayerFixedPlaces₂

open B FiniteLevelTraceDefs LayerFrobenius LayerPlacesOver SUnitsModPowers

attribute [local instance] layerConstantAlgebra

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem exists_over (x : HPlace k L) :
    ∃ W : towerPlace k L A l S, W.1.comap (algebraMap L (twT k L A l S)) = x.1 := by
  obtain ⟨W, hW⟩ := PadicSections.K.S3SpecCut.pointExtensionExists_holds L (twT k L A l S) x.1
  refine ⟨⟨W, fun h => x.2.2 ?_, fun c => ?_⟩, hW⟩
  · rw [← hW, h]; ext; simp
  · have := x.2.1 c
    rw [← hW] at this
    exact this

theorem layerPlaces_nonempty (U : Subgroup (towerGaloisGroup₂ k L A l S)) (hne : S.Nonempty) : (layerPlaces₂ U).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨W, hW⟩ := exists_over (A := A) (l := l) (S := S) x
  refine ⟨⟨ptCuspA_res U W, fun c => W.2.2 c, fun h => x.2.2 ?_⟩, x, hx, ?_⟩
  · rw [← hW, ← res_comap U W, h]; ext; simp
  · rw [res_comap U W, hW]

theorem layerPlaces_finite [CompactSpace (towerGaloisGroup₂ k L A l S)] {U : Subgroup (towerGaloisGroup₂ k L A l S)} [U.Normal]
    (hU : IsOpen (U : Set (towerGaloisGroup₂ k L A l S))) (hG : IsGalois L (twT k L A l S))
    (hb : twBase k L A l) (hSfin : S.Finite) : (layerPlaces₂ U).Finite := by
  classical
  haveI : Finite (towerGaloisGroup₂ k L A l S ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  choose Wx hWx using fun x : HPlace k L => exists_over (A := A) (l := l) (S := S) x
  refine (hSfin.biUnion fun x _ => Set.finite_range
    (fun c : towerGaloisGroup₂ k L A l S ⧸ U => (ptCuspA_res U (ptCuspA_act c.out (Wx x))))).preimage
    (f := fun V : HPlace k (towerLayerField U) => V.1) (fun V _ W _ h => Subtype.ext h) |>.subset ?_
  rintro V ⟨x, hx, hVx⟩
  obtain ⟨W, hW⟩ := ptCuspB_surj U V
  have hWl : (Wx x).1.comap (algebraMap L (twT k L A l S)) = W.1.comap (algebraMap L (twT k L A l S)) := by
    rw [hWx x, ← res_comap U W, hW, hVx]
  obtain ⟨d, hd⟩ := towerTransitiveOnPlaces_holds k L A l S hb (Wx x) W hWl
  have hWd : W = ptCuspA_act d (Wx x) := by
    apply Subtype.ext; ext a; rw [ptCuspA_mem_act]; exact hd a
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_range]
  refine ⟨x, hx, (d : towerGaloisGroup₂ k L A l S ⧸ U), ?_⟩
  rw [← hW, hWd]
  have hq : ((d : towerGaloisGroup₂ k L A l S ⧸ U).out : towerGaloisGroup₂ k L A l S ⧸ U) = (d : towerGaloisGroup₂ k L A l S ⧸ U) :=
    QuotientGroup.out_eq' _
  rw [QuotientGroup.eq] at hq
  have e : d = ((d : towerGaloisGroup₂ k L A l S ⧸ U).out * (((d : towerGaloisGroup₂ k L A l S ⧸ U).out)⁻¹ * d) *
      ((d : towerGaloisGroup₂ k L A l S ⧸ U).out)⁻¹) * (d : towerGaloisGroup₂ k L A l S ⧸ U).out := by group
  conv_rhs => rw [e, act_mul]
  exact (ptCuspA_res_act U _ (‹U.Normal›.conj_mem _ hq _) _).symm

end LayerFixedPlaces₂
end G
end PadicSections
