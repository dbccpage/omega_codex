import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.GaloisAction.Part26

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

private theorem ratio_eq_of_affS_rel {I : Type} (i j k l : I) (hkl : k ≠ l) (a b : PlaneConfiguration I)
    (h : (affineSetoid I).r a b) : (a.1 i - a.1 j) / (a.1 k - a.1 l) = (b.1 i - b.1 j) / (b.1 k - b.1 l) := by
  obtain ⟨c, d, hc, e⟩ := h
  have hne : a.1 k - a.1 l ≠ 0 := sub_ne_zero.mpr (a.2.ne hkl)
  rw [e i, e j, e k, e l,
    show c * a.1 i + d - (c * a.1 j + d) = c * (a.1 i - a.1 j) by ring,
    show c * a.1 k + d - (c * a.1 l + d) = c * (a.1 k - a.1 l) by ring,
    mul_div_mul_left _ _ hc]

def DifferenceRatio {I : Type} (i j k l : I) (hkl : k ≠ l) : C(M I, ℂ) :=
  ⟨Quotient.lift (s := affineSetoid I) (fun a : PlaneConfiguration I => (a.1 i - a.1 j) / (a.1 k - a.1 l)) (ratio_eq_of_affS_rel i j k l hkl), by
    apply Continuous.quotient_lift
    have c1 : ∀ m : I, Continuous (fun a : PlaneConfiguration I => a.1 m) := fun m =>
      (continuous_apply m).comp continuous_subtype_val
    exact ((c1 i).sub (c1 j)).div ((c1 k).sub (c1 l))
      (fun a => sub_ne_zero.mpr (a.2.ne hkl))⟩

theorem differenceRatio_mk {I : Type} (i j k l : I) (hkl : k ≠ l) (a : PlaneConfiguration I) :
    DifferenceRatio i j k l hkl (mk a) = (a.1 i - a.1 j) / (a.1 k - a.1 l) := rfl

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
