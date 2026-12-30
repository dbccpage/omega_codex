import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GeneratingCurves.Defs
import Gln.AnabelianGeometry.Foundations.Curves.RationalDivisors.Subgroup
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.Values

noncomputable section

open Classical

namespace PadicSections.G.JacobianGenerationLemma

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

theorem jGl_of (hRb : Rb) : PadicSections.G.JacobianGeneratingPoints.JGl := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hMd P hP
  have : IsAlgClosed Ω := hU.2.2.1
  have hdeg1 : ∀ V : C.CurvePlace₂, V.deg = 1 := (PadicSections.V.CBaseT_base Ω C.F hMd.1.1).2.2.2.2.2.1
  set L := C.ptF (k0 K k Ω) P with hL
  obtain ⟨G, -, hPt, hX⟩ := placeDivisorFifthStatement_of hRb p K k Ω hp hU C hMd.1 L
  have hPv := placeDivisorSecondStatement_holds p K k Ω hp hU C hMd.1
  have hPP : C.IsRationalPointOver L P := (hPv L P).2 fun f hf hfP =>
    IntermediateField.subset_adjoin K _
      (Or.inr ⟨f, Subfield.subset_closure (Or.inl hf), hfP, rfl⟩)
  have hPi : C.IsRationalPointOver L C.inf := (hPv L C.inf).2 fun f hf hfi =>
    (bot_le : (⊥ : IntermediateField K Ω) ≤ L) ((hPv ⊥ C.inf).1 hMd.1.2.2.2.2.2.2.2.1 f hf hfi)
  have hmem : C.pnt P - C.pnt C.inf ∈ G := G.sub_mem (hPt P hPP) (hPt _ hPi)
  have hd : ∀ V : C.CurvePlace₂, HDiv.deg (C.pnt V) = 1 := by
    intro V
    rw [HDiv.deg, Cv.pnt, Finsupp.sum_single_index (by simp), hdeg1 V]
    simp
  have hdiv0 : C.pnt P - C.pnt C.inf ∈ B.DegreeZeroDivisors Ω C.F := by
    show degHom Ω C.F (C.pnt P - C.pnt C.inf) = 0
    rw [map_sub]
    show HDiv.deg (C.pnt P) - HDiv.deg (C.pnt C.inf) = 0
    rw [hd, hd, sub_self]
  have hfl : C.fl (C.pnt P - C.pnt C.inf) ≤ L :=
    ((hX _ hdiv0).1).2 ⟨0, (B.Prin Ω C.F).zero_mem, by rw [add_zero]; exact hmem⟩
  intro a ha
  exact IntermediateField.subset_adjoin k _ (hfl ha)

end PadicSections.G.JacobianGenerationLemma
