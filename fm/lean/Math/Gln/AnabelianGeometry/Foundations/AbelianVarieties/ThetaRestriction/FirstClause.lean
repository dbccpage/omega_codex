import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.DivisorSum
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.DivisorIndependence

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace FirstClause

open CoefficientProduct

theorem thetaRestrictionFirstClause_of (hJh : PlaceDivisorSeventhStatement) (hLd : PlaceDivisorFourthStatement) : Clauses₂.ThetaProductFormula := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T Φ d η i L n A f e hJ hL hn hA hf he Y Bs hsum
  have : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨hF, -, -, -, -, -, -, -, -, hκ, -⟩ := hC.1
  obtain ⟨-, -, hZ⟩ := hJh p K k Ω hp hU C hC.1 Φ d hJ.2.1
  have h3 : B.degHom Ω C.F (C.pnt C.inf) = 1 :=
    Cv.deg_single_one_of_place_deg_one₂ (fun V => PadicSections.V.CPDeg1_main Ω C.F hF V) C.inf
  have hdeg : ∀ j, (zj C T i Y Bs j).deg = (C.g : ℤ) := by
    intro j
    have h1 : B.degHom Ω C.F (i (Bs j) : C.Dv) = 0 := (i (Bs j)).2
    have h2 : B.degHom Ω C.F (i Y : C.Dv) = 0 := (i Y).2
    change B.degHom Ω C.F (C.κ + (i Y : C.Dv) + C.pnt C.inf + (i (Bs j) : C.Dv)) = _
    rw [map_add, map_add, map_add, h1, h2, h3]
    change C.κ.deg + 0 + 1 + 0 = _
    rw [hκ]; ring
  choose h hh using fun j => hZ (zj C T i Y Bs j) (hdeg j)
  have hInL : ∀ j, B.InL (zj C T i Y Bs j) (h j) := fun j => Cv.curveDivisor_inL_of_mem_riemannRochSpace (hh j).1
  refine ⟨∏ j, Additive.toMul (η (i Y + i (Bs j))), ∏ j, h j, ?_, fun V => ?_⟩
  · rw [← sum_restrictionDivisor_eq C T i A Y Bs hsum]
    exact Submodule.subset_span (RiemannRochSpaceProducts.mem_riemannRochSpace_prod _ _ hInL)
  · have ht := Φ.ht V
    obtain ⟨-, hcf⟩ := laurentCoeff_prod V (Φ.t V)
      (fun f f' m m' h1 h2 => hLd p K k Ω hp hU C hC.1 V (Φ.t V) f f' m m' ht h1 h2) ht
      (fun j => zj C T i Y Bs j V) h (fun j => hInL j V (Φ.t V) ht)
    have hsV : ∑ j, zj C T i Y Bs j V = Clauses₂.zZ C T i n A Y V := by
      rw [← Finsupp.finsetSum_apply, sum_restrictionDivisor_eq C T i A Y Bs hsum]
    have hval : ∀ j, T.ϑ (Y + e V + Bs j) =
        ((Additive.toMul (η (i (e V))) : Ωˣ) : Ω) * ((Additive.toMul (η (i Y + i (Bs j))) : Ωˣ) : Ω) *
          (Cv.sg Φ (zj C T i Y Bs j) V * C.cf V (Φ.t V) (zj C T i Y Bs j V) (h j)) := by
      intro j
      rw [hJ.2.2.2.1]
      have hi : i (Y + e V + Bs j) = i (e V) + (i Y + i (Bs j)) := by
        rw [map_add, map_add]; abel
      have hd : d (C.κ + (i (Y + e V + Bs j) : C.Dv)) = d (zj C T i Y Bs j - C.pnt V) := by
        congr 1
        rw [hi, AddSubgroup.coe_add, AddSubgroup.coe_add, he V]
        unfold zj; abel
      rw [hd, (hh j).2 V, hi, map_add, toMul_add, Units.val_mul]
    unfold ThetaVarietyData.ThetaTranslateProduct
    simp only [hval, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← RiemannRochSpaceProducts.frameSign_sum, sum_restrictionDivisor_eq C T i A Y Bs hsum, ← hcf, hsV, Units.coe_prod]
    ring

end FirstClause

end PadicSections.G.ThetaVarieties
