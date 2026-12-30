import Gln.AnabelianGeometry.Foundations.Curves.Shafarevich.IsomorphicReductions
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.TableBaseChange
import Gln.AnabelianGeometry.Foundations.Curves.Curves.MultiplicationTable.MonomialIndependence
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.AlgebraicNumbers.ResidueFieldAlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaussValuation.ResidueMap
import Gln.AnabelianGeometry.Foundations.Curves.Curves.NormalityGenus.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.AlmostAllPlaces

noncomputable section

namespace PadicSections.G.GoodReductionExistence
open _root_.PadicSections.B _root_.PadicSections.V PadicSections.G.ShafarevichCurves IsLocalRing

theorem exists_goodRed_labelledCurveModuli {E : Type} [Field E] [IsAlgClosed E] {L : Type} [Field L] [Algebra E L]
    {T : Finset L} (D : DegreeOnePlaceMulTable E L T) (O : ValuationSubring E)
    (hΛ : UnitsClosureSubring D.Z ≤ O.toSubring) :
    ∃ (Fb : Type) (_ : Field Fb) (_ : Algebra (ResidueField O) Fb) (G : GoodRed E O L Fb), IsReductionOfMulTable D G := by
  classical
  let ψ : UnitsClosureSubring D.Z →+* O := (UnitsClosureSubring D.Z).subtype.codRestrict O (fun z => hΛ z.2)
  have hψ : (algebraMap O E).comp ψ = (UnitsClosureSubring D.Z).subtype := RingHom.ext fun _ => rfl
  have hrelE : SatisfiesMulTable (algebraMap E L) (fun i j l => (D.c i j l).map (UnitsClosureSubring D.Z).subtype) D.x D.om :=
    satisfiesMulTable_map _ _ D.rel
  have hrelO : SatisfiesMulTable ((algebraMap E L).comp (algebraMap O E))
      (fun i j l => (D.c i j l).map ψ) D.x D.om := by
    apply satisfiesMulTable_map
    rw [RingHom.comp_assoc, hψ]
    exact D.rel
  obtain ⟨-, hnormE⟩ := D.fibre E (UnitsClosureSubring D.Z).subtype
  obtain ⟨hfunE, hgenusE, -, hrkE⟩ := table_normality_lemma E D.m D.d _ (mulTableDegreeCondition_map _ D.deg) hnormE L _ _
    hrelE D.indep D.gen
  have : IsAlgClosed (ResidueField O) := residueFieldIsAlgClosed_holds E O
  have hck : (fun i j l => ((D.c i j l).map ψ).map (residue O)) =
      fun i j l => (D.c i j l).map ((residue O).comp ψ) := by
    funext i j l
    rw [Polynomial.map_map]
  obtain ⟨hdomk, hnormk⟩ := D.fibre (ResidueField O) ((residue O).comp ψ)
  have hfreek := table_monomials_linearIndependent E L T D (ResidueField O) ((residue O).comp ψ)
  rw [← hck] at hdomk hnormk hfreek
  have hdegk : MulTableDegreeCondition D.m D.d (fun i j l => ((D.c i j l).map ψ).map (residue O)) := by
    rw [hck]
    exact mulTableDegreeCondition_map _ D.deg
  obtain ⟨A, hxA, homA, res, hint, hval, hsurj, hres0, hconst, hresx, hresom, hunit⟩ :=
    table_gauss_valuation E O L D.m (fun i j l => (D.c i j l).map ψ) _ _ hrelO D.indep D.gen hdomk hfreek
  obtain ⟨hfunk, hgenusk, htrk, hrkk⟩ := tableRing_fractionRing_finrank table_normality_lemma
    (fun i j l => ((D.c i j l).map ψ).map (residue O)) hdegk hdomk hnormk hfreek
  let G : GoodRed E O L _ :=
    { A := A, int_iff := hint, val_surj := hval, res := res, res_surj := hsurj,
      res_eq_zero := hres0, res_const := fun e he => hconst e he _, genus := PoleOrderGapCount D.d,
      fun_F := hfunE, isFunField_reduction := hfunk, genus_F := hgenusE, isGenus_reduction := hgenusk }
  have hredx : G.red D.x = MulTableGenericPoint _ D.m _ none := by
    rw [Defs_red_mem G hxA]
    exact hresx
  have hredom : ∀ i, G.red (D.om i) = MulTableGenericPoint _ D.m _ (some i) := fun i => by
    rw [Defs_red_mem G (homA i)]
    exact hresom i
  have hnd : G.NoDefectBy D.x := by
    refine ⟨hxA, ?_, ?_, ?_⟩
    · rw [hredx]; exact htrk
    · rw [hrkE]; omega
    · rw [hredx, hrkE, hrkk]
  have := hdomk
  refine ⟨_, inferInstance, inferInstance, G, hΛ, hnd, homA, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨p, q, ⟨a, ha⟩, ⟨b, hb⟩, hfq⟩ := D.rep f hf
    have hev : ∀ r : ℕ × Fin (D.m + 1) →₀ UnitsClosureSubring D.Z,
        MulTableEval ((algebraMap E L).comp (algebraMap O E)) D.x D.om (r.mapRange ψ ψ.map_zero) =
        MulTableEval ((algebraMap E L).comp (UnitsClosureSubring D.Z).subtype) D.x D.om r := by
      intro r
      rw [← mulTableEval_comp, RingHom.comp_assoc, hψ]
    have hp := hunit (p.mapRange ψ ψ.map_zero) ⟨a, by rw [Finsupp.mapRange_apply]; exact ha.map ψ⟩
    have hq := hunit (q.mapRange ψ ψ.map_zero) ⟨b, by rw [Finsupp.mapRange_apply]; exact hb.map ψ⟩
    rw [hev] at hp hq
    have := congrArg A.valuation hfq
    rw [map_mul, hq.2, hp.2, mul_one] at this
    exact this
  · have h := frac_indep hfreek
    simp only [hredx, hredom]
    exact h
  · have e : (Set.range fun i => G.red (D.om i)) = Set.range fun i => MulTableGenericPoint _ D.m _ (some i) := by
      simp only [hredom]
    rw [hredx, e]
    exact frac_gen _

theorem isomorphicReductionsFiniteSet_holds : PadicSections.G.ShafarevichCurves.IsomorphicReductionsFiniteSet := by
  classical
  intro K _ _ L _ _ T D
  refine ⟨D.Z ∪ D.Z.image (fun z => z⁻¹), fun u _ hZ => ?_⟩
  have hΛ : UnitsClosureSubring D.Z ≤ u.toSubring := by
    refine Subring.closure_le.2 ?_
    rintro y (hy | ⟨z, hz, rfl⟩)
    · exact hZ y (Finset.mem_union_left _ hy)
    · exact hZ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))
  exact exists_goodRed_labelledCurveModuli D u hΛ

end PadicSections.G.GoodReductionExistence
