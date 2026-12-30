import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.PlacesComparisonStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.RelativeAlgebraicClosure
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Derivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.DerivationChainRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.PlacesUnderIsomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.ResidueChangeOfVariable
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.ResidueConstantExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.CoordinateTranscendence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.PresentationConstantExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.PlacesOverPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.DerivationOnCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.ResidueIntegrandFormula

open MvPolynomial

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
set_option linter.style.haveILetI false

namespace AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues

open AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

theorem dx_algebraMap_ratFunc_X₂ (k : Type) [Field k] [CharZero k] (F : Type) [Field F] [Algebra k F]
    [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [IsScalarTower k (RatFunc k) F] :
    AbsoluteGrothendieck.ResiduesAndForms.C.Res.dx k F (algebraMap (RatFunc k) F RatFunc.X) = 1 := by
  rw [AbsoluteGrothendieck.ResiduesAndForms.C.Res.extendsRatFuncDeriv_dx RatFunc.X, ← RatFunc.algebraMap_X, AbsoluteGrothendieck.ResiduesAndForms.C.Res.ratDeriv_algebraMap_thm,
    Polynomial.derivative_X, map_one, map_one]

theorem residuePlacesComparison_of_lemmas (hch : presentationChainRule) (hpm : placesUnderIsomorphism) (hcv : residueChangeOfVariable) (hce : residueSumConstantExtension)
    (htr : coordinateTranscendence) (hx : presentationConstantExtension) (hpl : placeLiesOverIncidenceIff) (hdv : derivationOnCoordinates) (hhh : scaledFormCoeffFormula) :
    residuePlacesComparison := by
  intro K _ _ _ _ hK d HH _ _ _ _ D' Y _ u M Γ _ x h _ hKH Ω _ _ _ _ hKΩ k _ _ _ _ _ hk N yr hyr b i hi
    G _ _ _ _ _ ι hι w q a hqa n A B hA hB hBq φ hφ _ _ _ hX r hBr
  haveI hCZk : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  haveI : IsAlgClosed (omitVarAlgClosure K d HH Ω k a) := isAlgClosed_omitVarAlgClosure K d HH Ω k a
  have htrb := htr K hK d HH D' Y u M Γ x h hKH Ω hKΩ k hk a (yr r) (b r) (i r) (hi r)
  obtain ⟨Fx, iF, iA, iR, iFD, iT, e, ι', hce', heX, heι⟩ :=
    hx k Ω (omitVarAlgClosure K d HH Ω k a) (fun j => algebraMap HH Ω (u (yr r) j)) (b r) (G r) (ι r) (hι r) htrb
  letI := iF; letI := iA; letI := iR; haveI := iFD; haveI := iT
  have hu0 : ∀ j, u (yr r) j ≠ 0 := h.2.2.2.1 (yr r)
  have hrelD : D' (i r) (u (yr r) (b r)) * u (yr r) a = D' a (u (yr r) (b r)) * u (yr r) (i r) :=
    h.2.2.2.2.2.2.2.1 (yr r) (i r) (b r) a
  have hDa : D' a (u (yr r) (b r)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hrelD
    exact mul_ne_zero (hi r) (hu0 a) hrelD
  have hkΩ' : ∀ c : K, algebraMap k Ω (algebraMap K k c) = algebraMap HH Ω (extensionConstHom K d HH c) := by
    intro c
    rw [← IsScalarTower.algebraMap_apply, hKΩ, hKH]
  have hXb : e (algebraMap (RatFunc (omitVarAlgClosure K d HH Ω k a)) Fx RatFunc.X) =
      ⟨algebraMap HH Ω (u (yr r) (b r)), IntermediateField.subset_adjoin _ _ ⟨b r, rfl⟩⟩ :=
    Subtype.ext heX
  have hdvb := hdv K hK d HH D' Y u M Γ x h hKH Ω hKΩ k hk a (yr r) (hX r) (b r)
  have hc := hch (omitVarAlgClosure K d HH Ω k a) (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (u (yr r) j))) Fx e.symm
    ⟨algebraMap HH Ω (u (yr r) (b r)), IntermediateField.subset_adjoin _ _ ⟨b r, rfl⟩⟩
  rw [← hXb, AlgEquiv.symm_apply_apply, dx_algebraMap_ratFunc_X₂] at hc
  have hcΩ : ((e (AbsoluteGrothendieck.ResiduesAndForms.C.Res.dx (omitVarAlgClosure K d HH Ω k a) Fx
      (e.symm (algebraMap (RatFunc (omitVarAlgClosure K d HH Ω k a)) (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (u (yr r) j))) RatFunc.X))) : (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (u (yr r) j)))) : Ω) *
        algebraMap HH Ω (D' a (u (yr r) (b r))) = 1 := by
    have h1 := congrArg (fun z => ((e z : (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (u (yr r) j)))) : Ω)) hc
    simp only [map_one, map_mul, AlgEquiv.apply_symm_apply, IntermediateField.coe_one,
      IntermediateField.coe_mul] at h1
    rw [hXb, hdvb] at h1
    rw [h1, mul_comm]
  obtain ⟨pe, hpe⟩ := hpm (omitVarAlgClosure K d HH Ω k a) (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (u (yr r) j))) Fx e.symm
  have hres : ∀ V' : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place (omitVarAlgClosure K d HH Ω k a) (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (u (yr r) j))),
      AbsoluteGrothendieck.ResiduesAndForms.C.Res.placeResidue V' (scaledFormCoeffInComponentField K d HH u M Ω k a w (yr r) A B) =
        AbsoluteGrothendieck.ResiduesAndForms.C.Res.placeResidue (pe V') (ι' (φ r)) := by
    intro V'
    rw [hcv (omitVarAlgClosure K d HH Ω k a) (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (u (yr r) j))) Fx e.symm V' (pe V') (hpe V') (scaledFormCoeffInComponentField K d HH u M Ω k a w (yr r) A B)]
    congr 1
    apply e.injective
    apply Subtype.ext
    rw [map_mul, AlgEquiv.apply_symm_apply, IntermediateField.coe_mul, heι, hφ r hBr,
      hhh K hK d HH D' Y u M Γ x h hKH Ω hKΩ k hk a (yr r) w A B,
      eq_inv_of_mul_eq_one_left hcΩ, mul_assoc]
    congr 1
    have hDa' : algebraMap HH Ω (D' a (u (yr r) (b r))) ≠ 0 := (_root_.map_ne_zero _).2 hDa
    have hDi' : algebraMap HH Ω (D' (i r) (u (yr r) (b r))) ≠ 0 := (_root_.map_ne_zero _).2 (hi r)
    have hrelΩ := congrArg (algebraMap HH Ω) hrelD
    simp only [map_mul, map_div₀] at hrelΩ ⊢
    field_simp
    linear_combination (algebraMap HH Ω (M (yr r)) *
      algebraMap HH Ω (∑ j, algebraMap K HH (w j) * u (yr r) j)) * hrelΩ
  have hlink : ∀ (V' : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place (omitVarAlgClosure K d HH Ω k a) (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (u (yr r) j)))) (V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k (G r)),
      AbsoluteGrothendieck.ResiduesAndForms.C.Res.Over ι' (pe V') V →
      ∀ (g : G r) (z : (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (u (yr r) j)))), (z : Ω) = ι r g → (z ∈ V'.1 ↔ g ∈ V.1) := by
    intro V' V hWV g z hz
    have hz' : e.symm z = ι' g := by
      apply e.injective
      apply Subtype.ext
      rw [AlgEquiv.apply_symm_apply, heι, hz]
    rw [← hpe V', ← hWV, ValuationSubring.mem_comap, ValuationSubring.mem_comap]
    exact Iff.of_eq (congrArg (· ∈ (pe V').1) hz')
  have hpl' := fun V' V hWV => hpl K d HH Ω k hk hkΩ' a (u (yr r)) (h.2.2.2.1 (yr r))
    (h.2.2.2.2.2.2.2.2.2.2 (yr r)) (b r) (G r) (ι r) (hι r) (hX r) q hqa V' V (hlink V' V hWV)
  rw [Finset.sum_congr rfl (fun V' _ => hres V')]
  refine (Finset.sum_map _ pe.toEmbedding (fun W => AbsoluteGrothendieck.ResiduesAndForms.C.Res.placeResidue W (ι' (φ r)))).symm.trans ?_
  refine hce k (omitVarAlgClosure K d HH Ω k a) (G r) Fx ι' hce' _ _ ?_ ?_ (φ r)
  · intro W hW V hWV
    obtain ⟨V', hV'T, rfl⟩ := Finset.mem_map.1 hW
    have hL : V' ∈ {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place (omitVarAlgClosure K d HH Ω k a) (IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a) (Set.range fun j => algebraMap HH Ω (u (yr r) j))) |
        AbsoluteGrothendieck.ResiduesAndForms.C.Res.LiesOver V (Polynomial.X - Polynomial.C (incidenceParameter K d HH Ω k a q))} :=
      (Set.Finite.mem_toFinset _).1 hV'T
    exact (hpl' V' V hWV).1 hL
  · intro V hP W hWV
    have hW' : W = pe (pe.symm W) := (pe.apply_symm_apply W).symm
    rw [hW'] at hWV ⊢
    exact Finset.mem_map_of_mem pe.toEmbedding
      ((Set.Finite.mem_toFinset _).2 ((hpl' (pe.symm W) V hWV).2 hP))

theorem residuePlacesComparison_holds : residuePlacesComparison :=
  residuePlacesComparison_of_lemmas presentationChainRule_holds placesUnderIsomorphism_holds residueChangeOfVariable_holds residueSumConstantExtension_holds coordinateTranscendence_holds presentationConstantExtension_holds
    placeLiesOverIncidenceIff_holds derivationOnCoordinates_holds scaledFormCoeffFormula_holds

end AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues
