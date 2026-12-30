import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ResidueTheorem

open MvPolynomial

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues

open AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

theorem residueFormulaPowerCase_thm : residueFormulaPowerCase := by
  intro hKA hT56 hT3 K _ _ _ _ hK d HH _ _ _ _ D' Y _ u M Γ _ x h _ hKH Ω _ _ _ _ hKΩ k _ _ _ _ _ hk N yr hyr b i hi G _ _ _ _ _ ι hι w q a hqa n A B hA hB hBq φ hφ hBX
  subst hBX
  obtain ⟨hth', -, htr⟩ := hKA K hK d HH D' Y u M Γ x h hKH Ω hKΩ k hk a
  let c : K →+* omitVarAlgClosure K d HH Ω k a :=
    (algebraMap k (omitVarAlgClosure K d HH Ω k a)).comp (algebraMap K k)
  have hc : ∀ c0, algebraMap (omitVarAlgClosure K d HH Ω k a) Ω (c c0) =
      algebraMap HH Ω (extensionConstHom K d HH c0) := by
    intro c0
    rw [← hKH, ← hKΩ, IsScalarTower.algebraMap_apply K k Ω]
    rfl
  have hth : ∀ l, l ≠ a → algebraMap (omitVarAlgClosure K d HH Ω k a) Ω (varInOmitVarAlgClosure K d HH Ω k a l) =
      algebraMap HH Ω (extensionVar K d HH l) := by
    intro l hl
    unfold varInOmitVarAlgClosure
    rw [dif_pos (hth' l hl)]
    rfl
  have pres := fun r => t1_theta_pres hK h Ω (omitVarAlgClosure K d HH Ω k a) a c hc
    (varInOmitVarAlgClosure K d HH Ω k a) hth htr (yr r)
  choose inst1 inst2 inst3 hX using pres
  letI := inst1
  letI := inst2
  letI := inst3
  refine localResidueSumFormula_skel K hK d HH D' Y u M Γ x h hKH Ω hKΩ k hk N yr hyr b i hi G ι hι w q a hqa n A
    (X a ^ n) hA hB hBq φ hφ (omitVarAlgClosure K d HH Ω k a) (algebraMap k (omitVarAlgClosure K d HH Ω k a))
    (incidenceParameter K d HH Ω k a q)
    (fun r => IntermediateField.adjoin (omitVarAlgClosure K d HH Ω k a)
      (Set.range fun j => algebraMap HH Ω (u (yr r) j)))
    (fun r => scaledFormCoeffInComponentField K d HH u M Ω k a w (yr r) A (X a ^ n)) ?_ ?_ ?_ ?_
  · intro r
    exact AbsoluteGrothendieck.ResiduesAndForms.C.Res.sum_placeResidue_liesOver (Polynomial.monic_X_sub_C _)
      (Polynomial.irreducible_X_sub_C _) _
  · intro r hBr
    exact hT56 K hK d HH D' Y u M Γ x h hKH Ω hKΩ k hk N yr hyr b i hi G ι hι w q a hqa n A
      (X a ^ n) hA hB hBq φ hφ hX r hBr
  · intro r hBr
    exfalso
    rw [eval₂_pow, eval₂_X] at hBr
    exact pow_ne_zero n ((map_ne_zero _).mpr (h.2.2.2.1 (yr r) a)) hBr
  · exact hT3 K hK d HH D' Y u M Γ x h hKH Ω hKΩ k hk N yr hyr w q a hqa n A hA hX

end AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues
