import Gln.ArtinConjecture.GaloisFields.Analysis.SpectralTheorem.RieszRepresentation
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Complex WeakDual BoundedContinuousFunction
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.CommutingSpectralTheorem

variable {ι : Type} [Countable ι] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem calc_exists (T : ι → H →L[ℂ] H)
    (hT : ∀ i j, Commute (T i) (T j) ∧ Commute (T i) (star (T j))) :
    ∃ μ hat, Calc T μ hat := by
  let S0 : StarSubalgebra ℂ (H →L[ℂ] H) := StarAlgebra.adjoin ℂ (Set.range T)
  have hcomm : IsMulCommutative S0 := StarAlgebra.isMulCommutative_adjoin ℂ
    (by rintro _ ⟨i, rfl⟩; exact ⟨(hT i i).2.symm⟩)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact (hT i j).1)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact (hT i j).2)
  let Al := S0.topologicalClosure
  have hcl : IsClosed (Al : Set (H →L[ℂ] H)) := S0.isClosed_topologicalClosure
  letI : CommRing Al := S0.commRingTopologicalClosure fun x y => hcomm.is_comm.comm x y
  letI : CommCStarAlgebra Al := { }
  letI : MeasurableSpace (characterSpace ℂ Al) := borel _
  haveI : BorelSpace (characterSpace ℂ Al) := ⟨rfl⟩
  let k : C(characterSpace ℂ Al, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) := (StarSubalgebra.subtype Al).comp
    (StarAlgHom.ofClass (gelfandStarTransform Al).symm : C(characterSpace ℂ Al, ℂ) →⋆ₐ[ℂ] Al)
  obtain ⟨ν, hνfin, hν⟩ := rieszG k
  have mem : ∀ i, T i ∈ Al := fun i =>
    S0.le_topologicalClosure (StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩)
  let e : characterSpace ℂ Al → (ι → ℂ) := fun χ i => χ ⟨T i, mem i⟩
  have he : Continuous e := continuous_pi fun i => map_continuous (gelfandTransform ℂ Al ⟨T i, mem i⟩)
  have hbox : ∀ χ i, ‖e χ i‖ ≤ ‖T i‖ := by
    intro χ i
    rcases subsingleton_or_nontrivial H with hH | hH
    · exfalso
      have h10 : (1 : Al) = 0 := Subtype.ext (ContinuousLinearMap.ext fun x => Subsingleton.elim _ _)
      have := congrArg (fun a => χ a) h10
      simp only [map_one, map_zero] at this
      exact one_ne_zero this
    · have := spectrum.norm_le_norm_of_mem (WeakDual.CharacterSpace.apply_mem_spectrum χ (⟨T i, mem i⟩ : Al))
      exact this
  let cmp : ((ι → ℂ) →ᵇ ℂ) → C(characterSpace ℂ Al, ℂ) := fun g => ⟨fun χ => g (e χ), g.continuous.comp he⟩
  have hms : MeasurableSet {x : ι → ℂ | ∀ i, ‖x i‖ ≤ ‖T i‖} := by
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i =>
      (isClosed_le ((continuous_apply i).norm) continuous_const).measurableSet
  refine ⟨fun w => (ν w).map e, fun g => k (cmp g), ⟨fun w => ?_, fun w => ?_, fun g w => ?_, ?_,
    fun g g' => ?_, fun g => ?_, fun A' hA g => ?_, fun i g hg => ?_⟩⟩
  · haveI := hνfin w; infer_instance
  · rw [ae_map_iff he.measurable.aemeasurable hms]
    exact Filter.Eventually.of_forall fun χ i => hbox χ i
  · rw [integral_map he.measurable.aemeasurable g.continuous.aestronglyMeasurable]
    exact hν (cmp g) w
  · have : cmp 1 = 1 := by ext; rfl
    rw [this, map_one]
  · have : cmp (g * g') = cmp g * cmp g' := by ext; rfl
    rw [this, map_mul]
  · have : cmp (star g) = star (cmp g) := by ext; rfl
    rw [this, map_star]
  · have hA' : A' ∈ StarSubalgebra.centralizer ℂ (Set.range T) :=
      (StarSubalgebra.mem_centralizer_iff ℂ).2 (by
        rintro _ ⟨i, rfl⟩; exact ⟨(hA i).1.eq.symm, (hA i).2.eq.symm⟩)
    have hle := StarSubalgebra.topologicalClosure_adjoin_le_centralizer_centralizer ℂ (Set.range T)
    have ha := hle ((gelfandStarTransform Al).symm (cmp g)).2
    rw [StarSubalgebra.mem_centralizer_iff ℂ] at ha
    exact (ha _ hA').1
  · have : cmp g = gelfandStarTransform Al ⟨T i, mem i⟩ := by
      ext χ
      rw [gelfandStarTransform_apply_apply]
      exact hg (e χ) (hbox χ i)
    have h2 : (gelfandStarTransform Al).symm (cmp g) = ⟨T i, mem i⟩ :=
      (StarAlgEquiv.symm_apply_eq _).2 this
    exact congrArg Subtype.val h2

end ArtinGaloisProofs.CommutingSpectralTheorem
