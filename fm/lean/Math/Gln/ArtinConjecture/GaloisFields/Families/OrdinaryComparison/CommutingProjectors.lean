import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.LevelZeroOperators
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.cmp0c

section LinearAlgebra₂
set_option linter.unusedSectionVars false
variable {K V : Type} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem isCompl_part (f : Module.End K V) (P : K → Prop) :
    IsCompl (⨆ a : {a // P a}, f.maxGenEigenspace a.1) (⨆ a : {a // ¬ P a}, f.maxGenEigenspace a.1) := by
  have hind := Module.End.independent_maxGenEigenspace f
  rw [iSup_subtype, iSup_subtype]
  constructor
  · have hd := hind.disjoint_biSup_biSup (s := {a | P a}) (t := {a | ¬ P a})
      (Set.disjoint_left.mpr fun a h1 h2 => h2 h1)
    simpa only [Set.mem_ofPred_eq] using hd
  · rw [codisjoint_iff, ← Module.End.iSup_maxGenEigenspace_eq_top f]
    apply le_antisymm
    · exact sup_le (iSup₂_le fun a _ => le_iSup (fun a => f.maxGenEigenspace a) a)
        (iSup₂_le fun a _ => le_iSup (fun a => f.maxGenEigenspace a) a)
    · refine iSup_le fun a => ?_
      by_cases h : P a
      · exact le_sup_of_le_left (le_iSup₂_of_le a h le_rfl)
      · exact le_sup_of_le_right (le_iSup₂_of_le a h le_rfl)

theorem invt_part (f X : Module.End K V) (h : Commute f X) (P : K → Prop) :
    (⨆ a : {a // P a}, f.maxGenEigenspace a.1) ∈ Module.End.invtSubmodule X := by
  rw [Module.End.mem_invtSubmodule]
  refine iSup_le fun a => ?_
  intro x hx
  have hx' : X x ∈ f.maxGenEigenspace a.1 := Module.End.mapsTo_maxGenEigenspace_of_comm h a.1 hx
  exact (le_iSup (fun a : {a // P a} => f.maxGenEigenspace a.1) a) hx'

theorem exists_proj (f : Module.End K V) (P : K → Prop) :
    ∃ π : Module.End K V, IsIdempotentElem π ∧
      LinearMap.range π = (⨆ a : {a // P a}, f.maxGenEigenspace a.1) ∧
      ∀ X : Module.End K V, Commute f X → Commute π X := by
  have hc := isCompl_part f P
  refine ⟨Submodule.projection _ _ hc, Submodule.isIdempotentElem_projection hc,
    Submodule.range_projection hc, fun X hX => ?_⟩
  rw [LinearMap.IsIdempotentElem.commute_iff (Submodule.isIdempotentElem_projection hc), Submodule.range_projection,
    Submodule.ker_projection]
  exact ⟨invt_part f X hX P, invt_part f X hX (fun a => ¬ P a)⟩

theorem exists_proj_fam {ι : Type} (A : ι → Module.End K V) (P : ι → K → Prop)
    (hA : ∀ i j, Commute (A i) (A j)) (s : Finset ι) :
    ∃ ε : Module.End K V, IsIdempotentElem ε ∧
      LinearMap.range ε = (⨅ i ∈ s, ⨆ a : {a // P i a}, (A i).maxGenEigenspace a.1) ∧
      ∀ X : Module.End K V, (∀ i ∈ s, Commute (A i) X) → Commute ε X := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, IsIdempotentElem.one, ?_, fun X _ => Commute.one_left X⟩
    simp [Module.End.one_eq_id, LinearMap.range_id]
  | insert j s hj ih =>
    obtain ⟨ε, hε, hr, hc⟩ := ih
    obtain ⟨π, hπ, hrπ, hcπ⟩ := exists_proj (A j) (P j)
    have hπε : Commute π ε := (hc π fun i _ => (hcπ (A i) (hA j i)).symm).symm
    refine ⟨π * ε, IsIdempotentElem.mul_of_commute hπε hπ hε, ?_, fun X hX => ?_⟩
    · rw [Finset.iInf_insert, ← hrπ, ← hr]
      ext x
      rw [Submodule.mem_inf, LinearMap.IsIdempotentElem.mem_range_iff (IsIdempotentElem.mul_of_commute hπε hπ hε),
        LinearMap.IsIdempotentElem.mem_range_iff hπ, LinearMap.IsIdempotentElem.mem_range_iff hε]
      constructor
      · intro h
        constructor
        · have : π (π (ε x)) = π x := by rw [show π (ε x) = (π * ε) x from rfl, h]
          rw [← this, show π (π (ε x)) = (π * π) (ε x) from rfl, hπ.eq]
          exact h
        · have : ε ((π * ε) x) = ε x := by rw [h]
          rw [← this, show ε ((π * ε) x) = (ε * (π * ε)) x from rfl, ← mul_assoc, ← hπε.eq, mul_assoc,
            hε.eq]
          exact h
      · rintro ⟨h1, h2⟩
        show π (ε x) = x
        rw [h2, h1]
    · exact (hcπ X (hX j (Finset.mem_insert_self j s))).mul_left
        (hc X fun i hi => hX i (Finset.mem_insert_of_mem hi))

end LinearAlgebra₂

end ArtinGaloisProofs.cmp0c
