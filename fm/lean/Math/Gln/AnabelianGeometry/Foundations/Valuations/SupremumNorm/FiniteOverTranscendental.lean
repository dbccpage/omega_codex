import Mathlib
noncomputable section
open IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin
namespace PadicSections.G.LocalCurveModels

theorem isAlgebraic_adjoin_of_transcendental₅ {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]
    (x0 : F) (hx0 : Transcendental Ω x0) (halg : Algebra.IsAlgebraic Ω⟮x0⟯ F)
    (t : F) (ht : Transcendental Ω t) : Algebra.IsAlgebraic Ω⟮t⟯ F := by
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin Ω {x0}) F :=
    Algebra.IsAlgebraic.trans (Algebra.adjoin Ω {x0}) Ω⟮x0⟯ F
  have i0 : AlgebraicIndependent Ω (fun _ : Unit => x0) :=
    algebraicIndependent_unique_type_iff.mpr hx0
  have hr0 : Set.range (fun _ : Unit => x0) = {x0} := Set.range_const
  have b0 : IsTranscendenceBasis Ω (fun _ : Unit => x0) := by
    rw [i0.isTranscendenceBasis_iff_isAlgebraic, hr0]; exact h1
  have hd : Cardinal.mk Unit = Algebra.trdeg Ω F := b0.cardinalMk_eq_trdeg
  have i1 : AlgebraicIndependent Ω (fun _ : Unit => t) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have b1 : IsTranscendenceBasis Ω (fun _ : Unit => t) :=
    i1.isTranscendenceBasis_of_trdeg_le_of_finite hd.symm.le
  have h2 := b1.isAlgebraic_field
  have hr1 : Set.range (fun _ : Unit => t) = {t} := Set.range_const
  rw [hr1] at h2
  exact h2

theorem finiteDimensional_adjoin_of_transcendental₂ {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]
    (hF : (⊤ : IntermediateField Ω F).FG)
    (x0 : F) (hx0 : Transcendental Ω x0) (halg : Algebra.IsAlgebraic Ω⟮x0⟯ F)
    (t : F) (ht : Transcendental Ω t) : FiniteDimensional Ω⟮t⟯ F := by
  have hA := isAlgebraic_adjoin_of_transcendental₅ x0 hx0 halg t ht
  obtain ⟨s, hs⟩ := hF
  have htop : adjoin Ω⟮t⟯ (s : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ adjoin Ω (s : Set F) := by rw [hs]; trivial
    have hle : adjoin Ω (s : Set F) ≤ (adjoin Ω⟮t⟯ (s : Set F)).restrictScalars Ω :=
      adjoin_le_iff.mpr (subset_adjoin Ω⟮t⟯ (s : Set F))
    exact hle hz
  have hfin : FiniteDimensional Ω⟮t⟯ (adjoin Ω⟮t⟯ (s : Set F)) :=
    finiteDimensional_adjoin (fun z _ => (hA.isAlgebraic z).isIntegral)
  rw [htop] at hfin
  exact (IntermediateField.topEquiv (F := Ω⟮t⟯) (E := F)).toLinearEquiv.finiteDimensional

end PadicSections.G.LocalCurveModels
