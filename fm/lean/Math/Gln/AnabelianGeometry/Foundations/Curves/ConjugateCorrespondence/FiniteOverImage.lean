import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.CorrespondenceFiniteOverImage
open PadicSections.B

variable {Ω F L : Type} [Field Ω] [Field F] [Field L] [Algebra Ω F] [Algebra Ω L]

open scoped algebraAdjoinAdjoin in
theorem alg_of_tr (hL : IsFunField Ω L) (x : L) (hx : Transcendental Ω x) : Algebra.IsAlgebraic Ω⟮x⟯ L := by
  obtain ⟨y, hy, hyalg⟩ := hL.2.1
  have hb : IsTranscendenceBasis Ω (fun _ : Unit => y) := by
    refine (algebraicIndependent_unique_type_iff.2 hy).isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [Set.range_const]
    exact IntermediateField.isAlgebraic_adjoin_iff_top.1 hyalg
  have hx' : AlgebraicIndependent Ω (fun _ : Unit => x) := algebraicIndependent_unique_type_iff.2 hx
  have hb' : IsTranscendenceBasis Ω (fun _ : Unit => x) :=
    hx'.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [← hb.cardinalMk_eq_trdeg])
  have := hb'.isAlgebraic_field
  rwa [Set.range_const] at this

theorem fin_over (hF : IsFunField Ω F) (hL : IsFunField Ω L) (p : F →ₐ[Ω] L) :
    Algebra.IsAlgebraic p.fieldRange L ∧ FiniteDimensional p.fieldRange L := by
  obtain ⟨x₀, hx₀, -⟩ := hF.2.1
  have htr : Transcendental Ω (p x₀) := fun h => hx₀ ((isAlgebraic_algHom_iff p p.toRingHom.injective).1 h)
  have h1 := alg_of_tr hL _ htr
  have hle : Ω⟮p x₀⟯ ≤ p.fieldRange := adjoin_simple_le_iff.2 ⟨x₀, rfl⟩
  have halg : Algebra.IsAlgebraic p.fieldRange L := ⟨fun z =>
    IsAlgebraic.tower_top_of_subalgebra_le (A := Ω⟮p x₀⟯.toSubalgebra) (B := p.fieldRange.toSubalgebra) hle
      (h1.isAlgebraic z)⟩
  refine ⟨halg, ?_⟩
  obtain ⟨S, hS⟩ := hL.1
  have htop : adjoin p.fieldRange (S : Set L) = ⊤ := adjoin_eq_top_of_adjoin_eq_top Ω hS
  have : FiniteDimensional p.fieldRange (adjoin p.fieldRange (S : Set L)) :=
    finiteDimensional_adjoin fun x _ => (halg.isAlgebraic x).isIntegral
  rw [htop] at this
  exact (IntermediateField.topEquiv (F := p.fieldRange) (E := L)).toLinearEquiv.finiteDimensional

end PadicSections.G.CorrespondenceFiniteOverImage
