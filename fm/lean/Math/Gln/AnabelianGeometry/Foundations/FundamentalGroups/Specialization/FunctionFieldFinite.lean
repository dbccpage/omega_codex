import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace G
namespace HR

theorem of_transc {k L : Type} [Field k] [Field L] [Algebra k L] (hL : B.IsFunField k L)
    {z : L} (hz : Transcendental k z) :
    Algebra.IsAlgebraic (IntermediateField.adjoin k {z}) L ∧
      FiniteDimensional (IntermediateField.adjoin k {z}) L := by
  obtain ⟨hfg, ⟨x, hx, hxL⟩, -⟩ := hL
  have hx1 : AlgebraicIndependent k (fun _ : Unit => x) :=
    (algebraicIndependent_singleton_iff (x := fun _ : Unit => x) ()).2 hx
  have hrx : Set.range (fun _ : Unit => x) = {x} := Set.range_const
  have hB : IsTranscendenceBasis k (fun _ : Unit => x) := by
    rw [hx1.isTranscendenceBasis_iff_isAlgebraic, hrx]
    exact IntermediateField.isAlgebraic_adjoin_iff_top.1 hxL
  have htr : Cardinal.mk Unit = Algebra.trdeg k L := hB.cardinalMk_eq_trdeg
  have hz1 : AlgebraicIndependent k (fun _ : Unit => z) :=
    (algebraicIndependent_singleton_iff (x := fun _ : Unit => z) ()).2 hz
  have hBz : IsTranscendenceBasis k (fun _ : Unit => z) :=
    hz1.isTranscendenceBasis_of_trdeg_le_of_finite (le_of_eq htr.symm)
  have halg := hBz.isAlgebraic_field
  rw [show Set.range (fun _ : Unit => z) = {z} from Set.range_const] at halg
  refine ⟨halg, ?_⟩
  obtain ⟨S, hS⟩ := hfg
  set F₀ := IntermediateField.adjoin k {z}
  have htop : IntermediateField.adjoin F₀ (S : Set L) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ IntermediateField.adjoin k (S : Set L) := by rw [hS]; trivial
    have hle : IntermediateField.adjoin k (S : Set L) ≤
        (IntermediateField.adjoin F₀ (S : Set L)).restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff]
      intro s hs
      exact IntermediateField.subset_adjoin F₀ _ hs
    exact hle hy
  have hfd : FiniteDimensional F₀ (IntermediateField.adjoin F₀ (S : Set L)) :=
    IntermediateField.finiteDimensional_adjoin (fun s _ => Algebra.IsIntegral.isIntegral s)
  rw [htop] at hfd
  exact (IntermediateField.topEquiv (F := F₀) (E := L)).toLinearEquiv.finiteDimensional

end HR
end G
end PadicSections
