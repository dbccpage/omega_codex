import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.DiagonalPair

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace GenusAscent

open scoped IntermediateField.algebraAdjoinAdjoin

theorem genus_unique {k F : Type} [Field k] [Field F] [Algebra k F] {g g' : ℤ}
    (hg : B.IsGenus k F g) (hg' : B.IsGenus k F g') : g = g' := by
  obtain ⟨D, hD⟩ := hg.2
  obtain ⟨D', hD'⟩ := hg'.2
  have h1 := (hg'.1 D).2
  have h2 := (hg.1 D').2
  omega

theorem isTranscendenceBasis_singleton_of_funField {k E : Type} [Field k] [Field E] [Algebra k E] (hE : B.IsFunField k E) (w : E)
    (hw : Transcendental k w) : IsTranscendenceBasis k ![w] := by
  obtain ⟨y, -, hyalg⟩ := hE.2.1
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin k ({y} : Set E)) E :=
    (IntermediateField.isAlgebraic_adjoin_iff_top).1 hyalg
  have h2 : Algebra.trdeg k E ≤ Cardinal.mk ({y} : Set E) :=
    Algebra.IsAlgebraic.trdeg_le_cardinalMk k ({y} : Set E)
  apply AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite
    (algebraicIndependent_iff_transcendental.2 hw)
  simpa using h2

theorem fin_of {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
    [Algebra F E] [IsScalarTower k F E] (hfg : (⊤ : IntermediateField k E).FG)
    [Algebra.IsAlgebraic F E] : FiniteDimensional F E := by
  obtain ⟨S, hS⟩ := hfg
  have hle : IntermediateField.adjoin k (S : Set E) ≤
      (IntermediateField.adjoin F (S : Set E)).restrictScalars k :=
    IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin F (S : Set E))
  have htop : IntermediateField.adjoin F (S : Set E) = ⊤ := by
    rw [eq_top_iff]
    intro e _
    have : e ∈ IntermediateField.adjoin k (S : Set E) := by rw [hS]; trivial
    exact hle this
  have : FiniteDimensional F (IntermediateField.adjoin F (S : Set E)) :=
    IntermediateField.finiteDimensional_adjoin
      (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  rw [htop] at this
  exact (IntermediateField.topEquiv (F := F) (E := E)).toLinearEquiv.finiteDimensional

theorem hGenUp (hHw : FunctionFieldRiemannHurwitz) (hGE : NonHyperellipticDiagonalPair.GenEx) : NonHyperellipticDiagonalPair.HGenUp := by
  intro k F E _ _ _ _ _ hk hF hE a g g' hg hg' h2
  letI : Algebra F E := a.toRingHom.toAlgebra
  haveI : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq (fun c => (a.commutes c).symm)
  obtain ⟨x, hx, -⟩ := hF.2.1
  have hw : Transcendental k (a x) := fun h => hx ((isAlgebraic_algHom_iff a a.toRingHom.injective).1 h)
  have hb := isTranscendenceBasis_singleton_of_funField hE (a x) hw
  haveI : Algebra.IsAlgebraic F E := (hb.isAlgebraic_iff (S := F)).2 (fun i => by
    fin_cases i
    exact isAlgebraic_algebraMap x)
  haveI : FiniteDimensional F E := fin_of hE.1
  have hsd : 1 ≤ Field.finSepDegree F E := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  obtain ⟨n, hn⟩ := hGE k F hk hF
  obtain ⟨n', hn'⟩ := hGE k E hk hE
  have e1 := genus_unique hg hn
  have e2 := genus_unique hg' hn'
  subst e1 e2
  have := hHw k F E hk hF hE a n n' hn hn' (by omega)
  have h3 : (1 : ℤ) ≤ (Field.finSepDegree F E : ℤ) := by exact_mod_cast hsd
  nlinarith

end GenusAscent

end PadicSections.G.Mv
