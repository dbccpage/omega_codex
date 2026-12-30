import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.Trace

namespace AbsoluteGrothendieck.LeafBundles.TraceDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift

noncomputable section

variable {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp] [CompleteSpace Cp]

def subfieldAsIntermediateField {F0 F : Subfield Cp} (h : F0 ≤ F) : IntermediateField F0 Cp :=
  F.toIntermediateField fun x => h x.2

theorem mem_subfieldAsIntermediateField {F0 F : Subfield Cp} (h : F0 ≤ F) (x : Cp) : x ∈ subfieldAsIntermediateField h ↔ x ∈ F :=
  Iff.rfl

theorem finiteDimensional_subfieldAsIntermediateField {F0 F : Subfield Cp} (h : F0 ≤ F)
    (hfin : ∃ (ι : Type) (_ : Fintype ι) (e : ι → Cp), ∀ x ∈ F, ∃ a : ι → Cp, (∀ i, a i ∈ F0) ∧
      x = ∑ i, a i * e i) :
    FiniteDimensional F0 (subfieldAsIntermediateField h) := by
  obtain ⟨ι, hι, e, he⟩ := hfin
  let W : Submodule F0 Cp := Submodule.span F0 (Set.range e)
  have : FiniteDimensional F0 W := FiniteDimensional.span_of_finite F0 (Set.finite_range e)
  have hW : ∀ y : subfieldAsIntermediateField h, (y : Cp) ∈ W := by
    intro y
    obtain ⟨a, ha, hy⟩ := he y y.2
    rw [hy]
    refine Submodule.sum_mem _ fun i _ => ?_
    have : a i * e i = (⟨a i, ha i⟩ : F0) • e i := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let f : subfieldAsIntermediateField h →ₗ[F0] W :=
    LinearMap.codRestrict W (IsScalarTower.toAlgHom F0 (subfieldAsIntermediateField h) Cp).toLinearMap hW
  have hf : Function.Injective f := by
    intro x y hxy
    have := congrArg Subtype.val hxy
    exact Subtype.val_injective this
  exact Module.Finite.of_injective f hf

abbrev subfieldNontriviallyNormedField₂ (F0 : Subfield Cp) (x0 : Cp) (hx : x0 ∈ F0) (h1 : 1 < ‖x0‖) :
    NontriviallyNormedField F0 :=
  { (inferInstance : NormedField F0) with non_trivial := ⟨⟨x0, hx⟩, h1⟩ }

theorem completeSpace_subfield_of_isClosed (F0 : Subfield Cp) (hcl : IsClosed (F0 : Set Cp)) : CompleteSpace F0 :=
  hcl.completeSpace_coe

end

end AbsoluteGrothendieck.LeafBundles.TraceDecomposition
