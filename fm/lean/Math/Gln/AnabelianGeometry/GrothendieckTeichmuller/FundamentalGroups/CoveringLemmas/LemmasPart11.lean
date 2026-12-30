import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part02

namespace PadicSections.GrothendieckTeichmullerTheory.T

theorem covering_third_lemma_holds  :
    TcH := by
  intro I
  have hm : ∀ b : PlaneConfiguration (Option I), b.1 none ∉ Set.range (forgetConfiguration (sm I) b).1 := by
    rintro b ⟨j, hj⟩
    exact absurd (b.2 (a₁ := some j) (a₂ := none) hj) (by simp)
  have hc : Continuous fun b : PlaneConfiguration (Option I) => (forgetConfiguration (sm I) b, b.1 none) :=
    (forgetConfiguration (sm I)).continuous.prodMk ((continuous_apply none).comp continuous_subtype_val)
  refine isHomeomorph_iff_exists_inverse.2 ⟨(tc _).continuous,
    fun b => ⟨(forgetConfiguration (sm I) b, b.1 none), hm b⟩, fun w => rfl, fun b => ?_, hc.subtype_mk _⟩
  ext (_ | i) <;> rfl

end PadicSections.GrothendieckTeichmullerTheory.T
