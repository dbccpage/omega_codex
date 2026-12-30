import Gln.AnabelianGeometry.SectionConjecture.HypothesisComparison.GeometricGaloisGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.UnramifiedQuotientStatement

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Layers.SectionInertia
open SectionsAndComplements.FunctionField₂

theorem kernel_eq_inertiaHull {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    (L : IntermediateField k Ω) : ProPGrothendieck.NuS L ∅ Set.univ = inertiaHull k L Ω :=
  congrArg sInf <| Set.ext fun _ =>
    ⟨fun h => ⟨h.1, h.2.1, fun V hV hk => h.2.2.2 V ⟨hV, hk⟩ (Set.notMem_empty _)⟩,
      fun h => ⟨h.1, h.2.1, fun _ _ _ => trivial, fun V hV _ => h.2.2 V hV.1 hV.2⟩⟩

theorem exists_commutator_notMem {k F : Type} [Field k] [Field F] [Algebra k F] (h : NonAb k F ∅)
    {p : ℕ} (hp : p.Prime) :
    ∃ x y : ProPGrothendieck.Ge (img k F), x * y * x⁻¹ * y⁻¹ ∉ ProPGrothendieck.NuS (img k F) ∅ {p} := by
  obtain ⟨x, y, U, hnormal, hopen, hindex, hinertia, hxy⟩ := h.exists_subgroup hp
  exact ⟨x, y, fun hmem => hxy <|
    Subgroup.mem_sInf.1 hmem U ⟨hnormal, hopen, hindex, fun V hV _ => hinertia V hV.1 hV.2⟩⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Layers.SectionInertia
