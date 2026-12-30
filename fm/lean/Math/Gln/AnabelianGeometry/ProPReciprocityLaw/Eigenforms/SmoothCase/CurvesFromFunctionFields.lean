import Gln.AnabelianGeometry.ReciprocityLaw.Complements.Curves
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.LocalCurve
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.SmoothCase.FunctionFieldStatements

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Smooth
open CategoryTheory AlgebraicGeometry Filter AnabelianReciprocityLaw AnabelianReciprocityLaw.Schemes AnabelianReciprocityLaw.Schemes.Join Descent

variable {p : ℕ} {K : Type} [Field K] {X : Extension K}

theorem curveOfNoNode_of_modelOfNoNode [Fact p.Prime] (model : ModelOfNoNode p) : CurveOfNoNode p := by
  intro g K _ _ X ι hX hι
  obtain ⟨L, _, _, hK, ⟨M⟩⟩ := model g K X ι hX hι
  have : IsAlgClosure L (PadicAlgCl p) := ⟨inferInstance, inferInstance⟩
  refine M.exists_curve hX.surface.1 ι hK (le_iInf fun c => le_principal_iff.2 ?_) ?_
  · exact (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) c).mem_nhds (one_mem _)
  · exact eventually_map.2 ((L.fixingSubgroup_isOpen.eventually_mem (one_mem _)).mono fun _ hσ => hσ)

theorem exists_model [CharZero K] {C : Over (Spec (.of K))} (h : IsGroupOf p X C) :
    ∃ M : ProModel p X K, Nonempty (GenericPoint C M.C) := by
  obtain ⟨h₁, h₂, h₃, ξ, f, Γ, hθ, hΓ, hmap, hker⟩ := h
  have hC : IsSmoothCurve C := ⟨h₁, inferInstance, inferInstance, h₃⟩
  obtain ⟨D, hD, ⟨G⟩⟩ : ∃ D : FieldCurve K, D.cusps = ∅ ∧ Nonempty (GenericPoint C D) := by
    obtain ⟨D, ⟨G⟩⟩ := fieldOfCurve K C hC
    exact ⟨{ D with cusps := ∅, finite := Set.finite_empty }, rfl,
      nonempty_genericPoint h₂ rfl G.η G.comp_hom G.isPreimmersion G.isDominant⟩
  obtain ⟨P⟩ := (comparisonExists K C D G hC).2 ξ
  obtain rfl : Γ = D.geometric.map P.φ := SetLike.coe_injective ((Set.ext hΓ).trans (setOf_above_one P))
  exact ⟨{
    C := D
    cusps := hD
    θ := P.ι.toRingHom
    θ_algebraMap := P.ι.commutes
    f := f.toMonoidHom.comp P.φ
    continuous := f.continuous.comp P.continuous
    proj_apply s y := (congrArg P.ι (hθ _ _ ((above_iff_restrict P).2 rfl) y)).trans (restrict_apply P.ι s _)
    map := SetLike.coe_injective ((Set.image_comp f P.φ _).trans hmap)
    eq_one_iff := (forall_eq_one_iff P f.toMonoidHom).1 hker }, ⟨G⟩⟩

theorem curveIsUnique_of_modelIsUnique (unique : ModelIsUnique) : CurveIsUnique := by
  intro p g _ K _ _ X C C' hp hg hX h h'
  obtain ⟨M, ⟨G⟩⟩ := exists_model h
  obtain ⟨M', ⟨G'⟩⟩ := exists_model h'
  obtain ⟨_, _, _, -⟩ := h
  obtain ⟨_, _, _, -⟩ := h'
  obtain ⟨e⟩ := unique p g K X M M' hp hg hX
  exact Complements.Curves.nonempty_iso_of_matchesCusps (C := ⟨C⟩) (C' := ⟨C'⟩) e G G'
    fun _ _ _ => iff_of_false (fun h => M.cusps.subset h) fun h => M'.cusps.subset h

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Smooth
