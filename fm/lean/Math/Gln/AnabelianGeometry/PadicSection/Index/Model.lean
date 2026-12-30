import Gln.AnabelianGeometry.PadicSection.Index.ModelField
import Gln.AnabelianGeometry.PadicSection.Index.ModelPlaces

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Index
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Curve
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (Dv deg)
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime]

theorem exists_isModelOf (X : Curve p) :
    ∃ (Y : Cv (PadicAlgCl p)) (M : GaloisModel Y) (j : Y.F →+* X.Ω), M.IsModelOf X ⊥ j := by
  obtain ⟨A⟩ := ModelField.nonempty_constants X
  obtain ⟨ρ, hρ⟩ := A.exists_action
  let _ : Algebra (PadicAlgCl p) X.geometric :=
    (A.ι.codRestrict X.geometric fun c => mem_geometric_of_isAlgebraic (A.isAlgebraic c)).toAlgebra
  obtain ⟨t, ht, _⟩ := A.exists_coordinate fun _ => rfl
  obtain ⟨_, _, _⟩ := ModelField.exists_algebra_ratFunc ht
  have hopen (f : X.geometric) : IsOpen {γ | ρ γ f = f} := by
    simp only [Subtype.ext_iff, hρ]
    exact (A.isLocallyConstant_lift f.2).isOpen_fiber _
  exact ⟨⟨X.geometric⟩,
    ⟨A.Γ, ρ, A.isOpen, fun γ c => Subtype.ext ((hρ γ _).trans (A.lift_apply γ c)), hopen⟩,
    algebraMap X.geometric X.Ω,
    { le := bot_le
      finite := inferInstance
      range := fun a => ⟨fun ha => ⟨⟨a, ha⟩, rfl⟩, fun ⟨f, hf⟩ => hf ▸ f.2⟩
      constants := A.range
      descend := fun σ _ => (A.descend σ).imp fun γ h f => (A.apply_eq_lift h f).trans (hρ γ f).symm
      lift := fun γ => ⟨A.lift γ, by simp, fun f => (hρ γ f).symm⟩ }⟩

namespace GaloisModel.IsModelOf
variable {Y : Cv (PadicAlgCl p)} {M : GaloisModel Y} {X : Curve p} {K : X.Cover} {j : Y.F →+* X.Ω}

theorem restrict (h : M.IsModelOf X K j) (H : Subgroup (AbsGalois p)) (hle : H ≤ M.Γ)
    (hH : IsOpen (H : Set (AbsGalois p))) : ∃ K', (M.restrict H hle hH).IsModelOf X K' j := by
  obtain ⟨s, hs⟩ := ModelField.exists_finset_of_isOpen hH
  let E : X.Cover := .adjoin X.F ((fun c => j (algebraMap (PadicAlgCl p) Y.F c)) '' s)
  have key {σ : X.Galois} {γ : M.Γ} (e : ∀ f, σ (j f) = j (M.ρ γ f)) :
      σ ∈ E.fixingSubgroup ↔ γ.1 ∈ H := by
    rw [mem_fixingSubgroup_adjoin, hs, Set.forall_mem_image]
    refine forall₂_congr fun c _ => ?_
    rw [e, M.map_algebraMap, j.injective.eq_iff, (algebraMap (PadicAlgCl p) Y.F).injective.eq_iff]
  have := h.finite
  have : FiniteDimensional X.F E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨K ⊔ E, sup_le h.le ?_, inferInstance, h.range, h.constants, fun σ hσ => ?_, fun γ => ?_⟩
  · exact IntermediateField.adjoin_le_iff.2 (Set.image_subset_iff.2 fun _ _ => h.mem_geometric _)
  · rw [mem_fixingSubgroup_sup] at hσ
    obtain ⟨γ, e⟩ := h.descend σ hσ.1
    exact ⟨⟨γ.1, (key e).1 hσ.2⟩, e⟩
  · obtain ⟨σ, hσ, e⟩ := h.lift ⟨γ.1, hle γ.2⟩
    exact ⟨σ, mem_fixingSubgroup_sup.2 ⟨hσ, (key e).2 γ.2⟩, e⟩

private theorem exists_surjective_hom (h : M.IsModelOf X ⊥ j) :
    ∃ θ : X.Galois →* M.Γ, Function.Surjective θ ∧ ∀ σ f, σ (j f) = j (M.ρ (θ σ) f) := by
  choose θ hθ using fun σ => h.descend σ (by simp)
  have key {σ : X.Galois} {γ : M.Γ} (e : ∀ f, σ (j f) = j (M.ρ γ f)) : θ σ = γ := by
    refine Subtype.ext (AlgEquiv.ext fun c => (algebraMap _ Y.F).injective (j.injective ?_))
    rw [← M.map_algebraMap, ← M.map_algebraMap, ← hθ, e]
  refine ⟨.mk' θ fun σ τ => key fun f => ?_, fun γ => (h.lift γ).imp fun _ e => key e.2, hθ⟩
  rw [AlgEquiv.mul_apply, hθ, hθ, map_mul]
  rfl

private theorem indexPrimeTo_of_closedPoint (h : M.IsModelOf X ⊥ j) {n : ℕ}
    {V : Place (PadicAlgCl p) Y.F} (hn : ¬ (n : ℤ) ∣ deg (M.closedPoint V)) :
    X.IndexPrimeTo n ⊥ := by
  obtain ⟨z, hz⟩ := h.exists_over V
  obtain ⟨θ, hsurj, hθ⟩ := exists_surjective_hom h
  obtain ⟨K, hK, -, -, hrat, hfix⟩ := exists_residue_cover (⊥ : X.Cover) hz.isPlace
  let _ : MulAction M.Γ (Place (PadicAlgCl p) Y.F) :=
    { smul := M.actPlace, one_smul := M.actPlace_one, mul_smul := M.actPlace_mul }
  have e : K.fixingSubgroup = (MulAction.stabilizer M.Γ V).comap θ := Subgroup.ext fun σ => by
    rw [hfix σ (by simp), bot_sup_eq, h.mem_fibre_geometric_iff hz (hz.smul (hθ σ))]
    exact eq_comm
  refine ⟨K, hK, ?_, z, hrat⟩
  rw [M.deg_closedPoint, Int.natCast_dvd_natCast] at hn
  rwa [IntermediateField.finrank_eq_fixingSubgroup_index, e,
    Subgroup.index_comap_of_surjective _ hsurj, MulAction.index_stabilizer]

theorem indexPrimeTo (h : M.IsModelOf X ⊥ j) {n : ℕ} {D : Dv (PadicAlgCl p) Y.F}
    (hD : D ∈ M.rationalDivisors) (hn : ¬ (n : ℤ) ∣ deg D) : X.IndexPrimeTo n ⊥ := by
  contrapose hn
  rw [M.rationalDivisors_eq_closure] at hD
  induction hD using AddSubgroup.closure_induction with
  | mem _ hV =>
    obtain ⟨V, rfl⟩ := hV
    exact not_not.1 fun hV => hn (indexPrimeTo_of_closedPoint h hV)
  | zero => rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg_zero]; exact dvd_zero _
  | add _ _ _ _ h₁ h₂ => rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg_add]; exact h₁.add h₂
  | neg _ _ h₁ => rwa [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg_neg, dvd_neg]

end GaloisModel.IsModelOf
end MainClauses.AnabelianReciprocity.PadicSection.Index
