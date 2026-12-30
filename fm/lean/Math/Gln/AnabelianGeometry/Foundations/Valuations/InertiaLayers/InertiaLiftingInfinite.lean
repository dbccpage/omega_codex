import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaLayers.InertiaLiftingFinite

noncomputable section

namespace PadicSections
namespace G

open scoped Pointwise
open IntermediateField

theorem grdR1TransLift_open {L T : Type} [Field L] [Field T] [Algebra L T] [IsGalois L T] (y : T)
    (Q : T → Prop) : IsOpen {τ : T ≃ₐ[L] T | Q (τ y)} := by
  haveI : FiniteDimensional L L⟮y⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  rw [isOpen_iff_forall_mem_open]
  intro τ₀ h₀
  refine ⟨τ₀ • ((L⟮y⟯).fixingSubgroup : Set (T ≃ₐ[L] T)), ?_,
    (IntermediateField.fixingSubgroup_isOpen (L⟮y⟯)).leftCoset τ₀, ?_⟩
  · intro τ hτ
    obtain ⟨h, hh, rfl⟩ := hτ
    have : h y = y :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh y (IntermediateField.mem_adjoin_simple_self L y)
    show Q ((τ₀ * h) y)
    rw [AlgEquiv.mul_apply, this]
    exact h₀
  · exact ⟨1, Subgroup.one_mem _, mul_one τ₀⟩

theorem grdR1TransLift_closed {L T : Type} [Field L] [Field T] [Algebra L T] [IsGalois L T]
    (s : Set T) (Q : T → T → Prop) : IsClosed {τ : T ≃ₐ[L] T | ∀ y ∈ s, Q y (τ y)} := by
  have e : {τ : T ≃ₐ[L] T | ∀ y ∈ s, Q y (τ y)} = ⋂ y ∈ s, {τ : T ≃ₐ[L] T | Q y (τ y)} := by
    ext τ; simp
  rw [e]
  refine isClosed_biInter fun y _ => ?_
  have h := grdR1TransLift_open (L := L) y (fun z => ¬ Q y z)
  rw [← isOpen_compl_iff]
  convert h using 1
  ext τ; simp

theorem grdR1TransLift_holds : InertiaLiftToWholeField := by
  intro L T _ _ _ _ V E₁ hfd σ hk hi
  let ι := {E : IntermediateField L T // FiniteDimensional L E ∧ IsGalois L E ∧ E₁ ≤ E}
  let C : ι → Set (T ≃ₐ[L] T) := fun E =>
    {τ | ∀ y ∈ (E₁ : Set T), (fun y z => z = σ y) y (τ y)} ∩
      ({τ | ∀ y ∈ (E.1 : Set T), (fun y z => z ∈ V ↔ y ∈ V) y (τ y)} ∩
        {τ | ∀ y ∈ (E.1 : Set T), (fun y z => y ∈ V → V.valuation (z - y) < 1) y (τ y)})
  have hcl : ∀ i, IsClosed (C i) := fun i =>
    (grdR1TransLift_closed (L := L) (E₁ : Set T) (fun y z => z = σ y)).inter
      ((grdR1TransLift_closed (L := L) (i.1 : Set T) (fun y z => z ∈ V ↔ y ∈ V)).inter
        (grdR1TransLift_closed (L := L) (i.1 : Set T) (fun y z => y ∈ V → V.valuation (z - y) < 1)))
  have hne : ∀ i, (C i).Nonempty := by
    intro i
    obtain ⟨hf, hg, hle⟩ := i.2
    obtain ⟨τ, h1, h2, h3⟩ := grdR1TransLiftF_holds L T V E₁ i.1 hf hg hle σ hk hi
    exact ⟨τ, h1, h2, h3⟩
  have hdir : Directed (· ⊇ ·) C := by
    intro i j
    obtain ⟨hfi, hgi, hli⟩ := i.2
    obtain ⟨hfj, hgj, hlj⟩ := j.2
    haveI := hfi; haveI := hgi; haveI := hfj; haveI := hgj
    let k : ι := ⟨i.1 ⊔ j.1, inferInstance, inferInstance, le_trans hli le_sup_left⟩
    refine ⟨k, ?_, ?_⟩
    · rintro τ ⟨h1, h2, h3⟩
      exact ⟨h1, fun y hy => h2 y (le_sup_left (a := i.1) hy), fun y hy => h3 y (le_sup_left (a := i.1) hy)⟩
    · rintro τ ⟨h1, h2, h3⟩
      exact ⟨h1, fun y hy => h2 y (le_sup_right (b := j.1) hy), fun y hy => h3 y (le_sup_right (b := j.1) hy)⟩
  have mk : ∀ K : IntermediateField L T, FiniteDimensional L K → E₁ ≤ K →
      ∃ i : ι, K ≤ i.1 := by
    intro K hK hKle
    haveI := hK
    exact ⟨⟨normalClosure L K T, normalClosure.is_finiteDimensional L K T, IsGalois.normalClosure L K T,
      le_trans hKle (IntermediateField.le_normalClosure K)⟩, IntermediateField.le_normalClosure K⟩
  haveI : Nonempty ι := ⟨(mk E₁ hfd le_rfl).choose⟩
  obtain ⟨τ, hτ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir hne
    (fun i => (hcl i).isCompact) hcl
  rw [Set.mem_iInter] at hτ
  have hyi : ∀ y : T, ∃ i : ι, y ∈ i.1 := by
    intro y
    haveI : FiniteDimensional L L⟮y⟯ :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
    obtain ⟨i, hi'⟩ := mk (E₁ ⊔ L⟮y⟯) inferInstance le_sup_left
    exact ⟨i, hi' (le_sup_right (a := E₁) (IntermediateField.mem_adjoin_simple_self L y))⟩
  refine ⟨τ, fun y hy => (hτ (mk E₁ hfd le_rfl).choose).1 y hy, fun y => ?_, fun y hyV => ?_⟩
  · obtain ⟨i, hyi'⟩ := hyi y
    exact (hτ i).2.1 y hyi'
  · obtain ⟨i, hyi'⟩ := hyi y
    exact (hτ i).2.2 y hyi' hyV

end G
end PadicSections
