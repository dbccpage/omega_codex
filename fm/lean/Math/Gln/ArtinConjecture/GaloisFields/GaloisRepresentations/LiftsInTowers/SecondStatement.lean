import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftsInTowers.AdjoinSquareRoot
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SmallExtensionLift.ComplexConjugation
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData ArtinGalois.Loc
open scoped Pointwise NumberField Classical
noncomputable section
namespace ArtinGaloisProofs.B3pre2

theorem auxiliaryPlacesStatement_holds : AuxiliaryPlacesStatement := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 h6 hc
  have hok := admissible_largeField_of_involution d9 h6 hc
  obtain ⟨c, hcF, hcδ, -⟩ := ArtinGaloisProofs.QuadraticCharacterAdjoint.exists_c hok
  have hv0 : d3.v0.IsMaximal := d3.o0.1
  let δ := ArtinGalois.Data.sq (-(d2.q1 : ℚ))
  have hδ2 : δ ^ 2 = algebraMap ℚ Qb (-(d2.q1 : ℚ)) := sq_sq _
  let f : AbsGaloisRat → (d9.F →ₐ[ℚ] Qb) := fun σ => (σ⁻¹ : AbsGaloisRat).toAlgHom.comp d9.F.val
  let A : Set AbsGaloisRat := {σ | σ δ = δ}
  haveI : FiniteDimensional ℚ d9.F := (ArtinGaloisProofs.PolarizedExtensionReduction.F_facts d9).2
  have : Finite (d9.F →ₐ[ℚ] Qb) := inferInstance
  have hfin : (f '' A).Finite := Set.toFinite _
  let σe : (d9.F →ₐ[ℚ] Qb) → AbsGaloisRat := fun e => if h : ∃ σ ∈ A, f σ = e then Classical.choose h else 1
  have hσe : ∀ τ ∈ A, σe (f τ) ∈ A ∧ f (σe (f τ)) = f τ := fun τ hτ => by
    have h : ∃ σ ∈ A, f σ = f τ := ⟨τ, hτ, rfl⟩
    have e : σe (f τ) = Classical.choose h := dif_pos h
    rw [e]; exact Classical.choose_spec h
  let W : Finset (Ideal Zb) := hfin.toFinset.image fun e => σe e • d3.v0
  have hW : ∀ P ∈ W, ∃ σ ∈ A, P = σ • d3.v0 := by
    intro P hP
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨τ, hτ, rfl⟩ := (Set.Finite.mem_toFinset hfin).1 he
    exact ⟨_, (hσe τ hτ).1, rfl⟩
  have hWp : ∀ P ∈ W, P.IsMaximal ∧ (p : Zb) ∈ P ∧ LieOverSamePlace d2.E P d3.P := by
    intro P hP
    obtain ⟨σ, hσ, rfl⟩ := hW P hP
    refine ⟨smul_max' σ d3.v0, nat_smul_mem σ _ p d3.o0.2, ?_⟩
    have h1 := smul_same' (gal_adjoin (δ := δ) hσ) d3.v0
    have h2 := d3.e0
    unfold LieOverSamePlace at h1 h2 ⊢
    exact h1.trans h2
  have key1 : ∀ τ ∈ A, ∃ P1 ∈ W, AutomorphyLiftingStatement.Same d9.F P1 (τ • d3.v0) := by
    intro τ hτ
    obtain ⟨hA, hf⟩ := hσe τ hτ
    refine ⟨σe (f τ) • d3.v0, Finset.mem_image.2 ⟨f τ, (Set.Finite.mem_toFinset hfin).2 ⟨τ, hτ, rfl⟩, rfl⟩,
      τ * (σe (f τ))⁻¹, mem_gal.2 fun x hx => ?_, ?_⟩
    · have := congrArg (fun φ : d9.F →ₐ[ℚ] Qb => φ ⟨x, hx⟩) hf
      simp only [f] at this
      change τ ((σe (f τ))⁻¹ x) = x
      have e2 : (σe (f τ))⁻¹ x = τ⁻¹ x := this
      rw [e2]; exact τ.apply_symm_apply x
    · rw [← mul_smul, inv_mul_cancel_right]
  have key2 : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ P1 ∈ W, AutomorphyLiftingStatement.Same d9.F P1 P := by
    intro P hP hpP
    obtain ⟨τ, rfl⟩ := conj_all P d3.v0 hpP d3.o0.2
    rcases galois_eq_or_eq_neg_of_sq_rat hδ2 τ with h | h
    · exact key1 τ h
    · have hc2 : c δ = -δ := (galois_eq_or_eq_neg_of_sq_rat hδ2 c).resolve_left hcδ
      have hA : c * τ ∈ A := by
        show (c * τ) δ = δ
        rw [AlgEquiv.mul_apply, h, map_neg, hc2, neg_neg]
      obtain ⟨P1, hP1, hs⟩ := key1 (c * τ) hA
      refine ⟨P1, hP1, same_trans hs ⟨c⁻¹, inv_mem hcF, ?_⟩⟩
      rw [← mul_smul, ← mul_assoc, inv_mul_cancel, one_mul]
  let rep : Ideal Zb → Ideal Zb := fun P =>
    Classical.epsilon fun P' => P' ∈ W ∧ P'.under (𝓞 d9.F) = P.under (𝓞 d9.F)
  have hrep : ∀ P ∈ W, rep P ∈ W ∧ (rep P).under (𝓞 d9.F) = P.under (𝓞 d9.F) := fun P hP =>
    Classical.epsilon_spec (p := fun P' => P' ∈ W ∧ P'.under (𝓞 d9.F) = P.under (𝓞 d9.F)) ⟨P, hP, rfl⟩
  have hrep_eq : ∀ P P' : Ideal Zb, P.under (𝓞 d9.F) = P'.under (𝓞 d9.F) → rep P = rep P' := by
    intro P P' h
    simp only [rep, h]
  refine ⟨W.image rep, ⟨fun P hP => ?_, fun P hP hpP => ?_, fun P hP P' hP' hs => ?_, fun P hP => ?_⟩, fun P hP => ?_⟩
  · obtain ⟨P1, hP1, rfl⟩ := Finset.mem_image.1 hP
    exact ⟨(hWp _ (hrep P1 hP1).1).1, (hWp _ (hrep P1 hP1).1).2.1⟩
  · obtain ⟨P1, hP1, hs⟩ := key2 P hP hpP
    refine ⟨rep P1, Finset.mem_image.2 ⟨P1, hP1, rfl⟩, same_trans ?_ hs⟩
    have := (hWp _ (hrep P1 hP1).1).1
    have := (hWp _ hP1).1
    exact same_of_samePl (hrep P1 hP1).2
  · obtain ⟨P1, hP1, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨P2, hP2, rfl⟩ := Finset.mem_image.1 hP'
    obtain ⟨g, hg, e⟩ := hs
    have h1 := smul_same' hg (rep P1)
    rw [← e] at h1
    unfold LieOverSamePlace at h1
    apply hrep_eq
    rw [← (hrep P1 hP1).2, ← (hrep P2 hP2).2, h1]
  · obtain ⟨P1, hP1, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨hmax, hpm, -⟩ := hWp _ (hrep P1 hP1).1
    intro g hg
    have hfix := d9.large.2.1 (rep P1) ⟨hmax, hpm⟩ g hg
    have hs : ArtinGalois.Data.sq (d2.l1 : ℚ) ∈ d6.Mt :=
      h6.1.1.1 (le_sup_right (a := d2.kp) (IntermediateField.mem_adjoin_simple_self ℚ _))
    have hle : compositumField δ (ArtinGalois.Data.sq (d2.l1 : ℚ)) d9.F ≤ Kf d7 d9.F ⊔ d6.Mt := by
      refine sup_le (le_sup_right.trans le_sup_left |>.trans le_sup_left) ?_
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rcases hx with rfl | rfl
      · have hEk : d2.E ≤ d2.k := le_sup_left.trans le_sup_left
        exact (le_sup_left : Kf d7 d9.F ≤ Kf d7 d9.F ⊔ d6.Mt) (((le_sup_right.trans le_sup_left).trans le_sup_left : d2.k ≤ Kf d7 d9.F)
          (hEk (IntermediateField.mem_adjoin_simple_self ℚ _)))
      · exact le_sup_right (a := Kf d7 d9.F) hs
    exact mem_gal.2 fun x hx => hfix x (hle hx)
  · obtain ⟨P1, hP1, rfl⟩ := Finset.mem_image.1 hP
    exact (hWp _ (hrep P1 hP1).1).2.2

end ArtinGaloisProofs.B3pre2
