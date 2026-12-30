import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.InertiaFixesUnramified
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerEmbedding.AdjoinAutomorphismExtensionality

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B IntermediateField Module

theorem unramifiedOff_adjoin_union {K0 F AA : Type} [Field K0] [Field F] [Algebra K0 F] [Field AA]
    [Algebra F AA] (S' : Set (HPlace K0 F)) (l : ℕ) (hl : l.Prime) (E1 E2 : IntermediateField F AA)
    [FiniteDimensional F E1] [FiniteDimensional F E2] [IsGalois F E1] [IsGalois F E2]
    (h1 : ∃ a : ℕ, finrank F E1 = l ^ a) (h2 : ∃ a : ℕ, finrank F E2 = l ^ a)
    (u1 : twUnramOff K0 F AA S' E1) (u2 : twUnramOff K0 F AA S' E2) :
    FiniteDimensional F (adjoin F ((E1 : Set AA) ∪ E2)) ∧
      IsGalois F (adjoin F ((E1 : Set AA) ∪ E2)) ∧
      (∃ a : ℕ, finrank F (adjoin F ((E1 : Set AA) ∪ E2)) = l ^ a) ∧
      twUnramOff K0 F AA S' (adjoin F ((E1 : Set AA) ∪ E2)) := by
  have hM : adjoin F ((E1 : Set AA) ∪ E2) = E1 ⊔ E2 := by
    rw [adjoin_union, adjoin_self, adjoin_self]
  have hfd : FiniteDimensional F (adjoin F ((E1 : Set AA) ∪ E2)) := by
    rw [hM]; infer_instance
  have hgal : IsGalois F (adjoin F ((E1 : Set AA) ∪ E2)) := by
    rw [hM]; exact ⟨⟩
  set M := adjoin F ((E1 : Set AA) ∪ E2) with hMdef
  have hle1 : E1 ≤ M := by rw [hM]; exact le_sup_left
  have hle2 : E2 ≤ M := by rw [hM]; exact le_sup_right
  have hfix : ∀ σ : M ≃ₐ[F] M, (∀ x : E1, σ (inclusion hle1 x) = inclusion hle1 x) →
      (∀ x : E2, σ (inclusion hle2 x) = inclusion hle2 x) → σ = 1 := by
    intro σ hs1 hs2
    refine adjoin_algEquiv_eq_one_of_fixes _ σ ?_
    rintro x (hx | hx)
    · exact hs1 ⟨x, hx⟩
    · exact hs2 ⟨x, hx⟩
  refine ⟨hfd, hgal, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    let _ : Algebra E1 M := (inclusion hle1).toRingHom.toAlgebra
    have : IsScalarTower F E1 M :=
      IsScalarTower.of_algebraMap_eq (fun x => ((inclusion hle1).commutes x).symm)
    let _ : Algebra E2 M := (inclusion hle2).toRingHom.toAlgebra
    have : IsScalarTower F E2 M :=
      IsScalarTower.of_algebraMap_eq (fun x => ((inclusion hle2).commutes x).symm)
    let f : (M ≃ₐ[F] M) →* (E1 ≃ₐ[F] E1) × (E2 ≃ₐ[F] E2) :=
      (AlgEquiv.restrictNormalHom E1).prod (AlgEquiv.restrictNormalHom E2)
    have hf : Function.Injective f := by
      rw [injective_iff_map_eq_one]
      intro σ hσ
      have e1 := congrArg Prod.fst hσ
      have e2 := congrArg Prod.snd hσ
      apply hfix σ
      · intro x
        have := AlgEquiv.restrictNormal_commutes σ E1 x
        simp only [f, MonoidHom.prod_apply, Prod.fst_one] at e1
        change σ.restrictNormal E1 = 1 at e1
        rw [e1] at this
        exact this.symm
      · intro x
        have := AlgEquiv.restrictNormal_commutes σ E2 x
        simp only [f, MonoidHom.prod_apply, Prod.snd_one] at e2
        change σ.restrictNormal E2 = 1 at e2
        rw [e2] at this
        exact this.symm
    have hcard : Nat.card (M ≃ₐ[F] M) ∣ l ^ (a + b) := by
      have h3 : Nat.card ((E1 ≃ₐ[F] E1) × (E2 ≃ₐ[F] E2)) = l ^ (a + b) := by
        rw [Nat.card_prod, IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank, ha, hb,
          pow_add]
      rw [← h3, Nat.card_congr (MonoidHom.ofInjective hf).toEquiv]
      exact Subgroup.card_subgroup_dvd_card _
    rw [IsGalois.card_aut_eq_finrank] at hcard
    obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow hl).1 hcard
    exact ⟨c, hc⟩
  · intro W hWtop hWk hnot
    ext σ
    constructor
    swap
    · rintro rfl
      exact ⟨fun a => Iff.rfl, fun a _ => by simp⟩
    intro hσ
    exact hfix σ (inertia_fixes_unramified_normal S' E1 M hle1 u1 W hWk hnot σ hσ)
      (inertia_fixes_unramified_normal S' E2 M hle2 u2 W hWk hnot σ hσ)

end G
end PadicSections
