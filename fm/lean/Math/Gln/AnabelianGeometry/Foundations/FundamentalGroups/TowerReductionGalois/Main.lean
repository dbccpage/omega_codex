import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionGalois.ResidueActionHomomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionGalois.TopologicalIsomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionGalois.UnramifiedLayer

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

theorem tower_galois_iso_residue_compatible (hU : TrivialInertiaIffUnramified) (hDir : TowerLayersDirected) : TowerGaloisResidueIso := by
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l hb hAA halg hl hl0 S z hS hz O _ hO hc G hGL R hRG
    B hBc hBu r hrs hrk hrL
  subst hRG
  have hA : IsAlgClosed A := hb.2.2.1
  have hlA : (l : A) ≠ 0 := by
    intro h; apply hl0
    have : algebraMap k A (l : k) = 0 := by rw [map_natCast]; exact h
    exact (algebraMap k A).injective (by rw [this, map_zero])
  have hB : ∀ (σ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)) (x : twT A F AA l (ConstantAndGenericPlaces k L A F S)),
      σ x ∈ B ↔ x ∈ B := by
    intro σ x
    have h := hBu (B.comap (σ : twT A F AA l (ConstantAndGenericPlaces k L A F S) →+* twT A F AA l (ConstantAndGenericPlaces k L A F S)))
      (by
        rw [ValuationSubring.comap_comap]
        have : (σ : twT A F AA l (ConstantAndGenericPlaces k L A F S) →+* twT A F AA l (ConstantAndGenericPlaces k L A F S)).comp
            (algebraMap F _) = algebraMap F _ := RingHom.ext σ.commutes
        rw [this]; exact hBc)
    constructor
    · intro hx
      have : x ∈ B.comap (σ : twT A F AA l (ConstantAndGenericPlaces k L A F S) →+* twT A F AA l (ConstantAndGenericPlaces k L A F S)) := hx
      rwa [h] at this
    · intro hx
      rw [← h] at hx
      exact hx
  let ρ := ResidueActionMonoidHom B r hB hrk hrs (algebraMap L F) hrL
  have hρ : ∀ (σ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)) (b c : B),
      (c : twT A F AA l (ConstantAndGenericPlaces k L A F S)) = σ b → ρ σ (r b) = r c := by
    intro σ b c h
    rw [residueActionMonoidHom_r]
    exact congrArg r (Subtype.ext h.symm)
  have hfix : ∀ (σ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)) (b : B), σ b = b → ρ σ (r b) = r b :=
    fun σ b h => hρ σ b b h.symm
  have := isGalois_proLTower A F AA l (ConstantAndGenericPlaces k L A F S)
  have := isGalois_proLTower k L A l (insert z S)
  have := (compact_totallyDisconnected_towerGroup A F AA l (ConstantAndGenericPlaces k L A F S)).1
  have : T2Space (towerGaloisGroup₂ k L A l (insert z S)) := krullTopology_t2
  have hLay : ∀ s : Finset (twT A F AA l (ConstantAndGenericPlaces k L A F S)),
      ∃ E : IntermediateField F (twT A F AA l (ConstantAndGenericPlaces k L A F S)), (∀ x ∈ s, x ∈ E) ∧
        (∀ σ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S), (∀ b : B, (b : twT A F AA l (ConstantAndGenericPlaces k L A F S)) ∈ E →
          ρ σ (r b) = r b) → ∀ x ∈ E, σ x = x) ∧
        ∀ τ : towerGaloisGroup₂ k L A l (insert z S), ∃ σ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S),
          ∀ b : B, (b : twT A F AA l (ConstantAndGenericPlaces k L A F S)) ∈ E → ρ σ (r b) = τ (r b) := by
    classical
    intro s
    obtain ⟨E0, hfd, hgal, hdeg, hunr, hsE⟩ := hDir A F AA l ⟨hA, R.Gr.fun_F, hAA, halg, hl, hlA⟩
      (ConstantAndGenericPlaces k L A F S) (Finset.image (fun x : twT A F AA l (ConstantAndGenericPlaces k L A F S) => (x : AA)) s) (by
        intro x hx
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
        exact y.2)
    have hle : E0 ≤ twT A F AA l (ConstantAndGenericPlaces k L A F S) :=
      le_iSup_of_le (ι := {E : IntermediateField F AA // FiniteDimensional F E ∧ IsGalois F E ∧
        (∃ a : ℕ, Module.finrank F E = l ^ a) ∧ twUnramOff A F AA (ConstantAndGenericPlaces k L A F S) E})
        (f := fun E => E.1) ⟨E0, hfd, hgal, hdeg, hunr⟩ le_rfl
    have := hfd
    have := hgal
    obtain ⟨hi, hsu⟩ := galois_unramified_layer_residueAction hU hb hl hl0 hO R hGL B hBc r hrk hrL hB ρ hρ E0 hdeg
      hunr hle
    refine ⟨E0.comap (twT A F AA l (ConstantAndGenericPlaces k L A F S)).val,
      fun x hx => hsE _ (Finset.mem_image_of_mem (fun x : twT A F AA l (ConstantAndGenericPlaces k L A F S) => (x : AA)) hx), fun σ h x hx => hi σ h x hx,
      fun τ => hsu τ⟩
  obtain ⟨red, hred⟩ := exists_continuousMulEquiv_eq_residueAction B r hrs ρ hLay hfix
  exact ⟨red, fun σ b => ⟨(hB σ b).2 b.2, by rw [hred]; exact (residueActionMonoidHom_r B r hB hrk hrs _ hrL σ b).symm⟩⟩

end G
end PadicSections
