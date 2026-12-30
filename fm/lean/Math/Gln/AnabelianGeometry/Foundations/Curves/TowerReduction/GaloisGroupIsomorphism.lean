import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TowerReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.TowerReduction.FiniteGaloisLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionGalois.TopologicalIsomorphism

noncomputable section
namespace PadicSections
namespace G
namespace TowerGaloisIsomorphism

open PadicSections.B PadicSections.V

theorem towerGaloisIso_holds : TowerReductionParts.TowerGaloisIso := by
  intro l n g E F A _ _ _ _ _ O S Fb _ _ R hH W hWc hWu Sb _ _ r hrs hrk hrL
  have hl := hH.hl
  have hE := hH.hE
  have hl0 := hH.hl0
  have hC := hH.hC
  have hB : ∀ (σ : towerGaloisGroup₂ E F A l (Set.range S)) (x : twT E F A l (Set.range S)),
      σ x ∈ W ↔ x ∈ W := by
    intro σ x
    have h := hWu (W.comap (σ : twT E F A l (Set.range S) →+* twT E F A l (Set.range S)))
      (by
        rw [ValuationSubring.comap_comap]
        have : (σ : twT E F A l (Set.range S) →+* twT E F A l (Set.range S)).comp
            (algebraMap F _) = algebraMap F _ := RingHom.ext σ.commutes
        rw [this]; exact hWc)
    constructor
    · intro hx
      have : x ∈ W.comap (σ : twT E F A l (Set.range S) →+* twT E F A l (Set.range S)) := hx
      rwa [h] at this
    · intro hx
      rw [← h] at hx
      exact hx
  have hL : ∀ c : Fb, ∃ x : F, ∃ h : algebraMap F (twT E F A l (Set.range S)) x ∈ W,
      r ⟨_, h⟩ = algebraMap Fb
        (twT (IsLocalRing.ResidueField O) Fb (AlgebraicClosure Fb) l (Set.range Sb)) c := by
    intro c
    obtain ⟨⟨x, hx⟩, rfl⟩ := R.Gr.res_surj c
    have hxW : algebraMap F (twT E F A l (Set.range S)) x ∈ W := by
      have : x ∈ W.comap (algebraMap F (twT E F A l (Set.range S))) := by rw [hWc]; exact hx
      exact this
    exact ⟨x, hxW, by rw [hrL x hxW, goodRed_red_eq_res R.Gr x hx]⟩
  let ρ := InducedResidueAutHom W r hB hrk hrs hL
  have hρ : ∀ (σ : towerGaloisGroup₂ E F A l (Set.range S)) (b c : W),
      (c : twT E F A l (Set.range S)) = σ b → ρ σ (r b) = r c := by
    intro σ b c h
    rw [inducedResidueAutHom_r]
    exact congrArg r (Subtype.ext h.symm)
  have hfix : ∀ (σ : towerGaloisGroup₂ E F A l (Set.range S)) (b : W), σ b = b → ρ σ (r b) = r b :=
    fun σ b h => hρ σ b b h.symm
  have := isGalois_proLTower E F A l (Set.range S)
  have := isGalois_proLTower (IsLocalRing.ResidueField O) Fb (AlgebraicClosure Fb) l (Set.range Sb)
  have := (compact_totallyDisconnected_towerGroup E F A l (Set.range S)).1
  have : T2Space (towerGaloisGroup₂ (IsLocalRing.ResidueField O) Fb (AlgebraicClosure Fb) l (Set.range Sb)) :=
    krullTopology_t2
  have hEc : IsAlgClosed E := hE.1
  have hlE : (l : E) ≠ 0 := TowerValuationRingUnique.natCast_ne_zero_of_residueField₂ l hl0
  have hLay : ∀ s : Finset (twT E F A l (Set.range S)),
      ∃ E' : IntermediateField F (twT E F A l (Set.range S)), (∀ x ∈ s, x ∈ E') ∧
        (∀ σ : towerGaloisGroup₂ E F A l (Set.range S), (∀ b : W, (b : twT E F A l (Set.range S)) ∈ E' →
          ρ σ (r b) = r b) → ∀ x ∈ E', σ x = x) ∧
        ∀ τ : towerGaloisGroup₂ (IsLocalRing.ResidueField O) Fb (AlgebraicClosure Fb) l (Set.range Sb),
          ∃ σ : towerGaloisGroup₂ E F A l (Set.range S),
          ∀ b : W, (b : twT E F A l (Set.range S)) ∈ E' → ρ σ (r b) = τ (r b) := by
    classical
    intro s
    obtain ⟨E0, hfd, hgal, hdeg, hunr, hsE⟩ := towerLayersDirected_main E F A l
      ⟨hEc, R.Gr.fun_F, hC.2.2.2.2.1, hC.2.2.2.2.2, hl, hlE⟩ (Set.range S)
      (Finset.image (fun x : twT E F A l (Set.range S) => (x : A)) s) (by
        intro x hx
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
        exact y.2)
    have hle : E0 ≤ twT E F A l (Set.range S) :=
      le_iSup_of_le (ι := {M : IntermediateField F A // FiniteDimensional F M ∧ IsGalois F M ∧
        (∃ a : ℕ, Module.finrank F M = l ^ a) ∧ twUnramOff E F A (Set.range S) M})
        (f := fun M => M.1) ⟨E0, hfd, hgal, hdeg, hunr⟩ le_rfl
    have := hfd
    have := hgal
    obtain ⟨hi, hsu⟩ := finite_galois_layer_reduction hl hE hl0 R W hWc r hrk hrL hB ρ hρ E0 hdeg hunr hle
    refine ⟨E0.comap (twT E F A l (Set.range S)).val,
      fun x hx => hsE _ (Finset.mem_image_of_mem
        (fun x : twT E F A l (Set.range S) => (x : A)) hx),
      fun σ h x hx => hi σ h x hx, fun τ => hsu τ⟩
  obtain ⟨red, hred⟩ := exists_continuousMulEquiv_eq_residueAction W r hrs ρ hLay hfix
  exact ⟨red, fun σ b h => by
    rw [hred, inducedResidueAutHom_r]⟩

end TowerGaloisIsomorphism
end G
end PadicSections
