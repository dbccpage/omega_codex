import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GaloisCommutant.TorsionFinite
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GaloisCommutant.EndomorphismsCommute
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.RationalTateSpace

noncomputable section

open Classical Pointwise

namespace PadicSections.G.GaloisCommutantPart02

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ZarhinThetaJacobians Matrix PadicSections.G.TorsionFiniteness₂

theorem fxM (hAnC : PadicSections.G.RationalTateSpace.TorsionInTateSpace) : PadicSections.G.Statements₂.FxM := by
  intro hId0 hC hG hGs hTf hDv
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hfg l _ ζ n _ ι₀ Ψ hl hζ hTl r E z hGc F₁ hF₁ hFG S hSr
    hSst F₂ hF₂
  have hG' : ∀ (σ : Ω ≃ₐ[K] Ω) (g : Matrix n n ℚ_[l]), GlS ι₀ σ g → ∀ x, act T σ (ι₀ x) = ι₀ (g *ᵥ x) :=
    fun σ g hg x => hG p K k Ω hp hU h T hT l n ι₀ σ g hg x
  have hnd : ∀ j : ℕ, ¬ p ∣ l ^ j := fun j hd =>
    hl ((Nat.prime_dvd_prime_iff_eq hp (Fact.out : l.Prime)).mp (hp.dvd_of_dvd_pow hd)).symm
  set W := PadicSections.G.RationalTateSpace.RationalTateSpace₂ ι₀ S with hWdef
  have hWS : ∀ w ∈ W, ι₀ w ∈ S := fun w hw => by simpa using hw 1
  have hWst : ∀ (σ : Ω ≃ₐ[K] Ω) (g : Matrix n n ℚ_[l]), Fix F₁ σ → GlS ι₀ σ g →
      W.map (Matrix.toLin' g) ≤ W := by
    rintro σ g hσ hg _ ⟨v, hv, rfl⟩ c
    show ι₀ (c • (Matrix.toLin' g v)) ∈ S
    rw [Matrix.toLin'_apply, ← Matrix.mulVec_smul, ← hG' σ g hg]
    exact hSst σ hσ _ (hv c)
  obtain ⟨e, he, hee, hrange⟩ :=
    hId0 p K k Ω hp hU h T hT hfg l ζ n ι₀ Ψ hl hζ hTl r E z hGc F₁ hF₁ hFG W hWst
  obtain ⟨F₃, hF₃fg, hF₃⟩ := hC p K k Ω hp hU h T hT l ζ n ι₀ Ψ hl hζ hTl r E z hGc e he
  obtain ⟨c₀, hc₀⟩ := hAnC l n (ThetaQuotientGroup T) ι₀ S hTl.1
  obtain ⟨N', hN'⟩ := boundM (1 - e)
  set D' : Matrix n n ℚ_[l] := ((l : ℚ_[l]) ^ N') • (1 - e) with hD'def
  set D : Matrix n n ℚ_[l] := ((l : ℚ_[l]) ^ c₀) • D' with hDdef
  have hD'i : ∀ i j, ‖D' i j‖ ≤ 1 := fun i j => by
    simpa [D', smul_eq_mul] using hN' i j
  have hew : ∀ w ∈ W, e *ᵥ w = w := by
    intro w hw
    rw [← hrange] at hw
    obtain ⟨u, rfl⟩ := hw
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hee]
  have hD'W : ∀ w ∈ W, D' *ᵥ w = 0 := by
    intro w hw
    rw [hD'def, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hew w hw, sub_self, smul_zero]
  have hDS : ∀ d, ι₀ d ∈ S → ι₀ (D *ᵥ d) = 0 := by
    intro d hd
    obtain ⟨w, hw, hwd⟩ := hc₀ d hd
    have h1 : D *ᵥ d = D' *ᵥ (((l : ℚ_[l]) ^ c₀) • d - w) := by
      rw [Matrix.mulVec_sub, hD'W w hw, sub_zero, Matrix.mulVec_smul, hDdef, Matrix.smul_mulVec]
    rw [h1]
    apply (hTl.1 _).mpr
    apply norm_mulVec_le_one D' _ hD'i
    intro i
    simpa [smul_eq_mul] using hwd i
  have hDg : ∀ (σ : Ω ≃ₐ[K] Ω) (g : Matrix n n ℚ_[l]), Fix F₃ σ → GlS ι₀ σ g → D * g = g * D := by
    intro σ g hσ hg
    have h1 := hF₃ σ g hσ hg
    rw [hDdef, hD'def, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, sub_mul, mul_sub,
      one_mul, mul_one, h1]
  have hDv' : ∀ u, D *ᵥ u = ((l : ℚ_[l]) ^ (c₀ + N')) • ((1 - e) *ᵥ u) := by
    intro u
    rw [hDdef, hD'def, Matrix.smul_mulVec, Matrix.smul_mulVec, smul_smul, ← pow_add]
  let F : IntermediateField K Ω := (F₁ ⊔ F₂) ⊔ F₃
  have hFfg : F.FG := PadicSections.G.FinitelyGeneratedSup.fg_sup (PadicSections.G.FinitelyGeneratedSup.fg_sup hFG hF₂) hF₃fg
  set Fin0 := {x : ThetaQuotientGroup T | (∃ m : ℕ, ¬ p ∣ m ∧ m • x = 0) ∧ ∀ σ : Ω ≃ₐ[K] Ω, Fix F σ → act T σ x = x}
    with hyp166
  have hFiniteClassesAtLevelZero : Fin0.Finite := hTf p K k Ω hp hU h T hT hfg F hFfg
  have hΦ : ∀ v, (∀ σ : Ω ≃ₐ[K] Ω, Fix (F₁ ⊔ F₂) σ → act T σ (ι₀ v) - ι₀ v ∈ S) →
      ι₀ (D *ᵥ v) ∈ Fin0 := by
    intro v hv
    refine ⟨?_, fun σ hσ => ?_⟩
    · obtain ⟨j, hj⟩ := (hTl.2.1 (ι₀ (D *ᵥ v))).mp ⟨_, rfl⟩
      exact ⟨l ^ j, hnd j, hj⟩
    · obtain ⟨g, hg, -⟩ := hGs p K k Ω hp hU h T hT l ζ n ι₀ Ψ hl hζ hTl σ
      have hσ12 : Fix (F₁ ⊔ F₂) σ := fun c hc => hσ c (le_sup_left (b := F₃) hc)
      have hσ3 : Fix F₃ σ := fun c hc => hσ c (le_sup_right (a := F₁ ⊔ F₂) hc)
      rw [hG' σ g hg, Matrix.mulVec_mulVec, ← hDg σ g hσ3 hg, ← Matrix.mulVec_mulVec]
      have hd : ι₀ (g *ᵥ v - v) ∈ S := by
        rw [map_sub, ← hG' σ g hg]
        exact hv σ hσ12
      have h2 := hDS _ hd
      rw [Matrix.mulVec_sub, map_sub, sub_eq_zero] at h2
      exact h2
  set Tor := {y : ThetaQuotientGroup T | (l ^ (c₀ + N')) • y = 0} with hTordef
  have hTor : Tor.Finite := torFin T _ (hDv p K k Ω hp hU h T hT (l ^ (c₀ + N')) (hnd _)).2.1
  let R : ThetaQuotientGroup T → ThetaQuotientGroup T := fun y =>
    if hy : ∃ v0, (∀ σ : Ω ≃ₐ[K] Ω, Fix (F₁ ⊔ F₂) σ → act T σ (ι₀ v0) - ι₀ v0 ∈ S) ∧
      ι₀ (D *ᵥ v0) = y then ι₀ (Classical.choose hy) else 0
  refine ⟨((hFiniteClassesAtLevelZero.image R).add hTor).toFinset, ?_⟩
  rintro x ⟨v, rfl⟩ hx
  have hex : ∃ v0, (∀ σ : Ω ≃ₐ[K] Ω, Fix (F₁ ⊔ F₂) σ → act T σ (ι₀ v0) - ι₀ v0 ∈ S) ∧
      ι₀ (D *ᵥ v0) = ι₀ (D *ᵥ v) := ⟨v, hx, rfl⟩
  have hv0 := Classical.choose_spec hex
  have hRy : R (ι₀ (D *ᵥ v)) = ι₀ (Classical.choose hex) := by
    simp only [R, dif_pos hex]
  set v0 := Classical.choose hex with hyp500
  have hτ : ι₀ ((1 - e) *ᵥ (v - v0)) ∈ Tor := by
    show (l ^ (c₀ + N')) • ι₀ ((1 - e) *ᵥ (v - v0)) = 0
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], Nat.cast_pow, ← hDv', Matrix.mulVec_sub, map_sub,
      hv0.2, sub_self]
  refine ⟨R (ι₀ (D *ᵥ v)) + ι₀ ((1 - e) *ᵥ (v - v0)), ?_, ?_⟩
  · rw [Set.Finite.mem_toFinset]
    exact Set.add_mem_add (Set.mem_image_of_mem R (hΦ v hx)) hτ
  · have h3 : ι₀ v - (R (ι₀ (D *ᵥ v)) + ι₀ ((1 - e) *ᵥ (v - v0))) = ι₀ (e *ᵥ (v - v0)) := by
      rw [hRy, Matrix.sub_mulVec, Matrix.one_mulVec, ← map_add, ← map_sub]
      congr 1
      abel
    rw [h3]
    apply hWS
    rw [← hrange]
    exact ⟨v - v0, Matrix.toLin'_apply e (v - v0)⟩

end PadicSections.G.GaloisCommutantPart02
