import Gln.ArtinConjecture.GaloisFields.Topology.Subdivision.SmallHull
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.SubdivisionArgument
open ArtinGalois.Z Matrix NumberField
open scoped Classical ComplexOrder

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem conj_eq (σ : K →+* ℂ) : (starRingEnd ℂ).comp σ = ComplexEmbedding.conjugate σ := by
  ext x; simp [ComplexEmbedding.conjugate_coe_eq]

theorem phi_not_real (X : Setup K N) (σ : X.Φ) : ¬ ComplexEmbedding.IsReal σ.1 := fun hr => by
  rw [ComplexEmbedding.isReal_iff] at hr
  have h := X.typ σ.1
  rw [conj_eq, hr] at h
  exact iff_not_self h

theorem phi_inj (X : Setup K N) {σ σ' : X.Φ} (h : InfinitePlace.mk σ.1 = InfinitePlace.mk σ'.1) : σ = σ' := by
  rcases InfinitePlace.mk_eq_iff.1 h with e | e
  · exact Subtype.ext e
  · exfalso
    have h1 := (X.typ σ.1).1 σ.2
    rw [conj_eq, e] at h1
    exact h1 σ'.2

def adj (σ : K →+* ℂ) (z : ℂ) : ℂ := if (InfinitePlace.mk σ).embedding = σ then z else starRingEnd ℂ z

theorem adj_adj (σ : K →+* ℂ) (z : ℂ) : adj σ (adj σ z) = z := by
  unfold adj; split_ifs <;> simp

theorem adj_emb (σ : K →+* ℂ) (x : K) : adj σ ((InfinitePlace.mk σ).embedding x) = σ x := by
  unfold adj
  split_ifs with h
  · rw [h]
  · rcases InfinitePlace.embedding_mk_eq σ with e | e
    · exact absurd e h
    · rw [e, ComplexEmbedding.conjugate_coe_eq]; simp

theorem adj_cont (σ : K →+* ℂ) : Continuous (adj σ) := by
  unfold adj; split_ifs
  · exact continuous_id
  · exact Complex.continuous_conj

def Psi (X : Setup K N) (m : mixedEmbedding.mixedSpace K) : X.Φ → ℂ := fun σ =>
  adj σ.1 (m.2 ⟨InfinitePlace.mk σ.1, InfinitePlace.isComplex_mk_iff.2 (phi_not_real X σ)⟩)

theorem Psi_surj (X : Setup K N) : Function.Surjective (Psi X) := by
  intro c
  refine ⟨(0, fun w => if h : ∃ σ : X.Φ, InfinitePlace.mk σ.1 = w.1 then adj (Classical.choose h).1
    (c (Classical.choose h)) else 0), ?_⟩
  funext σ
  simp only [Psi]
  have hex : ∃ σ' : X.Φ, InfinitePlace.mk σ'.1 = InfinitePlace.mk σ.1 := ⟨σ, rfl⟩
  rw [dif_pos hex]
  have e : Classical.choose hex = σ := phi_inj X (Classical.choose_spec hex)
  rw [e, adj_adj]

theorem dense_phi (X : Setup K N) : DenseRange (fun x : K => fun σ : X.Φ => σ.1 x) := by
  have hE : (fun x : K => fun σ : X.Φ => σ.1 x) =
      (Psi X ∘ InfiniteAdeleRing.ringEquiv_mixedSpace K) ∘ algebraMap K (InfiniteAdeleRing K) := by
    funext x σ
    simp only [Function.comp_apply, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, Psi]
    rw [mixedEmbedding.mixedEmbedding_apply_isComplex, adj_emb]
  have hc : Continuous (Psi X ∘ InfiniteAdeleRing.ringEquiv_mixedSpace K) := by
    refine continuous_pi fun σ => ?_
    simp only [Function.comp_def, Psi, InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    exact (adj_cont σ.1).comp ((InfinitePlace.Completion.isometry_extensionEmbedding _).continuous.comp
      (continuous_apply _))
  rw [hE]
  exact DenseRange.comp ((Psi_surj X).comp (InfiniteAdeleRing.ringEquiv_mixedSpace K).surjective).denseRange
    (InfiniteAdeleRing.denseRange_algebraMap K) hc

theorem smallForm_holds : SmallForm := by
  intro K _ _ N X x x' α β _ _ h σ w
  have hq : ∀ A : Matrix (Fin N) (Fin N) ℂ, Continuous fun u : Fin N → ℂ => (star u ⬝ᵥ A *ᵥ u).re := fun A =>
    Complex.continuous_re.comp (Continuous.dotProduct continuous_star (continuous_const.matrix_mulVec continuous_id))
  have hcol : ∀ τ : X.Φ, Continuous fun W : Fin N → X.Φ → ℂ => fun i => W i τ := fun τ =>
    continuous_pi fun i => (continuous_apply τ).comp (continuous_apply i)
  let L : (Fin N → X.Φ → ℂ) → ℝ := fun W =>
    α * ∑ τ : X.Φ, (star (fun i => W i τ) ⬝ᵥ (hm (x τ))⁻¹ *ᵥ (fun i => W i τ)).re -
      β * ∑ τ : X.Φ, (star (fun i => W i τ) ⬝ᵥ (hm (x' τ))⁻¹ *ᵥ (fun i => W i τ)).re
  have hL : Continuous L := by
    refine (continuous_const.mul (continuous_finsetSum _ fun τ _ => (hq _).comp (hcol τ))).sub
      (continuous_const.mul (continuous_finsetSum _ fun τ _ => (hq _).comp (hcol τ)))
  have hd : DenseRange (Pi.map fun _ : Fin N => fun x : K => fun σ : X.Φ => σ.1 x) :=
    DenseRange.piMap fun _ => dense_phi X
  let W0 : Fin N → X.Φ → ℂ := fun i τ => if τ = σ then w i else 0
  have h0 : L W0 ≤ 0 := hd.induction_on (p := fun W => L W ≤ 0) W0 (isClosed_le hL continuous_const)
    fun v => by
      have := h v
      simp only [L, Pi.map_apply, sub_nonpos]
      exact this
  have hs : ∀ A : X.Φ → Matrix (Fin N) (Fin N) ℂ,
      ∑ τ : X.Φ, (star (fun i => W0 i τ) ⬝ᵥ A τ *ᵥ (fun i => W0 i τ)).re = (star w ⬝ᵥ A σ *ᵥ w).re := by
    intro A
    rw [Finset.sum_eq_single σ (fun τ _ hτ => by
      simp only [W0, if_neg hτ]; rw [show (fun _ : Fin N => (0 : ℂ)) = 0 from rfl]; simp) (fun hσ => absurd (Finset.mem_univ σ) hσ)]
    simp [W0]
  simp only [L] at h0
  rw [hs, hs] at h0
  linarith

theorem hullSmall4_holds : HullSmall4 := hullSmall4_of smallForm_holds

end ArtinGaloisProofs.SubdivisionArgument
