import Gln.ArtinConjecture.GaloisFields.RealGroups.TorusWeightVector.PermutationMatrix
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix
noncomputable section
namespace ArtinGaloisProofs.OnePlaceTorusProjection

variable {N : ℕ}

theorem cont_of_smooth (g : GL (Fin N) ℂ → ℂ) (h : AutomorphicRepresentationsGL.SmoothG g) : Continuous g := by
  obtain ⟨F, hF, hfe⟩ := h
  have e : g = F ∘ (fun x : GL (Fin N) ℂ => fun a b => x.val a b) := funext hfe
  rw [e]
  refine hF.continuousOn.comp_continuous ?_ fun x => ?_
  · have hv : Continuous (fun x : GL (Fin N) ℂ => (x.val : Matrix (Fin N) (Fin N) ℂ)) :=
      (Units.continuous_iff.mp continuous_id).1
    exact continuous_pi fun a => continuous_pi fun b => hv.matrix_elem a b
  · show (x.val).det ≠ 0
    exact ((Matrix.isUnit_iff_isUnit_det _).mp x.isUnit).ne_zero

theorem goodW (hPL : ArtinGalois.HarmonicFormComparison.PiLoc) (k : Fin N → ℤ) (a : Fin N → ℤ × ℂ) (σ : Equiv.Perm (Fin N))
    (hσ : ∀ i, (a i).1 = k (σ i))
    (hGK : AutomorphicRepresentationsGL.IsGK (Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2)))
    (f : GL (Fin N) ℂ → ℂ) (hf : f ∈ Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2)) :
    StableSubspacesHaveWeightVector k (Submodule.span ℂ ((fun t => SymplecticTransfer.rt t f) '' (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) : Set (GL (Fin N) ℂ)))) ∧
    f ∈ Submodule.span ℂ ((fun t => SymplecticTransfer.rt t f) '' (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) : Set (GL (Fin N) ℂ))) ∧
    Submodule.span ℂ ((fun t => SymplecticTransfer.rt t f) '' (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) : Set (GL (Fin N) ℂ))) ≤
      Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2) := by
  set P := Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite fun i => AutomorphicRepresentationsGL.chC (a i).1 (a i).2) with hP
  set W := Submodule.span ℂ ((fun t => SymplecticTransfer.rt t f) '' (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) : Set (GL (Fin N) ℂ))) with hW
  have hWP : W ≤ P := by
    rw [hW, Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    exact (hGK f hf).2.2.1 t ht
  have hfW : f ∈ W := by
    have : SymplecticTransfer.rt 1 f = f := by funext g; simp [SymplecticTransfer.rt]
    rw [← this]; exact Submodule.subset_span ⟨1, Subgroup.one_mem _, rfl⟩
  have hWfd : FiniteDimensional ℂ W := (hGK f hf).2.1
  have hWc : ∀ g ∈ W, Continuous g := fun g hg => cont_of_smooth g (hGK g (hWP hg)).1
  have hKW : KSl W := by
    intro t ht g hg
    have : W ≤ W.comap (RightTranslationLinear₂ t) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨s, hs, rfl⟩
      show RightTranslationLinear₂ t (SymplecticTransfer.rt s f) ∈ W
      rw [Lr_apply, rightTranslate_rightTranslate₁₀]
      exact Submodule.subset_span ⟨t * s, Subgroup.mul_mem _ ht hs, rfl⟩
    have h := this hg
    rw [Submodule.mem_comap, Lr_apply] at h
    exact h
  refine ⟨⟨hWfd, hWc, hKW, fun C hCW hC0 hKC => ?_⟩, hfW, hWP⟩
  haveI : FiniteDimensional ℂ C := Submodule.finiteDimensional_of_le hCW
  set p := pm σ with hp
  have hpK : p ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) := permMatrixUnit_mem_unitaryGroup σ
  refine avg C (fun g hg => hWc g (hCW hg)) k (fun t ht g hg => hKC t ht.1 g hg)
    (LinearMap.proj (R := ℂ) (φ := fun _ : GL (Fin N) ℂ => ℂ) p) ?_ ?_
  · intro t ht g hg
    show g (p * t) = (∏ i, (t.val i i) ^ (k i)) * g p
    set t' := p * t * p⁻¹ with ht'def
    have ht' : t' ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) := Subgroup.mul_mem _ (Subgroup.mul_mem _ hpK ht.1) (Subgroup.inv_mem _ hpK)
    have hoff : ∀ i j, i ≠ j → t'.val i j = 0 := fun i j hij => by
      rw [ht'def, permMatrixUnit_conj_apply]; exact ht.2 _ _ (σ.injective.ne hij)
    have hgp : SymplecticTransfer.rt p g ∈ P := hWP (hCW (hKC p hpK g hg))
    have h1 := (hPL N (fun i => (a i).1) (fun i => (a i).2)).1 t' ht' hoff (SymplecticTransfer.rt p g) hgp
    have e1 : t' * p = p * t := by rw [ht'def, mul_assoc, inv_mul_cancel, mul_one]
    have e2 : (∏ i, (t'.val i i) ^ (a i).1) = ∏ i, (t.val i i) ^ (k i) := by
      simp only [ht'def, hp, permMatrixUnit_conj_apply, hσ]
      exact Equiv.prod_comp σ (fun j => (t.val j j) ^ (k j))
    have h2 : SymplecticTransfer.rt p g t' = g (p * t) := by show g (t' * p) = _; rw [e1]
    have h3 : SymplecticTransfer.rt p g 1 = g p := by show g (1 * p) = _; rw [one_mul]
    rw [← h2, h1, e2, h3]
  · obtain ⟨F, hFC, hF1⟩ := (hPL N (fun i => (a i).1) (fun i => (a i).2)).2 C (hCW.trans hWP) inferInstance
      (fun t ht F hF => hKC t ht F hF) hC0
    refine ⟨SymplecticTransfer.rt p⁻¹ F, hKC _ (Subgroup.inv_mem _ hpK) F hFC, ?_⟩
    show F (p * p⁻¹) ≠ 0
    rwa [mul_inv_cancel]

end ArtinGaloisProofs.OnePlaceTorusProjection
