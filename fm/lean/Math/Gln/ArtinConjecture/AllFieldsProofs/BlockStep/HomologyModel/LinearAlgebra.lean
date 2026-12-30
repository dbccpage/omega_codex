import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange

variable {K : Type} [Field K] {E E' E'' : Type} [AddCommGroup E] [Module K E] [AddCommGroup E'] [Module K E']
  [AddCommGroup E''] [Module K E'']

theorem exists_decomp (G : E' →ₗ[K] E) (H : E →ₗ[K] E'') (M : E →ₗ[K] E)
    (hM : ∀ v, H v = 0 → M v ∈ LinearMap.range G) :
    ∃ (X : E →ₗ[K] E') (Y : E'' →ₗ[K] E), M = G ∘ₗ X + Y ∘ₗ H := by
  set q := (LinearMap.range G).mkQ
  have hle : LinearMap.ker H ≤ LinearMap.ker (q ∘ₗ M) := fun v hv => by
    simpa [q, Submodule.Quotient.mk_eq_zero] using hM v hv
  let ψ : LinearMap.range H →ₗ[K] E ⧸ LinearMap.range G :=
    ((LinearMap.ker H).liftQ (q ∘ₗ M) hle) ∘ₗ (H.quotKerEquivRange).symm.toLinearMap
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ψ
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective q (Submodule.range_mkQ _)
  have key : ∀ v, (M - σ ∘ₗ φ ∘ₗ H) v ∈ LinearMap.range G := by
    intro v
    have h1 : φ (H v) = q (M v) := by
      have := congrArg (fun g => g ⟨H v, LinearMap.mem_range_self H v⟩) hφ
      simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
      rw [this]
      simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe]
      have : (H.quotKerEquivRange).symm ⟨H v, LinearMap.mem_range_self H v⟩ = Submodule.Quotient.mk v := by
        rw [LinearEquiv.symm_apply_eq]; rfl
      rw [this]; rfl
    have h2 : q (σ (φ (H v))) = q (M v) := by
      rw [← LinearMap.comp_apply q σ, hσ, LinearMap.id_apply, h1]
    rw [← Submodule.Quotient.mk_eq_zero]
    change q ((M - σ ∘ₗ φ ∘ₗ H) v) = 0
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, h2, sub_self]
  obtain ⟨τ, hτ⟩ := LinearMap.exists_rightInverse_of_surjective G.rangeRestrict G.range_rangeRestrict
  refine ⟨τ ∘ₗ LinearMap.codRestrict (LinearMap.range G) (M - σ ∘ₗ φ ∘ₗ H) key, σ ∘ₗ φ, ?_⟩
  ext v
  have : G (τ ⟨_, key v⟩) = (M - σ ∘ₗ φ ∘ₗ H) v := by
    have := congrArg (fun g => (g ⟨_, key v⟩ : LinearMap.range G)) hτ
    simpa using congrArg Subtype.val this
  simp only [LinearMap.add_apply, LinearMap.comp_apply]
  have e : (LinearMap.codRestrict (LinearMap.range G) (M - σ ∘ₗ φ ∘ₗ H) key) v = ⟨_, key v⟩ := rfl
  rw [e, this]; simp

theorem exists_factor [FiniteDimensional K E] (G : E' →ₗ[K] E) (H : E →ₗ[K] E'') (N : E →ₗ[K] E) (c : K) (hc : c ≠ 0)
    (hHG : ∀ v, H (G v) = 0) (hHN : ∀ v, H v = 0 → H (N v) = 0) (hNG : ∀ v, N (G v) ∈ LinearMap.range G)
    (hN2 : ∀ v, H v = 0 → N (N v) - c • N v ∈ LinearMap.range G) :
    ∃ (m : ℕ) (U : E →ₗ[K] (Fin m → K)) (V : (Fin m → K) →ₗ[K] E), U ∘ₗ G = 0 ∧ H ∘ₗ V = 0 ∧
      U ∘ₗ N ∘ₗ V = c • LinearMap.id ∧ ∀ v, H v = 0 → c • V (U v) - N v ∈ LinearMap.range G := by
  set Kh := LinearMap.ker H
  set C : Submodule K Kh := (LinearMap.range G).comap Kh.subtype
  let Nk : Kh →ₗ[K] Kh := N.restrict (p := Kh) (q := Kh) fun v hv => hHN v hv
  have hC : C ≤ C.comap Nk := by
    rintro w hw
    obtain ⟨v', hv'⟩ := hw
    show N w.1 ∈ LinearMap.range G
    have hw : G v' = w.1 := hv'
    rw [← hw]; exact hNG v'
  let Nb : Kh ⧸ C →ₗ[K] Kh ⧸ C := C.mapQ C Nk hC
  let e : Kh ⧸ C →ₗ[K] Kh ⧸ C := c⁻¹ • Nb
  have hmk : ∀ w : Kh, Nb (C.mkQ w) = C.mkQ (Nk w) := fun w => rfl
  have hNN : ∀ w : Kh, Nb (Nb (C.mkQ w)) = c • Nb (C.mkQ w) := by
    intro w
    rw [hmk, hmk, ← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    show (N (N w.1) - c • N w.1) ∈ LinearMap.range G
    exact hN2 w.1 w.2
  have idem : ∀ β, e (e β) = e β := by
    intro β
    obtain ⟨w, rfl⟩ := C.mkQ_surjective β
    simp only [e, LinearMap.smul_apply, map_smul, hNN, smul_smul]
    rw [inv_mul_cancel₀ hc, mul_one]
  set I := LinearMap.range e
  have fixI : ∀ β ∈ I, e β = β := by
    rintro _ ⟨β, rfl⟩; exact idem β
  let b := Module.finBasis K I
  obtain ⟨ρ, hρ⟩ := LinearMap.exists_rightInverse_of_surjective C.mkQ (Submodule.range_mkQ C)
  let U0 : Kh →ₗ[K] (Fin (Module.finrank K I) → K) := b.equivFun.toLinearMap ∘ₗ e.rangeRestrict ∘ₗ C.mkQ
  obtain ⟨U, hU⟩ := LinearMap.exists_extend U0
  have hUK : ∀ w : Kh, U w.1 = U0 w := fun w => congrArg (fun g => g w) hU
  let V : (Fin (Module.finrank K I) → K) →ₗ[K] E := Kh.subtype ∘ₗ ρ ∘ₗ I.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have hρ' : ∀ β, C.mkQ (ρ β) = β := fun β => congrArg (fun g => g β) hρ
  refine ⟨Module.finrank K I, U, V, ?_, ?_, ?_, ?_⟩
  · ext v' i
    have hm : H (G v') = 0 := hHG v'
    have := hUK ⟨G v', hm⟩
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    have h0 : C.mkQ (⟨G v', hm⟩ : Kh) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨v', rfl⟩
    have h1 : U (G v') = 0 := by
      have e1 : U (G v') = U0 ⟨G v', hm⟩ := this
      rw [e1]; simp only [U0, LinearMap.comp_apply, h0, map_zero]
    rw [h1]
  · ext u
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, V, Submodule.subtype_apply]
    exact (ρ _).2
  · refine LinearMap.ext fun u => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
    set β : I := b.equivFun.symm u
    have hV : V u = (ρ β.1).1 := rfl
    rw [hV]
    have hNk : N (ρ β.1).1 = (Nk (ρ β.1)).1 := rfl
    rw [hNk, hUK]
    have hf := fixI β.1 β.2
    simp only [e, LinearMap.smul_apply] at hf
    have h1 : C.mkQ (Nk (ρ β.1)) = c • β.1 := by
      rw [← hmk, hρ']
      calc Nb β.1 = c • (c⁻¹ • Nb β.1) := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
        _ = c • β.1 := by rw [hf]
    have h2 : e.rangeRestrict (C.mkQ (Nk (ρ β.1))) = c • β := by
      apply Subtype.ext
      show e (C.mkQ (Nk (ρ β.1))) = (c • β : I).1
      rw [h1, map_smul, fixI _ β.2]; rfl
    show b.equivFun (e.rangeRestrict (C.mkQ (Nk (ρ β.1)))) = c • u
    rw [h2, map_smul]
    simp only [β, LinearEquiv.apply_symm_apply]
  · intro v hv
    have hUv := hUK ⟨v, hv⟩
    have hVU : V (U v) = (ρ (e (C.mkQ ⟨v, hv⟩))).1 := by
      have e1 : U v = U0 ⟨v, hv⟩ := hUv
      rw [e1]
      simp [V, U0]
    rw [hVU]
    have hmem : c • ρ (e (C.mkQ ⟨v, hv⟩)) - Nk ⟨v, hv⟩ ∈ C := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_smul, hρ', ← hmk]
      simp only [e, LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ hc, one_smul, sub_self]
    exact hmem

end ArtinAllFieldsProofs.StageRingChange
