import Gln.ArtinConjecture.GaloisFields.RealGroups.TorusWeightVector.DiagonalElements
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix
noncomputable section
namespace ArtinGaloisProofs.OnePlaceTorusProjection

variable {n : ℕ}

def IsUnitaryTorusElement (t : GL (Fin n) ℂ) : Prop := t ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n) ∧ ∀ a b, a ≠ b → t.val a b = 0

theorem isUnitaryTorusElement_diagonalUnit (u : Fin n → ℂˣ) (hu : ∀ a, ‖(u a : ℂ)‖ = 1) : IsUnitaryTorusElement (dg u) := ⟨diagonalUnit_mem_unitaryGroup₂ u hu, diagonalUnit_apply_ne₂ u⟩

def TorsionEigenspace (Y : Submodule ℂ (GL (Fin n) ℂ → ℂ)) (k : Fin n → ℤ) (m : ℕ) : Submodule ℂ (GL (Fin n) ℂ → ℂ) where
  carrier := {y | y ∈ Y ∧ ∀ z : Fin n → ℤ,
    SymplecticTransfer.rt (dg (fun a => cu ((z a : ℝ) / m))) y = chi k (fun a => cu ((z a : ℝ) / m)) • y}
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨Y.add_mem hf hg, fun z => ?_⟩
    rw [show ∀ h : GL (Fin n) ℂ, SymplecticTransfer.rt h (f + g) = SymplecticTransfer.rt h f + SymplecticTransfer.rt h g from fun _ => rfl, hf' z, hg' z, smul_add]
  zero_mem' := ⟨Y.zero_mem, fun z => by rw [smul_zero]; rfl⟩
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    refine ⟨Y.smul_mem c hf, fun z => ?_⟩
    rw [show ∀ h : GL (Fin n) ℂ, SymplecticTransfer.rt h (c • f) = c • SymplecticTransfer.rt h f from fun _ => rfl, hf' z, smul_comm]

theorem torsionEigenspace_le (Y : Submodule ℂ (GL (Fin n) ℂ → ℂ)) (k : Fin n → ℤ) (m : ℕ) : TorsionEigenspace Y k m ≤ Y := fun _ h => h.1

theorem Vm_factorial_antitone (Y : Submodule ℂ (GL (Fin n) ℂ → ℂ)) (k : Fin n → ℤ) {e e' : ℕ} (h : e ≤ e') :
    TorsionEigenspace Y k e'.factorial ≤ TorsionEigenspace Y k e.factorial := by
  rintro y ⟨hy, hy'⟩
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial h
  refine ⟨hy, fun z => ?_⟩
  have hz : (fun a => cu ((z a : ℝ) / e.factorial)) = (fun a => cu (((z a * q : ℤ) : ℝ) / e'.factorial)) := by
    funext a; congr 1
    rw [hq]; push_cast
    have : (e.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero e
    have : (q : ℝ) ≠ 0 := by
      intro h0; have : q = 0 := by exact_mod_cast h0
      rw [this, mul_zero] at hq; exact Nat.factorial_ne_zero e' hq
    field_simp
  rw [hz]; exact hy' (fun a => z a * q)

def TorsionAverage₂ (k : Fin n → ℤ) (m : ℕ) [NeZero m] (f : GL (Fin n) ℂ → ℂ) : GL (Fin n) ℂ → ℂ :=
  ∑ j : Fin n → ZMod m, (chi k (fun a => cz (j a)))⁻¹ • RightTranslationLinear₂ (dg (fun a => cz (j a))) f

theorem Am_mem (Y : Submodule ℂ (GL (Fin n) ℂ → ℂ)) (k : Fin n → ℤ) (m : ℕ) [NeZero m]
    (hY : ∀ t : GL (Fin n) ℂ, IsUnitaryTorusElement t → ∀ f ∈ Y, SymplecticTransfer.rt t f ∈ Y) (f : GL (Fin n) ℂ → ℂ) (hf : f ∈ Y) :
    TorsionAverage₂ k m f ∈ TorsionEigenspace Y k m := by
  have hmem : TorsionAverage₂ k m f ∈ Y := Y.sum_mem fun j _ => Y.smul_mem _ (hY _ (isUnitaryTorusElement_diagonalUnit _ fun a => norm_zmodCharacter _) f hf)
  refine ⟨hmem, fun z => ?_⟩
  have hz : (fun a => cu ((z a : ℝ) / m)) = (fun a => cz ((z a : ℤ) : ZMod m)) := by
    funext a; rw [zmodCharacter_intCast]
  rw [hz]
  set j0 : Fin n → ZMod m := fun a => ((z a : ℤ) : ZMod m)
  rw [← Lr_apply, TorsionAverage₂, map_sum, Finset.smul_sum]
  simp only [map_smul, Lr_apply, rightTranslate_rightTranslate₁₀]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight j0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : (dg fun a => cz (j0 a)) * (dg fun a => cz (j a)) = dg (fun a => cz (((Equiv.addRight j0) j) a)) := by
    rw [← map_mul]; congr 1; funext a; simp [zmodCharacter_add, mul_comm]
  have e2 : chi k (fun a => cz (((Equiv.addRight j0) j) a)) = chi k (fun a => cz (j a)) * chi k (fun a => cz (j0 a)) := by
    rw [← chi_mul]; congr 1; funext a; simp [zmodCharacter_add]
  rw [e1, e2, smul_smul]
  congr 1
  have h1 := chi_ne k (fun a => cz (j a))
  have h2 := chi_ne k (fun a => cz (j0 a))
  field_simp
  rfl

theorem Am_ell (Y : Submodule ℂ (GL (Fin n) ℂ → ℂ)) (k : Fin n → ℤ) (m : ℕ) [NeZero m]
    (ℓ : (GL (Fin n) ℂ → ℂ) →ₗ[ℂ] ℂ)
    (hℓ : ∀ t : GL (Fin n) ℂ, IsUnitaryTorusElement t → ∀ f ∈ Y, ℓ (SymplecticTransfer.rt t f) = (∏ a, (t.val a a) ^ (k a)) * ℓ f)
    (f : GL (Fin n) ℂ → ℂ) (hf : f ∈ Y) :
    ℓ (TorsionAverage₂ k m f) = (Fintype.card (Fin n → ZMod m) : ℂ) * ℓ f := by
  have hY' : ∀ j : Fin n → ZMod m, (chi k (fun a => cz (j a)))⁻¹ * ℓ (RightTranslationLinear₂ (dg (fun a => cz (j a))) f) = ℓ f := by
    intro j
    rw [Lr_apply, hℓ _ (isUnitaryTorusElement_diagonalUnit _ fun a => norm_zmodCharacter _) f hf, prod_diagonalUnit_zpow_eq_chi, ← mul_assoc, inv_mul_cancel₀ (chi_ne _ _), one_mul]
  rw [TorsionAverage₂, map_sum]
  simp only [map_smul, smul_eq_mul, hY', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end ArtinGaloisProofs.OnePlaceTorusProjection
