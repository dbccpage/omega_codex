import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.CellResolutions.ComplexCoefficients
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.IntegralCellResolution

def sm {Γ I : Type} [Group Γ] (γ : Γ) (p : I × Γ) : I × Γ := (p.1, γ * p.2)

theorem lc_mapDomain {α β β' : Type} (v : α → β →₀ ℂ) (h : β → β') (z : α →₀ ℂ) :
    Finsupp.linearCombination ℂ (fun a => (v a).mapDomain h) z =
      (Finsupp.linearCombination ℂ v z).mapDomain h := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, Finsupp.mapDomain_add]
  | single a c => simp [Finsupp.linearCombination_single, Finsupp.mapDomain_smul]

theorem lc_comp {α β δ : Type} (v : α → β →₀ ℂ) (w : β → δ →₀ ℂ) (z : α →₀ ℂ) :
    Finsupp.linearCombination ℂ (fun a => Finsupp.linearCombination ℂ w (v a)) z =
      Finsupp.linearCombination ℂ w (Finsupp.linearCombination ℂ v z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single a c => simp [Finsupp.linearCombination_single]

theorem lc_equiv {Γ I J : Type} [Group Γ] (v : I × Γ → (J × Γ →₀ ℂ)) (γ : Γ)
    (hv : ∀ p, v (sm γ p) = (v p).mapDomain (sm γ)) (z : I × Γ →₀ ℂ) :
    Finsupp.linearCombination ℂ v (z.mapDomain (sm γ)) =
      (Finsupp.linearCombination ℂ v z).mapDomain (sm γ) := by
  rw [Finsupp.linearCombination_mapDomain, show v ∘ sm γ = fun a => (v a).mapDomain (sm γ) from funext hv,
    lc_mapDomain]

theorem cst_equiv {Γ I J : Type} [Group Γ] (f : I × Γ → (J × Γ →₀ ℤ)) (γ : Γ)
    (hf : ∀ p, f (sm γ p) = (f p).mapDomain (sm γ)) (p : I × Γ) :
    cst f (sm γ p) = (cst f p).mapDomain (sm γ) := by
  unfold cst
  rw [hf, Finsupp.mapDomain_mapRange _ _ _ _ (fun x y => Int.cast_add x y)]

theorem sum_eq_lc {α : Type} (z : α →₀ ℂ) :
    (z.sum fun _ a => a) = Finsupp.linearCombination ℂ (fun _ => (1 : ℂ)) z := by
  simp [Finsupp.linearCombination_apply]

section theta
variable {Γ I : Type} [Group Γ] (n : I → ℤ) (j0 : I)

def th (p : I × Γ) : I × Γ →₀ ℂ := Finsupp.single p 1 + Finsupp.single (j0, p.2) ((n p.1 : ℂ) - 1)

def thi (p : I × Γ) : I × Γ →₀ ℂ :=
  if p.1 = j0 then Finsupp.single p ((n j0 : ℂ)⁻¹)
  else Finsupp.single p 1 - Finsupp.single (j0, p.2) (((n p.1 : ℂ) - 1) / n j0)

theorem th_j0 (g : Γ) : th n j0 (j0, g) = Finsupp.single (j0, g) (n j0 : ℂ) := by
  rw [th, ← Finsupp.single_add]
  congr 1
  ring

theorem linearCombination_th_thi_cancel (hj : n j0 ≠ 0) (z : I × Γ →₀ ℂ) :
    Finsupp.linearCombination ℂ (th n j0) (Finsupp.linearCombination ℂ (thi n j0) z) = z := by
  have hj' : (n j0 : ℂ) ≠ 0 := by exact_mod_cast hj
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single p c =>
    obtain ⟨i, g⟩ := p
    rw [Finsupp.linearCombination_single, map_smul]
    by_cases hi : i = j0
    · subst hi
      rw [thi, if_pos rfl, Finsupp.linearCombination_single, th_j0, Finsupp.smul_single, Finsupp.smul_single,
        smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hj', mul_one]
    · rw [thi, if_neg hi, map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
        th_j0, Finsupp.smul_single, th, add_sub_assoc, ← Finsupp.single_sub]
      have e : ((n i : ℂ) - 1) - (((n i : ℂ) - 1) / (n j0 : ℂ)) • (n j0 : ℂ) = 0 := by
        rw [smul_eq_mul]; field_simp; ring
      rw [e, Finsupp.single_zero, add_zero, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem linearCombination_thi_th_cancel (hj : n j0 ≠ 0) (z : I × Γ →₀ ℂ) :
    Finsupp.linearCombination ℂ (thi n j0) (Finsupp.linearCombination ℂ (th n j0) z) = z := by
  have hj' : (n j0 : ℂ) ≠ 0 := by exact_mod_cast hj
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single p c =>
    obtain ⟨i, g⟩ := p
    rw [Finsupp.linearCombination_single, map_smul]
    by_cases hi : i = j0
    · subst hi
      rw [th_j0, Finsupp.linearCombination_single, thi, if_pos rfl, Finsupp.smul_single, Finsupp.smul_single,
        smul_eq_mul, smul_eq_mul, mul_inv_cancel₀ hj', mul_one]
    · rw [th, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul]
      have e1 : thi n j0 (j0, g) = Finsupp.single (j0, g) ((n j0 : ℂ)⁻¹) := by rw [thi, if_pos rfl]
      have e2 : thi n j0 (i, g) = Finsupp.single (i, g) 1 - Finsupp.single (j0, g) (((n i : ℂ) - 1) / n j0) := by
        rw [thi, if_neg hi]
      have e3 : ((n i : ℂ) - 1) • (n j0 : ℂ)⁻¹ = ((n i : ℂ) - 1) / (n j0 : ℂ) := by
        rw [smul_eq_mul, div_eq_mul_inv]
      rw [e1, e2, Finsupp.smul_single, e3, sub_add_cancel, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem th_equiv (γ : Γ) (p : I × Γ) : th n j0 (sm γ p) = (th n j0 p).mapDomain (sm γ) := by
  rw [th, th, Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  rfl

theorem sum_th (z : I × Γ →₀ ℂ) :
    Finsupp.linearCombination ℂ (fun _ => (1 : ℂ)) (Finsupp.linearCombination ℂ (th n j0) z) =
      Finsupp.linearCombination ℂ (fun p : I × Γ => (n p.1 : ℂ)) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single p c =>
    simp [th, Finsupp.linearCombination_single]
    ring

theorem aug_eq (z : I × Γ →₀ ℂ) :
    Finsupp.linearCombination ℂ (cst fun p : I × Γ => Finsupp.single () (n p.1)) z =
      Finsupp.single () (Finsupp.linearCombination ℂ (fun p : I × Γ => (n p.1 : ℂ)) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, Finsupp.single_add]
  | single p c =>
    simp [cst, Finsupp.linearCombination_single, Finsupp.mapRange_single, Finsupp.smul_single]

end theta
end ArtinGaloisProofs.IntegralCellResolution
