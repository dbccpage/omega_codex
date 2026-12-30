import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.ShellFunction
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnipotentUnfolding.BlockIntegrals
import Gln.ArtinConjecture.GaloisFields.LFunctions.ElementaryZetaIntegral.AveragingOverUnits
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.UnipotentIntegralSwap
variable {x : LF} {n : ℕ}
open ArtinGalois.ShellFunctionIntegrals

theorem unipotentGL_unitriangular (v : UnipotentIndex n → x.K) : SymplecticTransfer.UniT (unipotentGL₂ v) := by
  intro i j hij
  rw [val_unipotentGL]
  by_cases h : i = j
  · subst h; simp [unip]
  · have h2 : ¬ i < j := not_lt.2 hij
    simp [unip, h, h2, one_apply]

theorem unip_of_mat (M : Matrix (Fin n) (Fin n) x.K) (h1 : ∀ i, M i i = 1) (h0 : ∀ i j, j < i → M i j = 0) :
    M = unip (fun p => M p.1.1 p.1.2) := by
  refine Matrix.ext fun i j => ?_
  simp only [unip, of_apply]
  by_cases hij : i = j
  · subst hij; simp [h1]
  · rw [if_neg hij]
    by_cases hl : i < j
    · rw [dif_pos hl]
    · rw [dif_neg hl]; exact h0 i j (lt_of_le_of_ne (not_lt.1 hl) (Ne.symm hij))

theorem eq_unipotent_of_unitriangular (g : x.G n) (h : SymplecticTransfer.UniT g) : g.val = unip (fun p => g.val p.1.1 p.1.2) :=
  unip_of_mat _ (fun i => by simpa using h i i le_rfl)
    (fun i j hji => by simpa [one_apply, (ne_of_lt hji).symm] using h i j hji.le)

theorem unipotentGL_mul (v w : UnipotentIndex n → x.K) : ∃ u, unipotentGL₂ v * unipotentGL₂ w = unipotentGL₂ u :=
  ⟨_, Units.ext (by rw [val_unipotentGL]; exact eq_unipotent_of_unitriangular _ ((unipotentGL_unitriangular v).mul (unipotentGL_unitriangular w)))⟩

theorem unipotentGL_inv (v : UnipotentIndex n → x.K) : ∃ u, (unipotentGL₂ v)⁻¹ = unipotentGL₂ u :=
  ⟨_, Units.ext (by rw [val_unipotentGL]; exact eq_unipotent_of_unitriangular _ (unipotentGL_unitriangular v).inv)⟩

def sup (M : Matrix (Fin n) (Fin n) x.K) : x.K := ∑ i, ∑ j, if i.val + 1 = j.val then M i j else 0

theorem unipotentCharacter_eq (D : Ms x) (v : UnipotentIndex n → x.K) : psiN D v = (D.ψ (sup (unip v)) : ℂ) := rfl

theorem unip_lt (v : UnipotentIndex n → x.K) (i j : Fin n) (h : j < i) : unip v i j = 0 := by
  simp [unip, (ne_of_lt h).symm, not_lt.2 h.le]

theorem unipotent_diag_entry (v : UnipotentIndex n → x.K) (i : Fin n) : unip v i i = 1 := by simp [unip]

theorem sup_mul (v w : UnipotentIndex n → x.K) : sup (unip v * unip w) = sup (unip v) + sup (unip w) := by
  unfold sup
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · rw [mul_apply]
    have hne : i ≠ j := fun h => by subst h; omega
    have : ∀ k, unip v i k * unip w k j = (if k = i then unip w k j else 0) + (if k = j then unip v i k else 0) := by
      intro k
      by_cases hki : k = i
      · subst hki; simp [unipotent_diag_entry, hne]
      · by_cases hkj : k = j
        · subst hkj; simp [unipotent_diag_entry, hki]
        · rw [if_neg hki, if_neg hkj, add_zero]
          rcases lt_or_gt_of_ne hki with hk | hk
          · rw [unip_lt v i k hk, zero_mul]
          · have : j < k := by
              rw [Fin.lt_def] at hk ⊢
              have := Fin.val_ne_of_ne hkj
              omega
            rw [unip_lt w k j this, mul_zero]
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp [add_comm]
  · simp

theorem unipotentCharacter_mul₅ (D : Ms x) {u v w : UnipotentIndex n → x.K} (h : unipotentGL₂ v * unipotentGL₂ w = unipotentGL₂ u) :
    psiN D u = psiN D v * psiN D w := by
  have e : unip u = unip v * unip w := by
    rw [← val_unipotentGL, ← h]; rfl
  rw [unipotentCharacter_eq, unipotentCharacter_eq, unipotentCharacter_eq, e, sup_mul, AddChar.map_add_eq_mul]
  simp

theorem ev_val (W : x.G n → ℂ) (g : x.G n) : ev W g.val = W g := by
  have h : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  rw [ev, dif_pos h]; congr 1; exact Units.ext rfl

theorem ev_left (D : Ms x) {W : x.G n → ℂ} (hW : ∀ v g, W (unipotentGL₂ v * g) = psiN D v * W g)
    (v : UnipotentIndex n → x.K) (M : Matrix (Fin n) (Fin n) x.K) : ev W (unip v * M) = psiN D v * ev W M := by
  by_cases h : M.det = 0
  · have h' : (unip v * M).det = 0 := by rw [det_mul, h, mul_zero]
    simp [ev, h, h']
  · have h' : (unip v * M).det ≠ 0 := by rw [det_mul, det_unip, one_mul]; exact h
    rw [ev, ev, dif_pos h', dif_pos h, ← hW]
    congr 1; exact Units.ext rfl

theorem phi_left {D : Ms x} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x n} (hΦ : IsElementaryFunction D f m Φ) (v : UnipotentIndex n → x.K)
    (g : x.G n) : Φ (unip v * g.val) = (psiN D v)⁻¹ * Φ g.val := by
  by_cases h0 : Φ g.val = 0
  · rw [h0, mul_zero]
    by_contra h1
    have h1' : Φ (unipotentGL₂ v * g).val ≠ 0 := h1
    obtain ⟨w, τ, j, hτ, hj, e⟩ := hΦ.2.2.2.2 _ h1'
    obtain ⟨u, hu⟩ := unipotentGL_inv v
    obtain ⟨u2, hu2⟩ := unipotentGL_mul u w
    have eg : g.val = unip u2 * dg τ * j := by
      have : g = (unipotentGL₂ v)⁻¹ * (unipotentGL₂ v * g) := by group
      rw [this, Units.val_mul, e, hu, ← val_unipotentGL, ← val_unipotentGL, ← mul_assoc, ← mul_assoc, ← Units.val_mul, hu2]
    have hf : f τ ≠ 0 := by
      intro hf; apply h1'; rw [e, hΦ.2.2.2.1 w τ j hτ hj, hf, mul_zero]
    refine (show Φ g.val ≠ 0 from ?_) h0
    rw [eg, hΦ.2.2.2.1 u2 τ j hτ hj]
    exact mul_ne_zero (inv_ne_zero (ArtinGaloisProofs.ElementaryZetaIntegral.psiN_ne_zero D u2)) hf
  · obtain ⟨w, τ, j, hτ, hj, e⟩ := hΦ.2.2.2.2 _ h0
    obtain ⟨u, hu⟩ := unipotentGL_mul v w
    have e2 : unip v * g.val = unip u * dg τ * j := by
      rw [e, ← val_unipotentGL, ← val_unipotentGL, ← mul_assoc, ← mul_assoc, ← Units.val_mul, hu]; rfl
    rw [e2, e, hΦ.2.2.2.1 u τ j hτ hj, hΦ.2.2.2.1 w τ j hτ hj, unipotentCharacter_mul₅ D hu, mul_inv]
    ring

end ArtinGaloisProofs.UnipotentIntegralSwap
