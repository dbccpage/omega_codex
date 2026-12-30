import Gln.ArtinConjecture.GaloisFields.LFunctions.ElementaryZetaIntegral.Support
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.FourierInversion
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ElementaryZetaIntegral
variable {x : LF} {n : ℕ}
open ArtinGaloisProofs.GodementJacquetBox (dgG dgH firstDiagonalHom_apply)

def v12 (a : x.K) : UnipotentIndex n → x.K := fun p => if p.1.1.val = 0 ∧ p.1.2.val = 1 then a else 0

theorem elementaryMatrixOneTwo_eq (a : x.K) : elementaryMatrixOneTwo (n := n) a = unip (v12 a) := by
  ext i j
  simp only [elementaryMatrixOneTwo, unip, v12, of_apply]
  split_ifs with h1 h2 h3 h4 <;> first | rfl | (exfalso; omega) | skip

theorem unipotentCharacter_oneTwo (D : Ms x) (hn : 2 ≤ n) (a : x.K) : psiN D (v12 (n := n) a) = (D.ψ a : ℂ) := by
  unfold psiN
  congr 2
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
  · rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin n)]
    · simp [unip, v12]
    · intro b _ hb
      rw [if_neg]; intro h; apply hb; ext; simp at h ⊢; omega
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · have hbj : b ≠ j := by intro e; rw [e] at h; omega
      have hlt : b < j := by rw [Fin.lt_def]; omega
      simp only [unip, v12, of_apply, if_neg hbj, dif_pos hlt]
      rw [if_neg]; intro h'; apply hb; ext; simp; omega
    · rfl
  · simp

theorem firstDiagonalGL_mul_elementaryMatrixOneTwo (hn : 2 ≤ n) (w : x.Kˣ) (y : x.K) :
    (dgG n w).val * elementaryMatrixOneTwo y = unip (v12 ((w : x.K) * y)) * (dgG n w).val := by
  have hd0 : ∀ i : Fin n, (if i.val = 0 then (w : x.K) else 1) ≠ 0 := fun i => by split_ifs <;> simp
  rw [elementaryMatrixOneTwo_eq]
  show diagonal _ * _ = _ * diagonal _
  rw [diag_unip _ hd0]
  congr 2
  funext p
  simp only [v12]
  split_ifs with h1 h2 h3 <;> first | simp_all | skip

theorem fourier1 (D : Ms x) {f : x.K → ℂ} (h1 : IsLocallyConstant f) (h2 : HasCompactSupport f) (w : x.K) :
    ∫ y, (∫ t, f t * (D.ψ (-(t * y)) : ℂ) ∂D.dx) * (D.ψ (w * y) : ℂ) ∂D.dx = f w := by
  have := D.haar
  set η : (Fin 1 → x.K) → ℂ := f ∘ (Homeomorph.funUnique (Fin 1) x.K) with hη
  have hη1 : IsLocallyConstant η := h1.comp_continuous (Homeomorph.funUnique (Fin 1) x.K).continuous
  have hη2 : HasCompactSupport η := h2.comp_homeomorph _
  have inv := ArtinGaloisProofs.WhittakerUnipotentIntegral₂.inversion D hη1 hη2 (fun _ => w)
  have mp := (measurePreserving_funUnique D.dx (Fin 1)).symm
  have step : ∫ y, (∫ t, f t * (D.ψ (-(t * y)) : ℂ) ∂D.dx) * (D.ψ (w * y) : ℂ) ∂D.dx =
      ∫ z, (∫ v, η v * (D.ψ (-∑ i, v i * z i) : ℂ) ∂(Measure.pi fun _ => D.dx)) *
        (D.ψ ((fun _ => w) ⬝ᵥ z) : ℂ) ∂(Measure.pi fun _ => D.dx) := by
    rw [← mp.integral_comp']
    congr 1
    funext y
    congr 1
    · rw [← mp.integral_comp']
      congr 1
      funext t
      simp [η]
    · simp [dotProduct]
  rw [step]
  exact inv

theorem Vf_diagonal_eq_mul {σ : Irr x n} {D : Ms x} {W : x.G n → ℂ} {f : x.K → ℂ} (hn : 2 ≤ n) (hW : W ∈ σ.Wh D.ψ)
    (h1 : IsLocallyConstant f) (h2 : HasCompactSupport f) (w : x.Kˣ) :
    FourierSmoothedWhittaker D f W (dgG n w) = f w * W (dgG n w) := by
  unfold FourierSmoothedWhittaker
  have e : ∀ y, ev W ((dgG n w).val * elementaryMatrixOneTwo y) = (D.ψ ((w : x.K) * y) : ℂ) * W (dgG n w) := by
    intro y
    rw [firstDiagonalGL_mul_elementaryMatrixOneTwo hn, ← val_unipotentGL, ← Units.val_mul, ArtinGaloisProofs.GodementJacquetCases.ev_val, whittaker_unipotent_mul₈ hW, unipotentCharacter_oneTwo D hn]
  simp only [e]
  have e2 : (fun y => (∫ t, f t * (D.ψ (-(t * y)) : ℂ) ∂D.dx) * ((D.ψ ((w : x.K) * y) : ℂ) * W (dgG n w))) =
      fun y => ((∫ t, f t * (D.ψ (-(t * y)) : ℂ) ∂D.dx) * (D.ψ ((w : x.K) * y) : ℂ)) * W (dgG n w) := by
    funext y; ring
  rw [e2, integral_mul_const, fourier1 D h1 h2]

end ArtinGaloisProofs.ElementaryZetaIntegral
