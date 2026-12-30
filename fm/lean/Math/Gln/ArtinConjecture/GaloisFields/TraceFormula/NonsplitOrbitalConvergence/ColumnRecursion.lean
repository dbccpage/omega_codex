import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitalConvergence.Triangularity
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.InertOrbitalIntegrability
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.a5y_conv (eN val_eN_inl val_eN_inr submatrix_sX_eq_fromBlocks₂ bar_mul bar_up)
open ArtinGaloisProofs.InertUnramifiedVector (σσ σe σδ two_δ_ne)
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r j : ℕ}

def lowerBlockColumn (hrj : r ≤ j) (t : Fin (n - j - 1)) : Fin (n - r) := ⟨j + 1 - r + t.val, by have := t.isLt; omega⟩

def recoverColumnStep (h : r ≤ n) (hrj : r ≤ j) (h2 : 2 * r < n) (Tm : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) Q.x.K) (zq : Fin r × Fin (n - j - 1) → Q.x.K) :
    Fin r × Fin (n - j - 1) → Q.x.K := fun p =>
  if hb : (lowerBlockColumn hrj p.2).val < n - 2 * r then
    Q.σ ((Tm.toBlocks₂₂ ⟨n - 2 * r + p.1.val, by have := p.1.isLt; omega⟩ (lowerBlockColumn hrj p.2) -
      ∑ c ∈ Finset.Ioi p.1, Tm.toBlocks₂₁ ⟨n - 2 * r + p.1.val, by have := p.1.isLt; omega⟩ c *
        Q.σ (OrbitalUnipotentUpperRightBlock Q h zq c (lowerBlockColumn hrj p.2))) / (2 * Q.δv))
  else
    ((if p.1 = ⟨(lowerBlockColumn hrj p.2).val - (n - 2 * r), by have := (lowerBlockColumn hrj p.2).isLt; omega⟩ then 1 else 0) -
      Tm.toBlocks₁₁ p.1 ⟨(lowerBlockColumn hrj p.2).val - (n - 2 * r), by have := (lowerBlockColumn hrj p.2).isLt; omega⟩ -
      ∑ b ∈ Finset.Iio (lowerBlockColumn hrj p.2), OrbitalUnipotentUpperRightBlock Q h zq p.1 b *
        Tm.toBlocks₂₁ b ⟨(lowerBlockColumn hrj p.2).val - (n - 2 * r), by have := (lowerBlockColumn hrj p.2).isLt; omega⟩) / (2 * Q.δv)

variable (h : r ≤ n) (hrj : r ≤ j) (h2 : 2 * r < n)

def rkZ (p : Fin r × Fin (n - j - 1)) : ℕ :=
  if j + 1 - r + p.2.val < n - 2 * r then r - p.1.val else r + 1 + (j + 1 - r + p.2.val)

theorem orbitalUnipotentUpperRightBlock_lowerBlockColumn (z : Fin r × Fin (n - j - 1) → Q.x.K) (i : Fin r) (t : Fin (n - j - 1)) :
    OrbitalUnipotentUpperRightBlock Q h z i (lowerBlockColumn hrj t) = z (i, t) := by
  rw [orbitalUnipotentUpperRightBlock_apply, dif_pos (by simp [lowerBlockColumn]; omega)]
  congr 2; ext; simp [lowerBlockColumn]; omega

theorem orbitalUnipotentUpperRightBlock_eq_zero_of_lt (z : Fin r × Fin (n - j - 1) → Q.x.K) (i : Fin r) (b : Fin (n - r)) (hb : b.val < j + 1 - r) :
    OrbitalUnipotentUpperRightBlock Q h z i b = 0 := by
  rw [orbitalUnipotentUpperRightBlock_apply, dif_neg (by omega)]

theorem orbitalUnipotentUpperRightBlock_apply_of_le (z : Fin r × Fin (n - j - 1) → Q.x.K) (i : Fin r) (b : Fin (n - r)) (hb : j + 1 - r ≤ b.val) :
    OrbitalUnipotentUpperRightBlock Q h z i b = z (i, ⟨b.val - (j + 1 - r), by have := b.isLt; omega⟩) := by
  rw [orbitalUnipotentUpperRightBlock_apply, dif_pos (by omega)]
  congr 2; ext; simp; omega

theorem sum_split_low {m : ℕ} (f : Fin m → Q.x.K) (i : Fin m) (hf : ∀ c, c < i → f c = 0) :
    ∑ c, f c = f i + ∑ c ∈ Finset.Ioi i, f c := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.Ici i)) (fun c _ hc => hf c (by simpa using hc)),
    Finset.Ici_eq_cons_Ioi, Finset.sum_cons]

theorem sum_split_high {m : ℕ} (f : Fin m → Q.x.K) (i : Fin m) (hf : ∀ c, i < c → f c = 0) :
    ∑ c, f c = ∑ c ∈ Finset.Iio i, f c + f i := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.Iic i)) (fun c _ hc => hf c (by simpa using hc)),
    Finset.Iic_eq_cons_Iio, Finset.sum_cons, add_comm]

include h2 in
theorem recoverColumnStep_eq (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (z zq : Fin r × Fin (n - j - 1) → Q.x.K) (p : Fin r × Fin (n - j - 1))
    (hq : ∀ p', rkZ (r := r) (j := j) (n := n) p' < rkZ p → zq p' = z p') :
    recoverColumnStep Q h hrj h2 (OrbitalReindexedPoint Q h X yd yk z) zq p = z p := by
  obtain ⟨i, t⟩ := p
  have h2δ := two_δ_ne Q
  unfold recoverColumnStep
  by_cases hb : (lowerBlockColumn hrj t).val < n - 2 * r
  · rw [dif_pos hb]
    have hbv : (lowerBlockColumn hrj t).val = j + 1 - r + t.val := rfl
    set a : Fin (n - r) := ⟨n - 2 * r + i.val, by have := i.isLt; omega⟩ with ha
    have hR := R_tri Q h hrj X yd yk z _ a rfl (lowerBlockColumn hrj t) (by rw [Fin.le_def]; simp [ha]; omega)
    rw [if_neg (fun e => by rw [Fin.ext_iff] at e; simp [ha] at e; omega)] at hR
    simp only [Rb, Matrix.sub_apply, Matrix.mul_apply] at hR
    rw [sum_split_low Q _ i (fun c hc => by
      rw [D_low Q h hrj h2 X yd yk z _ a rfl (by simp [ha]; omega) c (by left; simp [ha]; have := Fin.lt_def.1 hc; omega),
        zero_mul])] at hR
    rw [D_diag Q h hrj h2 X yd yk z i (by omega)] at hR
    have hs : ∑ c ∈ Finset.Ioi i, (OrbitalReindexedPoint Q h X yd yk z).toBlocks₂₁ a c * Q.σ (OrbitalUnipotentUpperRightBlock Q h zq c (lowerBlockColumn hrj t)) =
        ∑ c ∈ Finset.Ioi i, (OrbitalReindexedPoint Q h X yd yk z).toBlocks₂₁ a c * Q.entrywiseConjugate (OrbitalUnipotentUpperRightBlock Q h z) c (lowerBlockColumn hrj t) := by
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [Finset.mem_Ioi] at hc
      rw [orbitalUnipotentUpperRightBlock_lowerBlockColumn]
      show _ = _ * Q.σ (OrbitalUnipotentUpperRightBlock Q h z c (lowerBlockColumn hrj t))
      rw [orbitalUnipotentUpperRightBlock_lowerBlockColumn, hq (c, t) (by unfold rkZ; dsimp only; rw [if_pos (by omega), if_pos (by omega)]; have := Fin.lt_def.1 hc; omega)]
    rw [hs]
    have e : (OrbitalReindexedPoint Q h X yd yk z).toBlocks₂₂ a (lowerBlockColumn hrj t) -
        ∑ c ∈ Finset.Ioi i, (OrbitalReindexedPoint Q h X yd yk z).toBlocks₂₁ a c * Q.entrywiseConjugate (OrbitalUnipotentUpperRightBlock Q h z) c (lowerBlockColumn hrj t) =
        2 * Q.δv * Q.σ (z (i, t)) := by
      have : Q.entrywiseConjugate (OrbitalUnipotentUpperRightBlock Q h z) i (lowerBlockColumn hrj t) = Q.σ (z (i, t)) := by
        show Q.σ _ = _; rw [orbitalUnipotentUpperRightBlock_lowerBlockColumn]
      rw [this] at hR
      linear_combination hR
    rw [e, mul_div_cancel_left₀ _ h2δ, σσ]
  · rw [dif_neg hb]
    have hbv : (lowerBlockColumn hrj t).val = j + 1 - r + t.val := rfl
    set c : Fin r := ⟨(lowerBlockColumn hrj t).val - (n - 2 * r), by have := (lowerBlockColumn hrj t).isLt; omega⟩ with hc
    have e1 := e1_apply Q h hrj X yd yk z i c
    rw [sum_split_high Q _ (lowerBlockColumn hrj t) (fun b hb' => by
      rw [D_low Q h hrj h2 X yd yk z _ b rfl (by have := Fin.lt_def.1 hb'; omega) c
        (by left; simp [hc]; have := Fin.lt_def.1 hb'; omega), mul_zero])] at e1
    have hd : (OrbitalReindexedPoint Q h X yd yk z).toBlocks₂₁ (lowerBlockColumn hrj t) c = 2 * Q.δv := by
      rw [← D_diag Q h hrj h2 X yd yk z c (by simp [hc]; omega)]
      congr 1; ext; simp [hc]; omega
    rw [hd, orbitalUnipotentUpperRightBlock_lowerBlockColumn] at e1
    have hs : ∑ b ∈ Finset.Iio (lowerBlockColumn hrj t), OrbitalUnipotentUpperRightBlock Q h zq i b * (OrbitalReindexedPoint Q h X yd yk z).toBlocks₂₁ b c =
        ∑ b ∈ Finset.Iio (lowerBlockColumn hrj t), OrbitalUnipotentUpperRightBlock Q h z i b * (OrbitalReindexedPoint Q h X yd yk z).toBlocks₂₁ b c := by
      refine Finset.sum_congr rfl fun b hb' => ?_
      rw [Finset.mem_Iio] at hb'
      by_cases hb0 : j + 1 - r ≤ b.val
      · rw [orbitalUnipotentUpperRightBlock_apply_of_le (Q := Q) (h := h) (hrj := hrj) (z := zq) (i := i) (b := b) (hb := hb0),
          orbitalUnipotentUpperRightBlock_apply_of_le (Q := Q) (h := h) (hrj := hrj) (z := z) (i := i) (b := b) (hb := hb0), hq]
        unfold rkZ
        have := Fin.lt_def.1 hb'
        dsimp only
        split_ifs <;> omega
      · rw [orbitalUnipotentUpperRightBlock_eq_zero_of_lt (Q := Q) (h := h) (z := zq) (i := i) (b := b) (hb := by omega),
          orbitalUnipotentUpperRightBlock_eq_zero_of_lt (Q := Q) (h := h) (z := z) (i := i) (b := b) (hb := by omega)]
    rw [hs, div_eq_iff h2δ]
    linear_combination -e1

end ArtinGaloisProofs.InertOrbitalIntegrability
