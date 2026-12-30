import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerSupport.Support
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WhittakerSupport
variable {x : LF}

def negReversedCons {n : ℕ} (u : Fin (n - 2) × Fin 1 → x.K) (j : Fin (n - 1)) : x.K :=
  if h : j.val = 0 then 0 else -u (⟨n - 2 - j.val, by have := j.isLt; omega⟩, 0)

def w1 (n : ℕ) : Matrix (Fin n) (Fin n) x.K := of fun a b : Fin n => if a.val < 1 then (if a = b then (1 : x.K) else 0) else
  if a.val + b.val + 1 = n + 1 then 1 else 0

def sig {n : ℕ} (b : Fin n) : Fin n := if h : b.val = 0 then b else ⟨n - b.val, by have := b.isLt; omega⟩

theorem mul_w1 {n : ℕ} (M : Matrix (Fin n) (Fin n) x.K) (a b : Fin n) : (M * w1 (x := x) n) a b = M a (sig b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (sig b)]
  · by_cases hb : b.val = 0
    · have hs : sig b = b := by simp [sig, hb]
      rw [hs]; simp only [w1, of_apply]; rw [if_pos (by omega)]; simp
    · have hs : (sig b).val = n - b.val := by simp [sig, hb]
      have h1 : ¬ (sig b).val < 1 := by rw [hs]; have := b.isLt; omega
      have h2 : (sig b).val + b.val + 1 = n + 1 := by rw [hs]; have := b.isLt; omega
      simp only [w1, of_apply]; rw [if_neg h1, if_pos h2, mul_one]
  · intro c _ hc
    by_cases hc1 : c.val < 1
    · have : ¬ c = b := by
        intro e; apply hc; subst e; simp [sig]; omega
      simp only [w1, of_apply]; rw [if_pos hc1, if_neg this, mul_zero]
    · have : ¬ c.val + b.val + 1 = n + 1 := by
        intro e; apply hc; apply Fin.ext
        have hb : b.val ≠ 0 := by have := c.isLt; omega
        simp [sig, hb]; omega
      simp only [w1, of_apply]; rw [if_neg hc1, if_neg this, mul_zero]
  · simp

theorem blk_sig {n : ℕ} (hn : 2 ≤ n) (h : x.G 1) (θ : x.K) (hθ : h.val 0 0 = θ) (u : Fin (n - 2) × Fin 1 → x.K)
    (a b : Fin n) : blk n h u a (sig b) = ShiftMatrixInverse θ (negReversedCons u) b (Fin.rev a) := by
  have hθ' : ∀ i j : Fin 1, h.val i j = θ := fun i j => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact hθ
  rcases Nat.eq_zero_or_pos b.val with hb | hb
  · have hs : sig b = b := by simp [sig, hb]
    rw [hs]
    have hb1 : b.val < 1 := by omega
    simp only [blk, dif_pos hb1, ShiftMatrixInverse, of_apply]
    by_cases ha : a.val < 1
    · rw [dif_pos ha]
      have : ¬ (Fin.rev a).val + 1 < n := by rw [Fin.val_rev]; omega
      rw [dif_neg this, if_pos hb]
      exact hθ' _ _
    · rw [dif_neg ha]
      have hr : (Fin.rev a).val + 1 < n := by rw [Fin.val_rev]; omega
      rw [dif_pos hr, if_neg (by rw [Fin.val_rev]; omega), if_pos hb]
      unfold negReversedCons
      by_cases hj : a.val - 1 < n - 2
      · rw [dif_pos hj, dif_neg (by simp [Fin.val_rev]; omega), neg_neg]
        congr 1
        refine Prod.ext (Fin.ext ?_) (Subsingleton.elim _ _)
        simp [Fin.val_rev]; omega
      · rw [dif_neg hj, dif_pos (by simp [Fin.val_rev]; omega), neg_zero]
  · have hb0 : ¬ b.val = 0 := by omega
    have hs : (sig b).val = n - b.val := by simp [sig, hb0]
    have hs1 : ¬ (sig b).val < 1 := by rw [hs]; have := b.isLt; omega
    simp only [blk, dif_neg hs1, ShiftMatrixInverse, of_apply]
    by_cases hr : (Fin.rev a).val + 1 < n
    · rw [dif_pos hr]
      by_cases e : a.val + b.val = n
      · rw [if_pos (Fin.ext (by rw [hs]; omega)), if_pos (by rw [Fin.val_rev]; omega)]
      · rw [if_neg (fun h' => e (by rw [Fin.ext_iff, hs] at h'; omega)), if_neg (by rw [Fin.val_rev]; omega), if_neg hb0]
    · rw [dif_neg hr, if_neg hb0, if_neg]
      intro h'; rw [Fin.ext_iff, hs] at h'; rw [Fin.val_rev] at hr; omega

def ShiftWeylTranspose {n : ℕ} (θ : x.K) (ρ : Fin (n - 1) → x.K) : Matrix (Fin n) (Fin n) x.K := of fun a b => GmE θ ρ (Fin.rev b) a

theorem key_mul {n : ℕ} (hn : 2 ≤ n) {θ : x.K} (hθ : θ ≠ 0) (ρ : Fin (n - 1) → x.K) (X : Matrix (Fin n) (Fin n) x.K)
    (hX : ∀ a b, X a b = ShiftMatrixInverse θ ρ b (Fin.rev a)) : X * ShiftWeylTranspose θ ρ = 1 := by
  ext a c
  have e := congrFun (congrFun (shiftMatrix_mul_shiftMatrixInverse hn θ hθ ρ) (Fin.rev c)) (Fin.rev a)
  rw [Matrix.mul_apply, Matrix.one_apply] at e
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [hX, ShiftWeylTranspose, of_apply]
  rw [show (∑ b, ShiftMatrixInverse θ ρ b (Fin.rev a) * GmE θ ρ (Fin.rev c) b) = ∑ b, GmE θ ρ (Fin.rev c) b * ShiftMatrixInverse θ ρ b (Fin.rev a) from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _, e]
  simp only [Fin.rev_inj]
  by_cases h : a = c
  · simp [h]
  · simp [h, Ne.symm h]

theorem tilde_inv {n : ℕ} (hn : 2 ≤ n) {θ : x.K} (hθ : θ ≠ 0) (ρ : Fin (n - 1) → x.K) (A : x.G n)
    (hA : ∀ a b, A.val a b = ShiftMatrixInverse θ ρ b (Fin.rev a)) : ((A⁻¹).val)ᵀ.submatrix Fin.rev id = GmE θ ρ := by
  have hAP := key_mul hn hθ ρ A.val hA
  have hinv : (A⁻¹).val = ShiftWeylTranspose θ ρ := by
    calc (A⁻¹).val = (A⁻¹).val * (A.val * ShiftWeylTranspose θ ρ) := by rw [hAP, Matrix.mul_one]
      _ = ShiftWeylTranspose θ ρ := by rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  rw [hinv]
  ext a b
  simp [ShiftWeylTranspose]

theorem ev_wnm_tilde_blk {n : ℕ} (hn : 2 ≤ n) {θ : x.K} (hθ : θ ≠ 0) (h : x.G 1) (hh : h.val 0 0 = θ)
    (u : Fin (n - 2) × Fin 1 → x.K) (F : x.G n → ℂ) :
    ev (partialLongWeylTranslate 1 (tilde F)) (blk n h u) = ev F (GmE θ (negReversedCons u)) := by
  have hX : ∀ a b, (blk n h u * w1 (x := x) n) a b = ShiftMatrixInverse θ (negReversedCons u) b (Fin.rev a) := fun a b => by
    rw [mul_w1, blk_sig hn h θ hh]
  have hMP := key_mul hn hθ (negReversedCons u) _ hX
  have hd : (blk n h u * w1 (x := x) n).det ≠ 0 := by
    intro e; have := congrArg Matrix.det hMP
    rw [Matrix.det_mul, e, zero_mul, Matrix.det_one] at this; exact zero_ne_one this
  have hM : (blk n h u).det ≠ 0 := by
    intro e; apply hd; rw [Matrix.det_mul, e, zero_mul]
  have h1 : ev (partialLongWeylTranslate 1 (tilde F)) (blk n h u) = ev (tilde F) (blk n h u * w1 (x := x) n) := by
    unfold ev; rw [dif_pos hM]; rfl
  rw [h1]
  have h2 : ev (tilde F) (blk n h u * w1 (x := x) n) = tilde F (GeneralLinearGroup.mkOfDetNeZero _ hd) := dif_pos hd
  rw [h2]
  unfold tilde
  rw [tilde_inv hn hθ (negReversedCons u) _ hX]

def shift {n : ℕ} (ρ : Fin (n - 1) → x.K) (y : x.K) : Fin (n - 1) → x.K := fun j => ρ j + if j.val = 0 then y else 0

theorem rh_shift_apply {n : ℕ} (ρ : Fin (n - 1) → x.K) (y : x.K) (b : Fin n) :
    rh (shift ρ y) b = rh ρ b + if b.val = 1 then y else 0 := by
  unfold rh shift
  by_cases hb : b.val = 0
  · rw [dif_pos hb, dif_pos hb, if_neg (by omega), add_zero]
  · rw [dif_neg hb, dif_neg hb]
    by_cases hb1 : b.val = 1
    · rw [if_pos (show b.val - 1 = 0 by omega), if_pos hb1]
    · rw [if_neg (show ¬ b.val - 1 = 0 by omega), if_neg hb1]

theorem shiftMatrix_mul_elementaryMatrixOneTwo {n : ℕ} (hn : 2 ≤ n) (θ : x.K) (ρ : Fin (n - 1) → x.K) (y : x.K) :
    GmE θ ρ * elementaryMatrixOneTwo y = GmE θ (shift ρ y) := by
  ext a b
  rw [ArtinGaloisProofs.ElementaryZetaIntegral.elementaryMatrixOneTwo_split, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply,
    Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
  · have hE : ArtinGaloisProofs.ElementaryZetaIntegral.ElementaryMatrixOneTwo₂ (n := n) y ⟨0, by omega⟩ b = if b.val = 1 then y else 0 := by
      simp only [ArtinGaloisProofs.ElementaryZetaIntegral.ElementaryMatrixOneTwo₂, of_apply]
      by_cases hb1 : b.val = 1
      · simp [hb1]
      · simp [hb1]
    rw [hE]
    by_cases ha : a.val + 1 < n
    · simp only [GmE, of_apply, if_pos ha]
      rw [if_neg (show ¬ ((⟨0, by omega⟩ : Fin n).val = a.val + 1) by simp), zero_mul, add_zero]
    · simp only [GmE, of_apply, if_neg ha]
      rw [rh_shift_apply]
      have h0 : rh ρ (⟨0, by omega⟩ : Fin n) = 1 := by simp [rh]
      rw [h0]
      ring_nf
  · intro c _ hc
    have : ¬ c.val = 0 := fun h' => hc (Fin.ext h')
    simp [ArtinGaloisProofs.ElementaryZetaIntegral.ElementaryMatrixOneTwo₂, this]
  · simp

theorem ev_wnm_tilde_Vf_eq_integral {n : ℕ} (hn : 2 ≤ n) {θ : x.K} (hθ : θ ≠ 0) (h : x.G 1) (hh : h.val 0 0 = θ)
    (u : Fin (n - 2) × Fin 1 → x.K) (D : Ms x) (f : x.K → ℂ) (W : x.G n → ℂ) :
    ev (partialLongWeylTranslate 1 (tilde (FourierSmoothedWhittaker D f W))) (blk n h u) = ∫ y, fc D f y * ev W (CompanionTorusMatrix θ (shift (negReversedCons u) y)) ∂D.dx := by
  rw [ev_wnm_tilde_blk hn hθ h hh]
  have e : ev (FourierSmoothedWhittaker D f W) (GmE θ (negReversedCons u)) = FourierSmoothedWhittaker D f W (supportParameterElement hn hθ (negReversedCons u)) := by
    unfold ev; rw [dif_pos (detGmE hn hθ _)]; rfl
  rw [e]
  unfold FourierSmoothedWhittaker
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [val_gG_eq_GmE]
  rw [shiftMatrix_mul_elementaryMatrixOneTwo hn, ← Gm_eq hn]
  rfl

end ArtinGaloisProofs.WhittakerSupport
