import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedConductorFiniteness.ProjectionFormula
set_option autoImplicit false
set_option maxHeartbeats 400000
open LocalCorrespondence (WD)
noncomputable section
namespace ArtinGaloisProofs.BoundedConductorFiniteness₂
open ArtinGalois.EL

theorem q_pow (hLLC : LocalCorrespondence.LLC) {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) : ∃ f : ℕ, 0 < f ∧ y.q = x.q ^ f := by
  obtain ⟨Φ, hΦ⟩ := (hLLC.2.1.1 y).2.2
  have h := ArtinGaloisProofs.InducedConductorBound.nrm_im e (ArtinGaloisProofs.WeilGroupInducedCharacters.im_iota hLLC e Φ) 1
  set k := LocalCorrespondence.LF.deg (ArtinGaloisProofs.WeilGroupInducedCharacters.iota hLLC e Φ)
  unfold LocalCorrespondence.LF.nrm at h
  rw [hΦ, mul_one, mul_one] at h
  rw [show ((-1 : ℤ) : ℂ) = ((-1 : ℤ) : ℂ) from rfl, Complex.cpow_intCast, Complex.cpow_intCast] at h
  have h' : ((x.q : ℝ) ^ k : ℝ) = (y.q : ℝ) ^ (-1 : ℤ) := by
    apply Complex.ofReal_injective; push_cast; exact h
  have hx : (1 : ℝ) < x.q := by exact_mod_cast q_gt_one x
  have hy : (1 : ℝ) < y.q := by exact_mod_cast q_gt_one y
  have hk : k < 0 := by
    by_contra hk
    push Not at hk
    have h1 : (1 : ℝ) ≤ (x.q : ℝ) ^ k := one_le_zpow₀ hx.le hk
    have h2 : (y.q : ℝ) ^ (-1 : ℤ) < 1 := by
      rw [zpow_neg_one]; exact inv_lt_one_of_one_lt₀ hy
    linarith
  refine ⟨(-k).toNat, by omega, ?_⟩
  have h3 : (y.q : ℝ) = (x.q : ℝ) ^ (-k) := by
    rw [zpow_neg, h', zpow_neg_one, inv_inv]
  have h4 : (x.q : ℝ) ^ (-k) = (x.q : ℝ) ^ ((-k).toNat) := by
    rw [← zpow_natCast]; congr 1; omega
  rw [h4] at h3
  exact_mod_cast h3

theorem E_pow {x y : LocalCorrespondence.LF} {f : ℕ} (h : y.q = x.q ^ f) (g : ℤ) (s : ℂ) : E y g s = E x (f * g) s := by
  unfold E
  rw [h]
  push_cast
  have hl : (Complex.log (x.q : ℂ)).im = 0 := by
    rw [show (x.q : ℂ) = ((x.q : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_log (by positivity)]
    exact Complex.ofReal_im _
  rw [← Complex.cpow_natCast, ← Complex.cpow_mul]
  · congr 1; ring
  · simp only [Complex.mul_im, hl, Complex.natCast_im, zero_mul, mul_zero, add_zero]; linarith [Real.pi_pos]
  · simp only [Complex.mul_im, hl, Complex.natCast_im, zero_mul, mul_zero, add_zero]; linarith [Real.pi_pos]

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem G_ind (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) {f : ℕ} (hf : y.q = x.q ^ f)
    (D : LocalCorrespondence.Ms x) (D' : LocalCorrespondence.Ms y) (hD : ∀ b, D'.ψ b = D.ψ (e.tr b)) {m n : ℕ} (V V' : WD y m) (U U' : WD x n)
    (hU : WD.IsInd (fun _ : Unit => e) (fun _ => V) U) (hU' : WD.IsInd (fun _ : Unit => e) (fun _ => V') U')
    {gU gU' gV gV' : ℤ} (h1 : HasEpsilonExponent₃ ε x D U.tr gU) (h2 : HasEpsilonExponent₃ ε x D U'.tr gU') (h3 : HasEpsilonExponent₃ ε y D' V.tr gV)
    (h4 : HasEpsilonExponent₃ ε y D' V'.tr gV') : gU + f * gV' = gU' + f * gV := by
  obtain ⟨b1, hb1, e1⟩ := h1
  obtain ⟨b2, -, e2⟩ := h2
  obtain ⟨b3, -, e3⟩ := h3
  obtain ⟨b4, hb4, e4⟩ := h4
  have key := E_uniq x (K := b1 * b4) (K' := b2 * b3) (g := gU + f * gV') (g' := gU' + f * gV) (mul_ne_zero hb1 hb4)
    fun s => by
      have := hL.2.1.ind x y e D D' m n (LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ V s) (LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ V' s) (LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ U s)
        (LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ U' s) hD (ArtinGaloisProofs.InducedConductorBound.ind_tw e V U s hU) (ArtinGaloisProofs.InducedConductorBound.ind_tw e V' U' s hU')
      simp only [LocalCorrespondence.LocalFieldBasicFacts.tr_tw] at this
      rw [e1, e2, e3, e4, E_pow hf, E_pow hf] at this
      rw [E_add, E_add]
      linear_combination this
  exact key.2

end ArtinGaloisProofs.BoundedConductorFiniteness₂
