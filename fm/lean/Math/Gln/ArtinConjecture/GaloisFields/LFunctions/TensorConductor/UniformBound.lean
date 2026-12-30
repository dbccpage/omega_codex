import Gln.ArtinConjecture.GaloisFields.LFunctions.TensorConductor.RamificationFiniteness
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace ArtinGaloisProofs.TensorProductConductor

lemma mono_eq {x : LF} (b c : ℂ) (f g : ℤ) (hc : c ≠ 0)
    (h : ∀ s : ℂ, b * (x.q : ℂ) ^ (-((f : ℂ) * s)) = c * (x.q : ℂ) ^ (-((g : ℂ) * s))) : f = g := by
  have hq := q_gt_one x
  have h0 := h 0
  simp only [mul_zero, neg_zero, Complex.cpow_zero, mul_one] at h0
  have h1 := h 1
  rw [h0] at h1
  have h2 := mul_left_cancel₀ hc h1
  have e : ∀ k : ℤ, (x.q : ℂ) ^ (-((k : ℂ) * 1)) = (((x.q : ℝ) ^ (-k) : ℝ) : ℂ) := fun k => by
    rw [mul_one, ← Int.cast_neg, Complex.cpow_intCast]
    push_cast
    rfl
  rw [e, e] at h2
  have h3 : (x.q : ℝ) ^ (-f) = (x.q : ℝ) ^ (-g) := by exact_mod_cast h2
  exact neg_inj.1 (zpow_right_injective₀ (by linarith) hq.ne' h3)

lemma cond_eq {x : LF} {n : ℕ} {V : WD x n} {f : ℕ} (h : WeilDeligneDictionary.IsCond V f) : WeilDeligneDictionary.cond V = f := by
  unfold WeilDeligneDictionary.cond
  have hs : {f' | WeilDeligneDictionary.IsCond V f'} = {f} := by
    ext f'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h'
      obtain ⟨L, hL⟩ := h.1
      have e1 := h.2 L hL
      have e2 := h'.2 L hL
      rw [e1] at e2
      exact_mod_cast e2.symm
    · rintro rfl
      exact h
  rw [hs, csInf_singleton]

def HasConductorLe (ε : EpsilonFactorFunction) {x : LF} (D : Ms x) {n : ℕ} (V : WD x n) (c : ℕ) : Prop := ∀ Φ : x.W, LocalCorrespondence.LF.deg Φ = -1 →
  ∃ (b : ℂ) (f : ℤ), |f| ≤ c ∧ ∀ s, V.eps ε Φ D.ψ s = b * (x.q : ℂ) ^ (-(f * s))

theorem core {a : ArtinMapFamily} {ε : EpsilonFactorFunction} (ha : IsArt a) (hC : WeilDeligneDictionary.Conductor ε) (hLev : WeilDeligneDictionary.LevelEx) (x : LF) (D : Ms x)
    (n m c : ℕ) (V : WD x n) : ∃ c' : ℕ, ∀ (k l : ℕ) (W : WD x k) (U : WD x l), k ≤ m → HasConductorLe ε D W c →
      V.IsTensorProductWD W U → HasConductorLe ε D U c' := by
  refine ⟨n * m * (WeilDeligneDictionary.cond V + c + m * (WeilDeligneDictionary.level D.ψ).natAbs) + n * m + n * m * (WeilDeligneDictionary.level D.ψ).natAbs, ?_⟩
  intro k l W U hk hW hT Φ hΦ
  obtain ⟨d, hd⟩ := hLev x D
  have hlev : WeilDeligneDictionary.level D.ψ = d := hd.csSup_eq
  rw [hlev]
  obtain ⟨fV, cV, hfV, -, -⟩ := hC x D n V Φ d hΦ hd
  obtain ⟨fW, cW, hfW, hcW, hepsW⟩ := hC x D k W Φ d hΦ hd
  obtain ⟨fU, cU, hfU, hcU, hepsU⟩ := hC x D l U Φ d hΦ hd
  obtain ⟨bW, f'W, hf'W, hW'⟩ := hW Φ hΦ
  have e1 : f'W = fW + k * d := mono_eq bW cW f'W (fW + k * d) hcW fun s => by
    rw [← hW' s, hepsW s]
    push_cast
    rfl
  obtain ⟨LV, hLV⟩ := hfV.1
  obtain ⟨LW, hLW⟩ := hfW.1
  obtain ⟨hV', hW''⟩ := through_sup hLV hLW
  have : FiniteDimensional x.K ↥(LV ⊔ LW) := hV'.1
  obtain ⟨N, hN⟩ := ramFin_ex ha Φ hΦ (LV ⊔ LW)
  have hb := artinCond_tensor_le hT hk hV' hW'' hN
  rw [hfV.2 _ hV', hfW.2 _ hW'', hfU.2 _ (through_tensor hT hV' hW'')] at hb
  have hbz : (fU : ℤ) ≤ n * m * (fV + fW) + n * m := by exact_mod_cast hb
  rw [cond_eq hfV]
  refine ⟨cU, fU + l * d, ?_, fun s => by rw [hepsU s]; push_cast; rfl⟩
  have hl : l = n * k := hT.1
  have hd0 : ((d.natAbs : ℕ) : ℤ) = |d| := Int.natCast_natAbs d
  have hkm : (k : ℤ) ≤ m := by exact_mod_cast hk
  have hlm : (l : ℤ) ≤ n * m := by
    rw [hl]; push_cast
    exact mul_le_mul_of_nonneg_left hkm (by positivity)
  have habs0 : (0 : ℤ) ≤ |d| := abs_nonneg d
  have h1 : -(k * d : ℤ) ≤ k * |d| := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_abs d) (by positivity)
  have h2 : (k : ℤ) * |d| ≤ m * |d| := mul_le_mul_of_nonneg_right hkm habs0
  have h3 : f'W ≤ c := (le_abs_self f'W).trans hf'W
  have hfW' : (fW : ℤ) ≤ c + m * |d| := by linarith
  have h4 : (n * m : ℤ) * (fV + fW) ≤ n * m * (fV + (c + m * |d|)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h5 : |(l : ℤ) * d| ≤ n * m * |d| := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right hlm habs0
  have h6 : |(fU : ℤ) + l * d| ≤ fU + n * m * |d| := by
    have := abs_add_le (fU : ℤ) (l * d)
    rw [Nat.abs_cast] at this
    linarith
  push_cast
  linarith

end ArtinGaloisProofs.TensorProductConductor
