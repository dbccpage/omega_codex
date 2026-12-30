import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.TriangularIntegrals.BlockMatrixEntries

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.TriangularMatrixIdentities
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

lemma DF_eq (hn : r + 1 < n) (G : ℕ → ℕ → 𝕜) (a b : ℕ) (ha : a < n) (hb : b < n) :
    upF r G (pr n a) (pr n b) = if (1 ≤ a ∧ a ≤ r) ∧ (1 ≤ b ∧ b ≤ r) then G (a - 1) (b - 1) else if a = b then 1 else 0 := by
  unfold upF pr
  split_ifs <;> first | rfl | omega

lemma zN_eq_zero_of_le (z : Fin r → 𝕜) (i : ℕ) (h : r ≤ i) : zN z i = 0 := by rw [zN, dif_neg (by omega)]
lemma bN_eq_zero_of_not_le_lt (b : Tri r → 𝕜) (i j : ℕ) (h : ¬ (i ≤ j ∧ j < r)) : bN b i j = 0 := by rw [bN, dif_neg h]

lemma n1 (hn : r + 1 < n) (t : 𝕜) (z : Fin r → 𝕜) (b' : Tri r → 𝕜) (a b : ℕ) (ha : a < n) (hb : b < n) :
    upF (r + 1) (fun a c => bN (jt t z b') c a) a b =
      cjF t (zN z) a 0 * upF r (fun a c => bN b' c a) (pr n 0) (pr n b) + if a = 0 then 0 else upF r (fun a c => bN b' c a) (pr n a) (pr n b) := by
  rw [DF_eq hn _ 0 b (by omega) hb, DF_eq hn _ a b ha hb]
  simp only [upF, bN_jt_eq_ite, cjF]
  by_cases a0 : a = 0
  · subst a0
    by_cases b0 : b = 0
    · subst b0; simp
    · simp [b0, Ne.symm b0]
  · by_cases b0 : b = 0
    · subst b0
      by_cases h : a ≤ r
      · simp [a0, h]
      · have hz := zN_eq_zero_of_le z (a - 1) (by omega)
        simp [a0, h, hz]
    · simp [a0, b0, Ne.symm b0]
      by_cases h : (a ≤ r ∧ b ≤ r)
      · have h' : (1 ≤ a ∧ a ≤ r) ∧ 1 ≤ b ∧ b ≤ r := by omega
        rw [if_pos h, if_pos h']
        by_cases h2 : b ≤ a
        · rw [if_pos ⟨h2, h.1⟩]
        · rw [if_neg (fun hh => h2 hh.1), bN_eq_zero_of_not_le_lt _ _ _ (by omega)]
      · have h' : ¬ ((1 ≤ a ∧ a ≤ r) ∧ 1 ≤ b ∧ b ≤ r) := by omega
        rw [if_neg h, if_neg h']

lemma n2a (hn : r + 1 < n) (t : 𝕜) (Y : ℕ → 𝕜) (G : ℕ → ℕ → 𝕜) (k b : ℕ) (hk : k < n) (hb : b < n) :
    ujF r t Y 0 k * upF r G (pr n k) (pr n b) = ujF r t Y 0 k * if k = b then 1 else 0 := by
  rw [DF_eq hn _ k b hk hb]
  simp only [ujF, ↓reduceIte]
  by_cases h : (1 ≤ k ∧ k ≤ r) ∧ (1 ≤ b ∧ b ≤ r)
  · rw [if_neg (by omega), if_neg (by omega), zero_mul, zero_mul]
  · rw [if_neg h]

lemma n2b (hn : r + 1 < n) (G : ℕ → ℕ → 𝕜) (u : 𝕜) (a b : ℕ) (ha : a < n) (hb : b < n) :
    (if a = 0 then u else upF r G (pr n a) (pr n b)) =
      upF r G (pr n a) (pr n 0) * u + if b = 0 then 0 else upF r G (pr n a) (pr n b) := by
  rw [DF_eq hn _ a b ha hb, DF_eq hn _ a 0 ha (by omega)]
  by_cases a0 : a = 0
  · subst a0
    by_cases b0 : b = 0
    · subst b0; simp
    · simp [b0, Ne.symm b0]
  · by_cases b0 : b = 0
    · subst b0; simp [a0]
    · simp [a0, b0]

end GeneralLinearForms.Proofs₂.TriangularMatrixIdentities
