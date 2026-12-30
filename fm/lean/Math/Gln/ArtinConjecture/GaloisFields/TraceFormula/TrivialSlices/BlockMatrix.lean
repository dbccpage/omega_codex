import Gln.ArtinConjecture.GaloisFields.TraceFormula.HybridData.SobolevBound
import Gln.ArtinConjecture.GaloisFields.RealGroups.SymmetricSpaceMinors.CornerMinors
set_option autoImplicit false
set_option linter.unusedVariables false
open Matrix
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TrivialSliceTruncatedMeasures

def blk {R : Type} [CommRing R] (N r : ℕ) (a : Matrix (Fin r) (Fin r) R) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j => if h : i.val < r ∧ j.val < r then a ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ else if i = j then 1 else 0

theorem lowMinor_blk_mul {K : Type} [Field K] {N r : ℕ} (h : 2 * r ≤ N) (hr : r ≤ N) (a : Matrix (Fin r) (Fin r) K)
    (Y : Matrix (Fin N) (Fin N) K) : ArtinGalois.KA.lowMinor (blk N r a * Y) r hr = ArtinGalois.KA.lowMinor Y r hr := by
  unfold ArtinGalois.KA.lowMinor
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single ⟨N - r + i.val, by omega⟩]
  · simp only [blk, Matrix.of_apply]
    split_ifs with h1 <;> first | simp | (exfalso; have := h1.1; first | omega | (simp at this; omega))
  · intro b _ hb
    simp only [blk, Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso; have := h1.1; first | omega | (simp at this; omega)
    · exact absurd h2.symm hb
    · simp
  · intro hn; exact absurd (Finset.mem_univ _) hn

theorem lowMinor_s0_blk {K : Type} [Field K] {N r : ℕ} (h : 2 * r ≤ N) (hr : r ≤ N) (a : Matrix (Fin r) (Fin r) K) :
    ArtinGalois.KA.lowMinor ((blockSwapMatrix N r : Matrix (Fin N) (Fin N) K) * blk N r a) r hr = a.det := by
  unfold ArtinGalois.KA.lowMinor
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
  · rw [ArtinGaloisProofs.a12_l7n_exp7.blockSwapMatrix_apply₂ h]
    have hs : ArtinGaloisProofs.a12_l7n_exp7.sig N r (N - r + i.val) = i.val := by
      unfold ArtinGaloisProofs.a12_l7n_exp7.sig; split_ifs <;> omega
    simp only [hs, if_true, one_mul, blk, Matrix.of_apply]
    rw [dif_pos ⟨i.isLt, j.isLt⟩]
  · intro b _ hb
    rw [ArtinGaloisProofs.a12_l7n_exp7.blockSwapMatrix_apply₂ h]
    have hs : ArtinGaloisProofs.a12_l7n_exp7.sig N r (N - r + i.val) = i.val := by
      unfold ArtinGaloisProofs.a12_l7n_exp7.sig; split_ifs <;> omega
    rw [hs, if_neg (fun e => hb (Fin.ext e)), zero_mul]
  · intro hn; exact absurd (Finset.mem_univ _) hn

theorem lowMinor_unitri_left {K : Type} [Field K] {N : ℕ} {U : Matrix (Fin N) (Fin N) K} (hU : ArtinGalois.KA.IsUpperUnitriangular₆ U)
    (M : Matrix (Fin N) (Fin N) K) (r : ℕ) (hr : r ≤ N) : ArtinGalois.KA.lowMinor (U * M) r hr = ArtinGalois.KA.lowMinor M r hr := by
  have h1 : ArtinGalois.KA.IsUpperUnitriangular₆ (1 : Matrix (Fin N) (Fin N) K) :=
    ⟨fun i => by simp, fun i j hij => by simp [(ne_of_lt hij).symm]⟩
  have := ArtinGaloisProofs.LowerMinorVanishing.lowMinor_act hU h1 M 1 r hr
  simpa using this

theorem lowMinor_unitri_right {K : Type} [Field K] {N : ℕ} {U : Matrix (Fin N) (Fin N) K} (hU : ArtinGalois.KA.IsUpperUnitriangular₆ U)
    (M : Matrix (Fin N) (Fin N) K) (r : ℕ) (hr : r ≤ N) : ArtinGalois.KA.lowMinor (M * U) r hr = ArtinGalois.KA.lowMinor M r hr := by
  have h1 : ArtinGalois.KA.IsUpperUnitriangular₆ (1 : Matrix (Fin N) (Fin N) K) :=
    ⟨fun i => by simp, fun i j hij => by simp [(ne_of_lt hij).symm]⟩
  have := ArtinGaloisProofs.LowerMinorVanishing.lowMinor_act h1 hU M 1 r hr
  simpa using this

theorem lowMinor_smul {K : Type} [Field K] {N : ℕ} (M : Matrix (Fin N) (Fin N) K) (z : K) (r : ℕ) (hr : r ≤ N) :
    ArtinGalois.KA.lowMinor (z • M) r hr = z ^ r * ArtinGalois.KA.lowMinor M r hr := by
  have h1 : ArtinGalois.KA.IsUpperUnitriangular₆ (1 : Matrix (Fin N) (Fin N) K) :=
    ⟨fun i => by simp, fun i j hij => by simp [(ne_of_lt hij).symm]⟩
  have := ArtinGaloisProofs.LowerMinorVanishing.lowMinor_act h1 h1 M z r hr
  simpa using this

theorem det_blk {R : Type} [CommRing R] {N r : ℕ} (hr : r ≤ N) (a : Matrix (Fin r) (Fin r) R) : (blk N r a).det = a.det := by
  let e : Fin r ⊕ Fin (N - r) ≃ Fin N := finSumFinEquiv.trans (finCongr (by omega))
  rw [← Matrix.det_submatrix_equiv_self e (blk N r a)]
  have : (blk N r a).submatrix e e = Matrix.fromBlocks a 0 0 1 := by
    ext (i|i) (j|j)
    · simp [blk, e]
    · simp only [blk, e, Matrix.submatrix_apply, Matrix.of_apply, Matrix.fromBlocks_apply₁₂, Equiv.trans_apply,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply, Fin.coe_cast, Fin.coe_castAdd, Fin.coe_natAdd]
      rw [dif_neg (by omega), if_neg (by rw [Fin.ext_iff]; simp; omega)]
      rfl
    · simp only [blk, e, Matrix.submatrix_apply, Matrix.of_apply, Matrix.fromBlocks_apply₂₁, Equiv.trans_apply,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply, Fin.coe_cast, Fin.coe_castAdd, Fin.coe_natAdd]
      rw [dif_neg (by omega), if_neg (by rw [Fin.ext_iff]; simp; omega)]
      rfl
    · simp only [blk, e, Matrix.submatrix_apply, Matrix.of_apply, Matrix.fromBlocks_apply₂₂, Equiv.trans_apply,
        finSumFinEquiv_apply_right, finCongr_apply, Fin.coe_cast, Fin.coe_natAdd, Matrix.one_apply]
      rw [dif_neg (by omega)]
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg hij, if_neg (by rw [Fin.ext_iff]; simp; intro h; exact hij (Fin.ext (by omega)))]
  rw [this, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

end ArtinGaloisProofs.TrivialSliceTruncatedMeasures
