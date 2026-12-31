import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.WeilPairing.Part01
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.GaloisEquivariance02

noncomputable section
open Classical

namespace PadicSections.G.WeilPairingSkew
open PadicSections.B PadicSections.G.ProLSectionsOverRationals PadicSections.G.ArtinSchreierPicard PadicSections.G.WeilPairingTateCoordinates PadicSections.G.WeilPairingPart01 Matrix

variable {l : ℕ} [hl : Fact l.Prime] {K F : Type} [Field K] [Field F] [Algebra K F] {ι : Type}
  [Fintype ι] [DecidableEq ι]

theorem skew (φ : TateMod K F l ≃+ (ι → ℤ_[l])) (e : ℕ → PicardZero K F → PicardZero K F → K)
    (hP : ∀ n, PadicSections.V.WeilPairingProperties₂ (l ^ n) (e n)) (ζ : ℕ → K) (hζ : ∀ n, IsPrimitiveRoot (ζ n) (l ^ n))
    (Bz : Matrix ι ι ℤ_[l])
    (hB : ∀ (x y : TateMod K F l) (n : ℕ), ∃ r : ℕ,
      ((r : ℤ_[l]) - φ x ⬝ᵥ (Bz *ᵥ φ y)) ∈ Ideal.span {(l : ℤ_[l]) ^ n} ∧
        e n (x.1 n) (y.1 n) = ζ n ^ r) : Bzᵀ = -Bz := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  apply PadicSections.V.padicInt_eq_of_forall_toZModPow_eq
  intro n
  have hpos : 0 < l ^ n := pow_pos hl.out.pos n
  have hco : ∀ a b : ι, φ (φ.symm (Pi.single a 1)) ⬝ᵥ (Bz *ᵥ φ (φ.symm (Pi.single b 1))) = Bz a b := by
    intro a b
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  obtain ⟨r, hr, her⟩ := hB (φ.symm (Pi.single j 1)) (φ.symm (Pi.single i 1)) n
  obtain ⟨r', hr', her'⟩ := hB (φ.symm (Pi.single i 1)) (φ.symm (Pi.single j 1)) n
  rw [hco] at hr hr'
  have hsk := (hP n).2.2.1 _ _ (PadicSections.V.weil_torsion_tateMod_pow_nsmul_level_eq_zero (φ.symm (Pi.single i 1)) n)
    (PadicSections.V.weil_torsion_tateMod_pow_nsmul_level_eq_zero (φ.symm (Pi.single j 1)) n)
  rw [her, her'] at hsk
  have hz0 : ζ n ^ r' ≠ 0 := pow_ne_zero _ ((hζ n).ne_zero hpos.ne')
  have h1 : ζ n ^ (r + r') = ζ n ^ 0 := by
    rw [pow_add, hsk, inv_mul_cancel₀ hz0, pow_zero]
  have h2 := (PadicSections.V.primitiveRoot_pow_eq_pow_iff_zmod₂ hpos (hζ n) _ _).1 h1
  have h3 := (PadicSections.V.mem_span_pow_iff_toZModPow_eq_zero _ n).1 hr
  have h4 := (PadicSections.V.mem_span_pow_iff_toZModPow_eq_zero _ n).1 hr'
  rw [map_sub, map_natCast, sub_eq_zero] at h3 h4
  push_cast at h2
  rw [map_neg, ← h3, ← h4]
  linear_combination h2

end PadicSections.G.WeilPairingSkew
