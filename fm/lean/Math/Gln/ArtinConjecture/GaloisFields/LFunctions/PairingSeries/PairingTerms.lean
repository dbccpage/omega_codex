import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.TransferShift
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
set_option autoImplicit false
open NumberField Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.brA
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW

theorem bar_bar {B : ArtinGalois.AW.Places} (p : B.P) : ArtinGalois.AW.Places.bar (ArtinGalois.AW.Places.bar p) = p := by
  rcases p with ⟨⟨v, b, m⟩, h⟩
  by_cases hs : B.split v
  · apply Subtype.ext
    simp [ArtinGalois.AW.Places.bar, hs]
  · apply Subtype.ext
    simp [ArtinGalois.AW.Places.bar, hs]

theorem term_eq (A A' z : ℂ) (q m : ℕ) (hq : 0 < q) (hm : 0 < m) :
    A / (Real.sqrt ((m : ℝ) * (q : ℝ) ^ m) : ℂ) * ((q ^ m : ℕ) : ℂ) ^ (-z) *
      conj (A' / (Real.sqrt ((m : ℝ) * (q : ℝ) ^ m) : ℂ)) =
      A * star A' / ((m : ℂ) * (((q : ℝ) : ℂ)) ^ ((m : ℂ) * (1 + z))) := by
  have hq0 : ((q ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ hq.ne')
  have hQ : (((q : ℝ) : ℂ)) ^ ((m : ℂ) * (1 + z)) = ((q ^ m : ℕ) : ℂ) * ((q ^ m : ℕ) : ℂ) ^ z := by
    rw [Complex.ofReal_natCast, Complex.natCast_cpow_natCast_mul, ← Nat.cast_pow, Complex.cpow_add _ _ hq0, Complex.cpow_one]
  have hs : (Real.sqrt ((m : ℝ) * (q : ℝ) ^ m) : ℂ) * (Real.sqrt ((m : ℝ) * (q : ℝ) ^ m) : ℂ) =
      (m : ℂ) * ((q ^ m : ℕ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast; ring
  have hs0 : (Real.sqrt ((m : ℝ) * (q : ℝ) ^ m) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.2 (by positivity)).ne'
  have hz : ((q ^ m : ℕ) : ℂ) ^ z ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl hq0)
  rw [hQ, map_div₀, Complex.conj_ofReal, Complex.cpow_neg, Complex.star_def]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  field_simp
  rw [pow_two, hs]
  ring

variable {k : Fld} [NumberField k] [IsCMField k]

def sqrtDegMulNormPow (p : (places k).P) : ℂ :=
  (Real.sqrt (ArtinGalois.AW.Places.deg p * (Ideal.absNorm (wOf p).asIdeal : ℝ) ^ ArtinGalois.AW.Places.deg p) : ℂ)

theorem pairing_eq_pairSeries (A A' : ArtinGalois.Pair.Dat k) (z : ℂ) :
    ArtinGalois.AW.Places.pr (ArtinGalois.AW.Places.sh (fun p : (places k).P => A (wOf p) (ArtinGalois.AW.Places.deg p) / sqrtDegMulNormPow p) z)
      (ArtinGalois.AW.Places.st (fun p : (places k).P => A' (wOf p) (ArtinGalois.AW.Places.deg p) / sqrtDegMulNormPow p)) = ArtinGalois.Pair.Z A A' z := by
  unfold ArtinGalois.AW.Places.pr ArtinGalois.Pair.Z
  rw [← Equiv.tsum_eq (Equiv.ofBijective _ ArtinGaloisProofs.g1true.toPlaceNat_bij)]
  refine tsum_congr fun p => ?_
  simp only [ArtinGalois.AW.Places.sh, ArtinGalois.AW.Places.st, bar_bar, Equiv.ofBijective_apply, ArtinGaloisProofs.g1true.toPlaceNat, ArtinGalois.Pair.term,
    ArtinGaloisProofs.g1true.absNorm_wOf, sqrtDegMulNormPow, RamanujanSelberg.q]
  obtain ⟨j, hj⟩ : ∃ j, ArtinGalois.AW.Places.deg p = j + 1 := ⟨ArtinGalois.AW.Places.deg p - 1, by
    have := p.1.2.2.pos
    simp only [ArtinGalois.AW.Places.deg]
    omega⟩
  have hq : 0 < Ideal.absNorm (wOf p).asIdeal :=
    Nat.pos_of_ne_zero (fun h => (wOf p).ne_bot (Ideal.absNorm_eq_zero_iff.1 h))
  rw [hj, Nat.add_sub_cancel]
  have := term_eq (A (wOf p) (j + 1)) (A' (wOf p) (j + 1)) z _ (j + 1) hq (Nat.succ_pos j)
  push_cast at this ⊢
  exact this

end ArtinGaloisProofs.brA
