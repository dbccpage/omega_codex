import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolExistence.LinearPolynomials

namespace PadicSections
namespace MagnusRankThree
open PadicSections.MagnusFiltration
namespace AdaptedLetterInverse

open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

theorem kap_sum {g : ℕ} (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (v : SL g → ℤ_[p])
    (b : SL g) : ∑ i, v i * κ (Pi.single i 1) b = κ v b := by
  have h := LinearMap.pi_apply_eq_sum_univ κ.toLinearMap v
  rw [LinearEquiv.coe_coe] at h
  rw [h, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (fun j => if i = j then (1 : ℤ_[p]) else 0) = Pi.single i 1 := by
    funext j; simp [Pi.single_apply, eq_comm]
  rw [Pi.smul_apply, smul_eq_mul, e]

noncomputable def standardLetterImage (N g : ℕ) (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) :
    SL g → MvPolynomial (SL g) (ZMod (p ^ N)) :=
  fun i => ∑ b, C (PadicInt.toZModPow N (κ (Pi.single i 1) b)) * X b

theorem rep_cast (N : ℕ) (z : ℤ_[p]) :
    ((padicIntRepresentative p N z : ℤ) : ZMod (p ^ N)) = PadicInt.toZModPow N z := by
  have : NeZero (p ^ N) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  unfold padicIntRepresentative
  push_cast
  exact ZMod.natCast_zmod_val _

theorem back_letter (N g w : ℕ) (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (a : SL g) :
    FreeAlgebra.lift ℤ (fun i => (p : MvPolynomial (SL g) (ZMod (p ^ N))) ^ w * standardLetterImage N g κ i)
        (s3back p N g κ (FreeAlgebra.ι ℤ a)) =
      C ((p : ZMod (p ^ N)) ^ w) * X a := by
  have key : ∀ b, ∑ i, PadicInt.toZModPow N (κ.symm (Pi.single a 1) i) *
      PadicInt.toZModPow N (κ (Pi.single i 1) b) = PadicInt.toZModPow N ((Pi.single a (1 : ℤ_[p]) : SL g → ℤ_[p]) b) := by
    intro b
    simp only [← map_mul, ← map_sum]
    rw [kap_sum, LinearEquiv.apply_symm_apply]
  unfold s3back
  rw [FreeAlgebra.lift_ι_apply, map_sum]
  simp only [map_zsmul]
  simp only [FreeAlgebra.lift_ι_apply]
  simp only [zsmul_eq_mul]
  have hc : ∀ i, ((padicIntRepresentative p N (κ.symm (Pi.single a 1) i) : ℤ) : MvPolynomial (SL g) (ZMod (p ^ N))) =
      C (PadicInt.toZModPow N (κ.symm (Pi.single a 1) i)) := by
    intro i
    rw [← rep_cast, map_intCast]
  simp only [hc, standardLetterImage]
  have hp : (p : MvPolynomial (SL g) (ZMod (p ^ N))) ^ w = C ((p : ZMod (p ^ N)) ^ w) := by
    rw [map_pow, map_natCast]
  rw [hp]
  calc _ = C ((p : ZMod (p ^ N)) ^ w) * ∑ b, C (∑ i, PadicInt.toZModPow N (κ.symm (Pi.single a 1) i) *
        PadicInt.toZModPow N (κ (Pi.single i 1) b)) * X b := by
        simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = _ := by
        simp only [key]
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ a) h

theorem back_eq (N g w : ℕ) (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p]))
    (P : FreeAlgebra ℤ (SL g)) :
    FreeAlgebra.lift ℤ (fun i => (p : MvPolynomial (SL g) (ZMod (p ^ N))) ^ w * standardLetterImage N g κ i)
        (s3back p N g κ P) =
      FreeAlgebra.lift ℤ (fun a => C ((p : ZMod (p ^ N)) ^ w) * (X a : MvPolynomial (SL g) (ZMod (p ^ N)))) P := by
  have h : (FreeAlgebra.lift ℤ (fun i => (p : MvPolynomial (SL g) (ZMod (p ^ N))) ^ w *
      standardLetterImage N g κ i)).comp (s3back p N g κ) =
      FreeAlgebra.lift ℤ (fun a => C ((p : ZMod (p ^ N)) ^ w) * (X a : MvPolynomial (SL g) (ZMod (p ^ N)))) := by
    apply FreeAlgebra.hom_ext
    funext a
    simp only [Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply]
    exact back_letter N g w κ a
  exact congrArg (fun φ => φ P) h

end AdaptedLetterInverse
end MagnusRankThree
end PadicSections
