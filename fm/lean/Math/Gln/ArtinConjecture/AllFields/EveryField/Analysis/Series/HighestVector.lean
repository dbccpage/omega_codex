import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Series.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.WeightRepresentationProperties
noncomputable section
set_option linter.unusedSectionVars false
open Matrix
namespace ArtinAllFields.EF.An.RatioSeries
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc
variable {N : ℕ} [NeZero N] (𝒱 : Weight N) {R R' F ι α : Type} [CommRing R] [CommRing R'] [Field F] [Fintype ι]

def hv (y : Matrix (Fin N) (Fin N) R) : 𝒱.d → R := 𝒱.ρ y *ᵥ fun u => (𝒱.vec u : R)
def tv (y : ι → Matrix (Fin N) (Fin N) R) (u : ι → 𝒱.d) : R := ∏ σ, hv 𝒱 (y σ) (u σ)
def sc (t : R) : Matrix (Fin N) (Fin N) R := diagonal fun i => if i = 0 then 1 else t
def sh (c : Fin N → R) (y : Matrix (Fin N) (Fin N) R) : Matrix (Fin N) (Fin N) R := .of fun i j => y i j + c i * y 0 j

theorem highestVector_mul (x y : Matrix (Fin N) (Fin N) R) : hv 𝒱 (x * y) = 𝒱.ρ x *ᵥ hv 𝒱 y := by simp [hv]

theorem map_highestVector (f : R →+* R') (y : Matrix (Fin N) (Fin N) R) (u) : f (hv 𝒱 y u) = hv 𝒱 (y.map f) u := by
  simp [hv, mulVec, dotProduct, Highest.apply_ρ]

theorem tensorHighestVector_eq_mulVec [DecidableEq ι] {y y' : ι → Matrix (Fin N) (Fin N) R} (A : ι → Matrix 𝒱.d 𝒱.d R) (h : ∀ σ, hv 𝒱 (y' σ) = A σ *ᵥ hv 𝒱 (y σ)) :
    tv 𝒱 y' = 𝒱.tens A *ᵥ tv 𝒱 y := by
  ext u
  simp [tv, h, mulVec, dotProduct, Weight.tens, Finset.prod_univ_sum, Finset.prod_mul_distrib]

theorem tensorHighestVector_mem_subring (T : Subring (α → R)) {y : α → ι → Matrix (Fin N) (Fin N) R} (h : ∀ σ i j, (y · σ i j) ∈ T) (u) : (fun a => tv 𝒱 (y a) u) ∈ T := by
  convert (tv 𝒱 (fun σ => .of fun i j => (⟨_, h σ i j⟩ : T)) u).2 with a
  change _ = (Pi.evalRingHom _ a).comp T.subtype _
  simp only [tv, map_prod, map_highestVector]; rfl

theorem sh_eq (c : Fin N → R) (y) : sh c y = sh c 1 * y := by
  ext i j; simp [sh, mul_apply, add_mul, Finset.sum_add_distrib, one_apply]

theorem sh_neg {c : Fin N → R} (h : c 0 = 0) : sh c 1 * sh (-c) 1 = 1 := by
  rw [← sh_eq]; ext i j; simp [sh, h]

variable {y : Matrix (Fin N) (Fin N) F}

theorem clr_apply_zero_row (j) : clr y 0 j = y 0 j := by simp [clr]

theorem clr_sh_eq_clr {c : Fin N → F} (h : c 0 = 0) (y0 : y 0 0 ≠ 0) : clr (sh c y) = clr y := by
  ext i j; by_cases i0 : i = 0 <;> simp [sh, clr, h, i0]
  field_simp; ring

theorem clr_idempotent (y0 : y 0 0 ≠ 0) : clr (clr y) = clr y := by
  ext i j; by_cases i0 : i = 0 <;> simp [clr, y0, i0]

def scaledLowerFactor (a t : R) (y : Matrix (Fin N) (Fin N) R) : Matrix (Fin N) (Fin N) R :=
  .of fun i j => if j = 0 then (if i = 0 then 1 else t) * y i 0 else y i j - y i 0 * a * y 0 j

theorem hv_sc_mul_eq_pow_smul_hv_lowF {y : Matrix (Fin N) (Fin N) R} {a : R} (h : y 0 0 * a = 1) (t : R) :
    hv 𝒱 (sc t * y) = t ^ (∑ i with i ≠ 0, 𝒱.hw i) • hv 𝒱 (scaledLowerFactor a t y) := by
  let B : Matrix (Fin N) (Fin N) R := sc t + .of fun i j => if i = 0 then if j = 0 then 0 else a * y 0 j else 0
  have e : sc t * y = scaledLowerFactor a t y * B := by
    ext i j
    simp only [B, mul_add, Matrix.add_apply, sc, diagonal_mul, mul_diagonal]
    by_cases i0 : i = 0 <;> by_cases j0 : j = 0 <;> simp [mul_apply, scaledLowerFactor, i0, j0, h, ← mul_assoc]
    ring
  have : hv 𝒱 B = _ := 𝒱.poly_vec R B fun i j (h : j < i) => by simp [B, sc, h.ne', ((Fin.zero_le j).trans_lt h).ne']
  rw [e, highestVector_mul, this, mulVec_smul, ← Finset.prod_pow_eq_pow_sum, Finset.prod_filter]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by by_cases i0 : i = 0 <;> simp [B, sc, i0]

theorem hv_sc_mul_clr_eq_pow_smul (h : y 0 0 ≠ 0) (t : F) : hv 𝒱 (sc t * clr y) = t ^ (∑ i with i ≠ 0, 𝒱.hw i) • hv 𝒱 (scaledLowerFactor (y 0 0)⁻¹ 0 y) := by
  rw [hv_sc_mul_eq_pow_smul_hv_lowF 𝒱 (a := (y 0 0)⁻¹) (by rw [clr_apply_zero_row, mul_inv_cancel₀ h])]
  congr 2
  ext i j
  by_cases i0 : i = 0 <;> by_cases j0 : j = 0 <;> simp [scaledLowerFactor, clr, i0, j0, h, div_eq_mul_inv]

theorem hv_clr_eq_hv_lowF (h : y 0 0 ≠ 0) : hv 𝒱 (clr y) = hv 𝒱 (scaledLowerFactor (y 0 0)⁻¹ 0 y) := by simpa [sc] using hv_sc_mul_clr_eq_pow_smul 𝒱 h 1

theorem hv_clr_sc_mul_eq_pow_smul (h : y 0 0 ≠ 0) (t : F) : hv 𝒱 (clr (sc t * y)) = t ^ (∑ i with i ≠ 0, 𝒱.hw i) • hv 𝒱 (clr y) := by
  rw [hv_clr_eq_hv_lowF 𝒱 h, ← hv_sc_mul_clr_eq_pow_smul 𝒱 h]
  congr 1
  ext i j
  by_cases i0 : i = 0 <;> simp [clr, sc, i0]
  ring

def proj : Matrix 𝒱.d 𝒱.d ℤ := .of fun u v => (𝒱.ρ (sc (.X : Polynomial ℤ)) u v).coeff (∑ i with i ≠ 0, 𝒱.hw i)

open Polynomial in
theorem hv_clr_eq_proj_mulVec (h : y 0 0 ≠ 0) : hv 𝒱 (clr y) = (proj 𝒱).map Int.cast *ᵥ hv 𝒱 y := by
  ext u
  have := congrArg (fun v => (v u).coeff (0 + ∑ i with i ≠ 0, 𝒱.hw i))
    (hv_sc_mul_eq_pow_smul_hv_lowF 𝒱 (y := y.map Polynomial.C) (a := .C (y 0 0)⁻¹) (by rw [map_apply, ← C_mul, mul_inv_cancel₀ h, C_1]) .X)
  simp only [Pi.smul_apply, smul_eq_mul] at this
  rw [coeff_X_pow_mul, ← constantCoeff_apply, map_highestVector, highestVector_mul, zero_add] at this
  rw [hv_clr_eq_hv_lowF 𝒱 h]
  refine .trans ?_ (this.symm.trans ?_)
  · congr 1
    ext i j
    by_cases i0 : i = 0 <;> by_cases j0 : j = 0 <;> simp [scaledLowerFactor, i0, j0]
  · have : sc (N := N) (.X : F[X]) = (sc (.X : ℤ[X])).map (mapRingHom (Int.castRingHom F)) := by
      rw [sc, sc, diagonal_map (map_zero _)]
      exact congrArg _ (funext fun i => by split_ifs <;> simp)
    simp only [mulVec, dotProduct, ← map_highestVector, this, ← Highest.apply_ρ]
    simp [proj]
end ArtinAllFields.EF.An.RatioSeries
