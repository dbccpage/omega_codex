import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleQuotients.FilteredComplement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.CrystallineLattices
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.LangTheoremOverTilt

open PadicHodge PadicHodge.Z TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations
open scoped Matrix Classical

noncomputable section
namespace LocalGlobalTorsion.T.FilteredComplement
variable {p : ℕ} [Fact p.Prime] {h m n k : ℕ} {K : Type} [Field K] [Algebra ℤ_[p] K] [Module.Finite ℤ_[p] K]

theorem nzMu : μR p K ∈ nonZeroDivisors (AinfWithCoefficients p K) := by simpa using mu_pow_mem_nonZeroDivisors (p := p) (A := K) 1

theorem row_zero (hp : h + 2 ≤ p) {Y'' Z : Matrix (Fin n) (Fin n) (AinfWithCoefficients p K)}
    (hZ : Y'' * Z = iR p K (mu p) ^ h • 1) {d Q : Matrix (Fin n) (Fin m) K}
    {Y : Matrix (Fin m) (Fin m) (AinfWithCoefficients p K)} {R : Matrix (Fin m) (Fin n) K} {W' : Matrix (Fin n) (Fin m) (AinfWithCoefficients p K)}
    (hd : d.map (aR p K) * Y = Y'' * (Q.map (aR p K) + iR p K (mu p) ^ (p - 1) • W')) (QR : Q * R = 1)
    (l : Fin n → K) (hl : l ᵥ* d = 0) : l = 0 := by
  refine FB.trick (a := aR p K) nzMu (fun x ⟨y, hy⟩ => eq_zero_of_aR_eq_mu_mul x y hy) hZ fun j => ?_
  have h1 : (aR p K ∘ l) ᵥ* d.map (aR p K) = 0 := by
    ext i
    rw [← RingHom.map_vecMul, hl]
    simp
  have h2 : ((aR p K ∘ l) ᵥ* Y'') ᵥ* (Q.map (aR p K) + iR p K (mu p) ^ (p - 1) • W') = 0 := by
    rw [Matrix.vecMul_vecMul, ← hd, ← Matrix.vecMul_vecMul, h1, Matrix.zero_vecMul]
  have h3 : (Q.map (aR p K) + iR p K (mu p) ^ (p - 1) • W') * R.map (aR p K) =
      1 + iR p K (mu p) ^ (p - 1) • (W' * R.map (aR p K)) := by
    rw [Matrix.add_mul, ← Matrix.map_mul, QR, Matrix.map_one _ (map_zero _) (map_one _), Matrix.smul_mul]
  have h4 := congrArg (· ᵥ* R.map (aR p K)) h2
  simp only [Matrix.vecMul_vecMul _ (Q.map (aR p K) + _), h3, Matrix.zero_vecMul] at h4
  rw [Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_smul] at h4
  have h5 := congrFun h4 j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h5
  rw [eq_neg_of_add_eq_zero_left h5]
  exact (dvd_neg).2 (Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _)

theorem quotient_mul_sub_eq_zero (hp : h + 2 ≤ p) {Y' Z' : Matrix (Fin k) (Fin k) (AinfWithCoefficients p K)}
    (hZ : Y' * Z' = iR p K (mu p) ^ h • 1) {d Q : Matrix (Fin n) (Fin m) K} {c' U : Matrix (Fin m) (Fin k) K}
    {Y : Matrix (Fin m) (Fin m) (AinfWithCoefficients p K)} {Y'' : Matrix (Fin n) (Fin n) (AinfWithCoefficients p K)}
    {W' : Matrix (Fin n) (Fin m) (AinfWithCoefficients p K)} {W : Matrix (Fin m) (Fin k) (AinfWithCoefficients p K)}
    (hd : d.map (aR p K) * Y = Y'' * (Q.map (aR p K) + iR p K (mu p) ^ (p - 1) • W'))
    (hc : c'.map (aR p K) * Y' = Y * (U.map (aR p K) + iR p K (mu p) ^ (p - 1) • W)) (QU : Q * U = 0) :
    d * c' = 0 := by
  have D : (d * c').map (aR p K) * Y' = iR p K (mu p) ^ (p - 1) •
      (Y'' * (Q.map (aR p K) * W + W' * (U.map (aR p K) + iR p K (mu p) ^ (p - 1) • W))) := by
    rw [Matrix.map_mul, Matrix.mul_assoc, hc, ← Matrix.mul_assoc, hd, Matrix.mul_assoc, Matrix.add_mul,
      Matrix.mul_add (Q.map (aR p K)), ← Matrix.map_mul, QU, Matrix.map_zero _ (map_zero _), zero_add,
      Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.mul_smul]
  ext i j
  have t := FB.trick (a := aR p K) nzMu (fun x ⟨y, hy⟩ => eq_zero_of_aR_eq_mu_mul x y hy) hZ
    (x := fun l => (d * c') i l) fun l => by
      have e := congrFun (congrFun D i) l
      rw [Matrix.smul_apply, smul_eq_mul] at e
      change μR p K ^ (h + 1) ∣ ((d * c').map (aR p K) * Y') i l
      rw [e]
      exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
  simpa using congrFun t j
end LocalGlobalTorsion.T.FilteredComplement

namespace LocalGlobalTorsion.FontaineLaffailleDualNumbers₂
open LocalGlobalTorsion.T.FilteredComplement
theorem quoK_holds (p : ℕ) [Fact p.Prime] : FontaineLaffailleFiniteFieldQuotient p := by
  intro h m n K _ _ σ ρ c hK hp hσ hc hρ
  obtain ⟨X, μ, Y, F⟩ := hσ
  have hfin : Module.Finite ℤ_[p] K := TameTaylorWilesSystems.Fr.module_finite_padicInt₂
  have hA : IsFiniteLocalPadicAlgebra p K := ⟨hfin, inferInstance⟩
  have hV : ∀ g, ∀ v ∈ LinearMap.ker c.mulVecLin, (σ g).val *ᵥ v ∈ LinearMap.ker c.mulVecLin := fun g v hv => by
    have hv' : c *ᵥ v = 0 := hv
    change c *ᵥ ((σ g).val *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, ← hρ g, ← Matrix.mulVec_mulVec, hv', Matrix.mulVec_zero]
  obtain ⟨k, X', μ', U, c', ρ', Y', W, F', fil, hX, hY, hr, hinj, hst⟩ :=
    TameTaylorWilesSystems.fLsub' p m h K X μ σ Y _ hK hp F hV
  have hk : k + n = m := by
    have h1 := LinearMap.finrank_range_add_finrank_ker c.mulVecLin
    rw [LinearMap.range_eq_top.2 hc, ← hr, LinearMap.finrank_range_of_inj hinj, finrank_top,
      Module.finrank_fin_fun, Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
    omega
  obtain ⟨μ'', Q, R, P, hw, fQ, fR, fP, QU, QR, one⟩ := compl hst hk
  obtain ⟨X'', hX''⟩ := exists_frobeniusMatrix_quotient p X X' fil fQ fR fP hX QU QR one
  have hμ : ∀ j, μ'' j ≤ h := fun j => by
    obtain ⟨a, e⟩ := hw j
    rw [e]
    exact F.le a
  obtain ⟨ρ'', Y'', F''⟩ := (TameTaylorWilesSystems.fLex p n h K X'' μ'' hA (by omega) hμ).1
  obtain ⟨d, W', hd, heq⟩ := TameTaylorWilesSystems.fLmor p n m h K X'' X μ'' μ ρ'' σ Y'' Y Q hA (by omega) F'' F fQ hX''
  obtain ⟨Z, hZ⟩ := F''.inv
  obtain ⟨Z', hZ'⟩ := F'.inv
  have dc : d * c' = 0 := quotient_mul_sub_eq_zero (by omega) hZ' hd hY QU
  have rz := row_zero (by omega) hZ hd QR
  obtain ⟨s, hs⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1 hc
  have hcol : ∀ j, ∃ t, c' *ᵥ t = fun a => ((1 : Matrix (Fin m) (Fin m) K) - s * c) a j := fun j => by
    have : (fun a => ((1 : Matrix (Fin m) (Fin m) K) - s * c) a j) ∈ LinearMap.range c'.mulVecLin := by
      rw [hr]
      change c *ᵥ _ = 0
      have e : c * (1 - s * c) = 0 := by
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hs, Matrix.one_mul, sub_self]
      funext i
      exact congrFun (congrFun e i) j
    exact this
  choose t ht using hcol
  have hT : c' * (Matrix.of fun b j => t j b) = 1 - s * c := by
    ext a j
    exact congrFun (ht j) a
  have hdw : d * s * c = d := by
    have e : d * (1 - s * c) = 0 := by rw [← hT, ← Matrix.mul_assoc, dc, Matrix.zero_mul]
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at e
    rw [Matrix.mul_assoc, ← e]
  have wu : IsUnit (d * s) := Matrix.vecMul_injective_iff_isUnit.1 fun x y e => by
    have e' : x ᵥ* (d * s) = y ᵥ* (d * s) := e
    refine sub_eq_zero.1 (rz _ ?_)
    rw [← hdw, ← Matrix.vecMul_vecMul, Matrix.sub_vecMul, e', sub_self, Matrix.zero_vecMul]
  obtain ⟨w, hw'⟩ := wu
  have e1 : ∀ g, w.val * (ρ g).val = (ρ'' g).val * w.val := fun g => by
    rw [hw']
    calc d * s * (ρ g).val = d * s * ((ρ g).val * (c * s)) := by rw [hs, Matrix.mul_one]
      _ = d * s * (c * (σ g).val * s) := by rw [← Matrix.mul_assoc (ρ g).val, hρ]
      _ = (d * s * c) * (σ g).val * s := by simp only [Matrix.mul_assoc]
      _ = d * (σ g).val * s := by rw [hdw]
      _ = (ρ'' g).val * d * s := by rw [heq]
      _ = (ρ'' g).val * (d * s) := by rw [Matrix.mul_assoc]
  have e2 : (fun g => w⁻¹ * ρ'' g * (w⁻¹)⁻¹) = ρ := funext fun g => by
    have e3 : w * ρ g = ρ'' g * w := Units.ext (e1 g)
    rw [inv_inv, mul_assoc, ← e3, inv_mul_cancel_left]
  have F3 := TameTaylorWilesSystems.AinfFrobeniusEquations.IsFontaineLaffaille.conj F'' w⁻¹
  rw [e2] at F3
  exact ⟨X'', μ'', _, F3⟩
end LocalGlobalTorsion.FontaineLaffailleDualNumbers₂
