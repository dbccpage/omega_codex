import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.WeilRepresentations
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.SmallParameters.FinitePlace
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GammaDeterminesLEpsilon
open Polynomial

def rev (c : ℂ) (P : ℂ[X]) : ℂ[X] := P.reverse.comp (C c⁻¹ * X)

theorem rev_eval {c z : ℂ} (hc : c ≠ 0) (hz : z ≠ 0) (P : ℂ[X]) :
    (rev c P).eval z = (z / c) ^ P.natDegree * P.eval (c / z) := by
  have hx : c / z ≠ 0 := div_ne_zero hc hz
  letI := invertibleOfNonzero hx
  have h := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) (c / z) P
  rw [eval₂_id, eval₂_id, invOf_eq_inv, inv_div] at h
  rw [rev, eval_comp, eval_mul, eval_C, eval_X, ← h, ← div_eq_inv_mul, mul_comm ((z / c) ^ _), mul_assoc, ← mul_pow]
  have : c / z * (z / c) = 1 := by field_simp
  rw [this, one_pow, mul_one]

theorem infinite_ne : {z : ℂ | z ≠ 0}.Infinite := (Set.finite_singleton (0 : ℂ)).infinite_compl

theorem poly_eq {a a' : ℂ} {f f' : ℤ} {A A' : ℂ[X]}
    (h : ∀ z : ℂ, z ≠ 0 → a * z ^ f * A.eval z = a' * z ^ f' * A'.eval z) :
    C a * X ^ (f - min f f').toNat * A = C a' * X ^ (f' - min f f').toNat * A' := by
  refine eq_of_infinite_eval_eq _ _ (infinite_ne.mono fun z (hz : z ≠ 0) => ?_)
  have h := h z hz
  have e : ∀ g : ℤ, min f f' ≤ g → z ^ g = z ^ min f f' * z ^ (g - min f f').toNat := fun g hg => by
    rw [← zpow_natCast, ← zpow_add₀ hz, Int.toNat_of_nonneg (by omega), add_sub_cancel]
  rw [e f (min_le_left _ _), e f' (min_le_right _ _)] at h
  simp only [Set.mem_ofPred_eq, eval_mul, eval_C, eval_pow, eval_X]
  refine mul_left_cancel₀ (zpow_ne_zero (min f f') hz) ?_
  linear_combination h

theorem dvd_of_gamma {c b b' : ℂ} {f f' : ℤ} {P Q P' Q' : ℂ[X]} (hc : c ≠ 0) (hb' : b' ≠ 0)
    (hP : P.eval 0 = 1) (hd : ∀ z, z ≠ 0 → P.eval z = 0 → P'.eval (c / z) ≠ 0)
    (h : ∀ z, z ≠ 0 → b * z ^ f * P.eval z * Q'.eval (c / z) = b' * z ^ f' * Q.eval z * P'.eval (c / z)) :
    P ∣ Q := by
  have hcop : ∀ A : ℂ[X], (∀ z, z ≠ 0 → P.eval z = 0 → A.eval z ≠ 0) → IsCoprime P A := fun A hA => by
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
    intro z
    by_contra! hh
    simp only [Polynomial.coe_aeval_eq_eval] at hh
    rcases eq_or_ne z 0 with rfl | hz
    · rw [hP] at hh
      exact one_ne_zero hh.1
    · exact hA z hz hh.1 hh.2
  have e := poly_eq (a := b * c⁻¹ ^ P'.natDegree) (a' := b' * c⁻¹ ^ Q'.natDegree)
    (f := f + P'.natDegree) (f' := f' + Q'.natDegree) (A := P * rev c Q') (A' := Q * rev c P') fun z hz => by
      rw [eval_mul, eval_mul, rev_eval hc hz, rev_eval hc hz, zpow_add₀ hz, zpow_add₀ hz, zpow_natCast, zpow_natCast,
        div_eq_mul_inv z c, mul_pow, mul_pow]
      linear_combination (z ^ P'.natDegree * z ^ Q'.natDegree * c⁻¹ ^ P'.natDegree * c⁻¹ ^ Q'.natDegree) * h z hz
  set k := (f' + (Q'.natDegree : ℤ) - min (f + (P'.natDegree : ℤ)) (f' + Q'.natDegree)).toNat
  set a' := b' * c⁻¹ ^ Q'.natDegree
  have h1 : P ∣ C a' * X ^ k * (Q * rev c P') := e ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have c1 : IsCoprime P (C a' * X ^ k) := hcop _ fun z hz _ => by
    simp [a', hb', hc, hz]
  have c2 : IsCoprime P (rev c P') := hcop _ fun z hz hPz => by
    rw [rev_eval hc hz]
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero hz hc)) (hd z hz hPz)
  exact c2.dvd_of_dvd_mul_right (c1.dvd_of_dvd_mul_left h1)

theorem eq_of_gamma {c b b' : ℂ} {f f' : ℤ} {P Q P' Q' : ℂ[X]} (hc : c ≠ 0) (hb : b ≠ 0) (hb' : b' ≠ 0)
    (hP : P.eval 0 = 1) (hQ : Q.eval 0 = 1)
    (hd : ∀ z, z ≠ 0 → P.eval z = 0 → P'.eval (c / z) ≠ 0)
    (hd' : ∀ z, z ≠ 0 → Q.eval z = 0 → Q'.eval (c / z) ≠ 0)
    (h : ∀ z, z ≠ 0 → b * z ^ f * P.eval z * Q'.eval (c / z) = b' * z ^ f' * Q.eval z * P'.eval (c / z)) :
    P = Q := by
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd (dvd_of_gamma hc hb' hP hd h) (dvd_of_gamma hc hb hQ hd' fun z hz => (h z hz).symm)
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.1 u.isUnit
  rw [← hr] at hu
  have h0 := congrArg (eval 0) hu
  rw [eval_mul, eval_C, hP, hQ, one_mul] at h0
  rw [← hu, h0, map_one, mul_one]

open LocalCorrespondence LocalCorrespondence.LF

variable {x : LocalCorrespondence.LF} {n m : ℕ}

theorem exists_polynomial_eval_zero_one_Linv_eq (V : WD x n) (Φ : x.W) :
    ∃ P : ℂ[X], P.eval 0 = 1 ∧ ∀ s, V.WeilDeligneLFactorInv Φ s = P.eval ((x.q : ℂ) ^ (-s)) := by
  have hst := ArtinGaloisProofs.SmallParameterLocalFactorBounds.mulVec_mem_invN V Φ
  let T : Module.End ℂ V.inertiaInvariantsKerMonodromy := (V.ρ Φ).mulVecLin.restrict hst
  let bas := Module.finBasis ℂ V.inertiaInvariantsKerMonodromy
  refine ⟨(LinearMap.toMatrix bas bas T).charpolyRev, Matrix.eval_charpolyRev, fun s => ?_⟩
  set z := (x.q : ℂ) ^ (-s)
  have hst' : ∀ a ∈ V.inertiaInvariantsKerMonodromy, (1 - z • V.ρ Φ).mulVecLin a ∈ V.inertiaInvariantsKerMonodromy := fun a ha => by
    simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    exact V.inertiaInvariantsKerMonodromy.sub_mem ha (V.inertiaInvariantsKerMonodromy.smul_mem _ (hst a ha))
  have hres : (1 - z • V.ρ Φ).mulVecLin.restrict hst' = 1 - z • T := by
    ext a : 2
    simp [T]
    rfl
  have hmat : LinearMap.toMatrix bas bas (1 - z • T) = 1 - z • LinearMap.toMatrix bas bas T := by
    ext i j
    simp [LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [WD.WeilDeligneLFactorInv, LocalCorrespondence.detOn, dif_pos hst', hres, ← LinearMap.det_toMatrix bas, hmat,
    ← Polynomial.coe_evalRingHom, Matrix.charpolyRev, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij] <;> ring

end ArtinGaloisProofs.GammaDeterminesLEpsilon

namespace ArtinGalois.EL
open ArtinGaloisProofs.GammaDeterminesLEpsilon

theorem weilRepFourthReduction_holds : WeilRepFourthReduction := by
  rintro ⟨-, hmono, -⟩ ⟨h21, -, -⟩ a ε r hL x D n m U U' V V' Φ hU hV hdU hdV hΦ heq
  have hq1 := ArtinGaloisProofs.SmallParameterLocalFactorBounds.q_one_lt x
  have hq : (x.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨b, f, hb, hε⟩ := (hmono a ε r hL x D n U Φ hΦ).1
  obtain ⟨b', f', hb', hε'⟩ := (hmono a ε r hL x D m V Φ hΦ).1
  obtain ⟨P, hP, lP⟩ := exists_polynomial_eval_zero_one_Linv_eq U Φ
  obtain ⟨P', hP', lP'⟩ := exists_polynomial_eval_zero_one_Linv_eq U' Φ
  obtain ⟨Q, hQ, lQ⟩ := exists_polynomial_eval_zero_one_Linv_eq V Φ
  obtain ⟨Q', hQ', lQ'⟩ := exists_polynomial_eval_zero_one_Linv_eq V' Φ
  have hsurj : ∀ z : ℂ, z ≠ 0 → ∃ s : ℂ, (x.q : ℂ) ^ (-s) = z := fun z hz => by
    refine ⟨-(Complex.log z / Complex.log (x.q : ℂ)), ?_⟩
    have hlog : Complex.log (x.q : ℂ) ≠ 0 := by
      rw [← Complex.natCast_log]
      exact_mod_cast (Real.log_pos (by exact_mod_cast hq1)).ne'
    rw [neg_neg, Complex.cpow_def_of_ne_zero hq, mul_div_cancel₀ _ hlog, Complex.exp_log hz]
  set c : ℂ := (x.q : ℂ)⁻¹
  have hc : c ≠ 0 := inv_ne_zero hq
  have hrefl : ∀ s : ℂ, (x.q : ℂ) ^ (-(1 - s)) = c / (x.q : ℂ) ^ (-s) := fun s => by
    rw [show -(1 - s) = -1 - -s by ring, Complex.cpow_sub _ _ hq, Complex.cpow_neg_one]
  have hm : ∀ (g : ℤ) (s : ℂ), (x.q : ℂ) ^ (-((g : ℂ) * s)) = ((x.q : ℂ) ^ (-s)) ^ g := fun g s => by
    rw [← mul_neg, Complex.cpow_int_mul]
  have dU : ∀ z, z ≠ 0 → P.eval z = 0 → P'.eval (c / z) ≠ 0 := fun z hz h => by
    obtain ⟨s, rfl⟩ := hsurj z hz
    rw [← hrefl, ← lP']
    exact h21 x n U U' Φ s hU hdU hΦ ((lP s).trans h)
  have dV : ∀ z, z ≠ 0 → Q.eval z = 0 → Q'.eval (c / z) ≠ 0 := fun z hz h => by
    obtain ⟨s, rfl⟩ := hsurj z hz
    rw [← hrefl, ← lQ']
    exact h21 x m V V' Φ s hV hdV hΦ ((lQ s).trans h)
  have E : ∀ z, z ≠ 0 → b * z ^ f * P.eval z * Q'.eval (c / z) = b' * z ^ f' * Q.eval z * P'.eval (c / z) := fun z hz => by
    obtain ⟨s, rfl⟩ := hsurj z hz
    have h := heq s
    rwa [hε, hε', hm, hm, lP, lQ, lP', lQ', hrefl] at h
  have e1 : P = Q := eq_of_gamma hc hb hb' hP hQ dU dV E
  have e2 : P' = Q' := by
    refine eq_of_gamma (f := -f') (f' := -f) (P' := P) (Q' := Q) hc (mul_ne_zero hb' (zpow_ne_zero f' hc))
      (mul_ne_zero hb (zpow_ne_zero f hc)) hP' hQ' (fun z hz h h' => ?_) (fun z hz h h' => ?_) fun z hz => ?_
    · exact dU _ (div_ne_zero hc hz) h' (by rwa [div_div_cancel₀ hc])
    · exact dV _ (div_ne_zero hc hz) h' (by rwa [div_div_cancel₀ hc])
    · have h := E (c / z) (div_ne_zero hc hz)
      rw [div_div_cancel₀ hc, div_eq_mul_inv c z, mul_zpow, mul_zpow, inv_zpow' z, inv_zpow' z, ← div_eq_mul_inv c z] at h
      linear_combination -h
  subst e1 e2
  have hne : P * rev c P' ≠ 0 := by
    refine mul_ne_zero (fun h => by simp [h] at hP) fun h => ?_
    have h0 : P'.reverse = 0 := by
      have h1 := congrArg (fun A : Polynomial ℂ => A.comp (Polynomial.C c * Polynomial.X)) h
      simpa [rev, Polynomial.comp_assoc, ← mul_assoc, ← map_mul, hc] using h1
    simp [Polynomial.reverse_eq_zero.1 h0] at hP'
  have e3 : Polynomial.C b * Polynomial.X ^ (f - min f f').toNat * (P * rev c P')
      = Polynomial.C b' * Polynomial.X ^ (f' - min f f').toNat * (P * rev c P') :=
    poly_eq fun z hz => by
      rw [Polynomial.eval_mul, rev_eval hc hz]
      linear_combination (z / c) ^ P'.natDegree * E z hz
  intro s
  refine ⟨by rw [lP, lQ], by rw [lP', lQ'], ?_⟩
  rw [hε, hε', hm, hm]
  have e4 := congrArg (Polynomial.eval ((x.q : ℂ) ^ (-s))) (mul_right_cancel₀ hne e3)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at e4
  have hz : (x.q : ℂ) ^ (-s) ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hq]
  generalize (x.q : ℂ) ^ (-s) = z at e4 hz ⊢
  have e : ∀ g : ℤ, min f f' ≤ g → z ^ g = z ^ min f f' * z ^ (g - min f f').toNat := fun g hg => by
    rw [← zpow_natCast, ← zpow_add₀ hz, Int.toNat_of_nonneg (by omega), add_sub_cancel]
  rw [e f (min_le_left _ _), e f' (min_le_right _ _)]
  linear_combination z ^ min f f' * e4

end ArtinGalois.EL
