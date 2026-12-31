import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.PeriodModule
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.RootOnDisc
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.Existence
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.Derivation
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.RootNearRootOfUnity
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HR
set_option linter.unusedSectionVars false

variable {l n : ℕ} [hl : Fact l.Prime] {F : Type} [Field F] {a : Fin n → Option F}

theorem norm_two (hl2 : l ≠ 2) : ‖(2 : ℂ_[l])‖ = 1 := by
  have h0 : ∀ N : ℕ, (((N : ℚ_[l]) : PadicAlgCl l) : ℂ_[l]) = (N : ℂ_[l]) := fun N => by norm_cast
  rw [show (2 : ℂ_[l]) = ((2 : ℕ) : ℂ_[l]) by norm_num, ← h0 2, PadicComplex.norm_extends,
    PadicAlgCl.norm_extends, Padic.norm_natCast_eq_one_iff]
  exact (Nat.coprime_primes hl.out Nat.prime_two).2 hl2

theorem norm_iota_two (ι : F →+* ℂ_[l]) (hl2 : l ≠ 2) : ‖ι 2‖ = 1 := by
  rw [map_ofNat]; exact norm_two hl2

def A4 (F : Type) [Field F] : Polynomial F := Polynomial.C 4 * Polynomial.X * (1 - Polynomial.X)

theorem A4_eval_half [CharZero F] : (A4 F).eval (1 / 2) = 1 := by
  simp [A4]; norm_num

theorem aeval_A4_sub_one [CharZero F] :
    Polynomial.aeval (tM l a) (A4 F) - 1 =
      -(algebraMap F (MarkedLineTower l a) 4 * (tM l a - algebraMap F (MarkedLineTower l a) (1 / 2)) ^ 2) := by
  simp only [A4, map_mul, map_sub, map_one, Polynomial.aeval_X, map_div₀, map_ofNat]
  ring

theorem vA [CharZero F] (ι : F →+* ℂ_[l]) (hl2 : l ≠ 2) (ρ : ℝ) (v : AbsoluteValue (MarkedLineTower l a) ℝ)
    (hGv : IsIrrationalGaussNorm ι (tM l a) (1 / 2) ρ v) : v (Polynomial.aeval (tM l a) (A4 F) - 1) = ρ ^ 2 := by
  have hρ0 := GaussPointRootOnDisc.radius_pos_of_gv hGv
  rw [aeval_A4_sub_one, AbsoluteValue.map_neg, map_mul, map_pow, (hGv.2.2 _).1, (hGv.2.2 _).2, sub_self, map_zero, norm_zero,
    max_eq_left hρ0.le]
  have h4 : ‖ι 4‖ = 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, norm_mul, norm_iota_two ι hl2, one_mul]
  rw [h4, one_mul]

theorem q0 {u p : Fin 2 → F} {q : Fin 2 → MarkedLineTower l a} (hq : ∀ j, q j = cM l a (u j) * (tM l a - cM l a (p j)))
    (hu : u = ![1, -1]) (hp : p = ![0, 1]) : q 0 = tM l a := by
  rw [hq, hu, hp]; simp [← Sd4L_Set_A.alg_eq]

theorem q1 {u p : Fin 2 → F} {q : Fin 2 → MarkedLineTower l a} (hq : ∀ j, q j = cM l a (u j) * (tM l a - cM l a (p j)))
    (hu : u = ![1, -1]) (hp : p = ![0, 1]) : q 1 = 1 - tM l a := by
  rw [hq, hu, hp]; simp [← Sd4L_Set_A.alg_eq]

theorem exists_root_near_rootOfUnity_near_polynomial (hSr : GaussNormFirstEstimate) [IsAlgClosed F] [CharZero F] (ι : F →+* ℂ_[l]) (hl2 : l ≠ 2)
    (D : MarkedLineTower l a → MarkedLineTower l a) (hD : IsDerivationInT D) (ρ : ℝ) (v : AbsoluteValue (MarkedLineTower l a) ℝ)
    (hGv : IsIrrationalGaussNorm ι (tM l a) (1 / 2) ρ v) (m : ℕ) (hρ : ρ ^ 2 ≤ ((l : ℝ) ^ (m + 2))⁻¹)
    (W : MarkedLineTower l a) (hW : W ^ (l ^ m) = tM l a * (1 - tM l a)) (b1 : F) (hb1 : b1 ^ (l ^ m) = 4⁻¹) :
    IsPolynomialLimitWithDerivative (tM l a) (GaussPointDerivation.toDer D hD) v (W * (algebraMap F (MarkedLineTower l a) b1)⁻¹) ∧
    ∃ ζ : F, ζ ^ l ^ m = 1 ∧ v (W * (algebraMap F (MarkedLineTower l a) b1)⁻¹ - algebraMap F (MarkedLineTower l a) ζ) ≤ ((l : ℝ) ^ 2)⁻¹ ∧
      ∀ ε > (0 : ℝ), ∃ P : Polynomial F, P.eval (1 / 2) = ζ ∧
        v (W * (algebraMap F (MarkedLineTower l a) b1)⁻¹ - Polynomial.aeval (tM l a) P) ≤ ε := by
  obtain ⟨-, hroot⟩ := hSr l F (MarkedLineTower l a) ι (tM l a) (1 / 2) inferInstance (Sd4L_Set_A.t_transc a) ρ v
    (GaussPointDerivation.toDer D hD) hGv (GaussPointDerivation.toDer_t D hD)
  have hb0 : b1 ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_pos hl.out.pos m).ne'] at hb1
    exact (by norm_num : (4 : F)⁻¹ ≠ 0) hb1.symm
  have hbm : algebraMap F (MarkedLineTower l a) b1 ≠ 0 := (map_ne_zero _).mpr hb0
  have e1 : (W * (algebraMap F (MarkedLineTower l a) b1)⁻¹) ^ (l ^ m) = Polynomial.aeval (tM l a) (A4 F) := by
    rw [mul_pow, hW, inv_pow, ← map_pow, hb1]
    simp only [A4, map_mul, map_sub, map_one, Polynomial.aeval_X, map_inv₀, map_ofNat, inv_inv]
    ring
  have hv : v ((W * (algebraMap F (MarkedLineTower l a) b1)⁻¹) ^ (l ^ m) - 1) ≤ ((l : ℝ) ^ (m + 2))⁻¹ := by
    rw [e1, vA ι hl2 ρ v hGv]; exact hρ
  obtain ⟨hay, ζ, hζ1, hζ2, hζ3⟩ := hroot m _ (A4 F) e1 hv
  exact ⟨hay, ζ, hζ1, hζ2, fun ε hε => hζ3 ε hε A4_eval_half⟩

end PadicSections.G.RootNearRootOfUnity
