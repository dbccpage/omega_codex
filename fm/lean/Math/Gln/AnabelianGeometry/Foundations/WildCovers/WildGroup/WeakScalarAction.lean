import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.StatementWithoutWeilPairing
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.MatrixLogarithm
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.ScalarAction

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

section ScalarLogarithmNontrivial
variable {p : ℕ} [Fact p.Prime] {g : ℕ}

theorem exists_log_scalar_of_ne_one (hp2 : p ≠ 2) (R M A : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (hR : R = 1 + (p : ℤ_[p]) • M)
    (hA : ∀ n, 1 ≤ n → ∃ M' : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p],
      R ^ (p ^ n) = 1 + (p : ℤ_[p]) ^ n • A + (p : ℤ_[p]) ^ (2 * n) • M')
    (V : Submodule (PadicAlgCl p) (Fin g × Bool → PadicAlgCl p))
    (al : PadicAlgCl p) (hal : al ≠ 1)
    (hV : ∀ v ∈ V, PadicAlgClMatrix R *ᵥ v = al • v) :
    ∃ c : ℤ_[p], c ≠ 0 ∧ ∀ u, L9_ext u ∈ V → A *ᵥ u = c • u := by
  by_cases hW : ∃ u, L9_ext u ∈ V ∧ u ≠ 0
  swap
  · push Not at hW
    refine ⟨1, one_ne_zero, fun u hu => ?_⟩
    rw [hW u hu, Matrix.mulVec_zero, smul_zero]
  obtain ⟨u0, hu0V, hu0⟩ := hW
  obtain ⟨i0, hi0, hdiv⟩ := exists_coord_dvd_forall_padicInt u0 hu0
  obtain ⟨d, rfl⟩ := exists_scalar_eq_one_add_prime_mul R M hR V al hV u0 hu0V i0 hi0 hdiv
  set t : ℤ_[p] := 1 + (p : ℤ_[p]) * d with ht
  have hpow : ∀ (N : ℕ) u, L9_ext u ∈ V → (R ^ N) *ᵥ u = t ^ N • u :=
    fun N u hu => pow_mulVec_eq_pow_smul_of_scalar R V t hV N u hu
  have hK : ∀ u, L9_ext u ∈ V → ∀ w, L9_ext w ∈ V → ∀ i j,
      (A *ᵥ u) i * w j = (A *ᵥ w) j * u i := by
    intro u hu w hw i j
    refine mulVec_cross_eq_of_eigen_congruence A (fun n => t ^ (p ^ n)) u w (fun n hn => ?_) i j
    obtain ⟨M', hM'⟩ := hA n hn
    exact ⟨M', by rw [← hM']; exact hpow _ u hu, by rw [← hM']; exact hpow _ w hw⟩
  obtain ⟨c, hc⟩ := dvd_mulVec_apply_of_forall_dvd u0 (u0 i0) hdiv A i0
  refine ⟨c, ?_, fun w hw => ?_⟩
  · rintro rfl
    refine not_forall_pow_dvd_pow_sub_one hp2 t d ht ?_ ?_
    · intro h1
      apply hal
      rw [h1]
      simp
    · intro n hn
      obtain ⟨M', hM'⟩ := hA n hn
      have hu := hpow (p ^ n) u0 hu0V
      rw [hM'] at hu
      have e := coord_eq_of_mulVec_eq_smul A M' n _ u0 hu i0
      obtain ⟨e', he'⟩ := dvd_mulVec_apply_of_forall_dvd u0 (u0 i0) hdiv M' i0
      rw [hc, he'] at e
      refine ⟨e', ?_⟩
      apply mul_left_cancel₀ hi0
      linear_combination -e
  · funext j
    have := hK w hw u0 hu0V j i0
    rw [hc] at this
    rw [Pi.smul_apply, smul_eq_mul]
    apply mul_right_cancel₀ hi0
    linear_combination this


end ScalarLogarithmNontrivial

theorem primitiveScalarLogOfScalar_holds : PrimitiveScalarLogOfScalar := by
  intro p _ g k _ ρ q m Dt ζ hp2 hSS
  obtain ⟨h, ⟨M, hM⟩, al, hal, hV⟩ := hSS
  obtain ⟨A, hA⟩ := padicMatrixLogarithm_holds p (Fin g × Bool) M
  refine ⟨h, A, ⟨⟨M, hM⟩, fun n hn => ?_⟩, ?_⟩
  · obtain ⟨M', hM'⟩ := hA n hn
    exact ⟨M', by rw [map_pow, hM, hM']⟩
  · exact exists_log_scalar_of_ne_one hp2 (ρ h) M A hM (fun n hn => by rw [hM]; exact hA n hn) _ al hal hV

end Y
end PadicSections
