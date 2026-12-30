import Gln.AutomorphicForms.GeneralLinear.MatrixZetaIntegrals.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.QuadraticCharacters.NormCharacterProductFormula

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixZetaHeckeCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.DirichletNormCharacter

variable {k : Type} [Field k] [NumberField k]

theorem even_abs (m : ℕ) (χ : DirichletCharacter ℂ m) (he : χ.Even) (n : ℤ) :
    χ ((n.natAbs : ℕ) : ZMod m) = χ ((n : ℤ) : ZMod m) := by
  rcases Int.natAbs_eq n with h | h
  · conv_rhs => rw [h, Int.cast_natCast]
  · conv_rhs => rw [h, Int.cast_neg, Int.cast_natCast, ← neg_one_mul, map_mul, he, one_mul]

theorem norm_lin (c : ℤ) (w : 𝓞 k) :
    ∃ d : ℤ, Algebra.norm ℤ (1 + c • w) = 1 + c * Algebra.trace ℤ (𝓞 k) w + c ^ 2 * d := by
  have b := RingOfIntegers.basis k
  rw [Algebra.norm_eq_matrix_det b, map_add, map_one, map_smul, Matrix.det_one_add_smul, Algebra.trace_eq_matrix_trace b]
  exact ⟨Polynomial.eval c (1 + Polynomial.X • ((Algebra.leftMulMatrix b) w).map ⇑Polynomial.C).det.divX.divX, by ring⟩

theorem keyE (m : ℕ) (hm : m ≠ 0) (χ : DirichletCharacter ℂ m) (he : χ.Even) (ξ : k) (h0 : ξ ≠ 0)
    (hS : ∀ v : Pl k, (m : 𝓞 k) ∈ v.asIdeal → v.valuation k (ξ - 1) ≤ v.valuation k (m : k)) :
    ∏ᶠ v : Pl k, (χ ((Ideal.absNorm v.asIdeal : ℕ) : ZMod m) : ℂ) ^ (-WithZero.log (v.valuation k ξ)) = 1 := by
  by_cases hm1 : m = 1
  · subst hm1
    have : ∀ a : ZMod 1, χ a = 1 := fun a => by rw [Subsingleton.elim a 1, map_one]
    simp [this]
  have hv1 : ∀ v : Pl k, (m : 𝓞 k) ∈ v.asIdeal → v.valuation k ξ = 1 := by
    intro v hv
    have h1 : v.valuation k (ξ - 1) < 1 :=
      lt_of_le_of_lt (hS v hv) (by rw [val_nat]; exact (v.valuation_lt_one_iff_mem _).mpr hv)
    have := Valuation.map_one_add_of_lt _ h1
    rwa [add_sub_cancel] at this
  obtain ⟨x, y, w, hxy, hy⟩ := exists_den m ξ fun v hv => (hv1 v hv).le
  have hNy : ((Algebra.norm ℤ y : ℤ) : ZMod m) = 1 := by
    rw [norm_congr m y 1 w hy, map_one, Int.cast_one]
  have hUy := abs_unit m _ hNy
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [Algebra.norm_zero, Int.natAbs_zero, Nat.cast_zero, isUnit_zero_iff] at hUy
    have : ((1 : ℕ) : ZMod m) = 0 := by rw [Nat.cast_one]; exact hUy.symm
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hm1 (Nat.dvd_one.mp this)
  have hyk : algebraMap (𝓞 k) k y ≠ 0 := by simpa using hy0
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hxy
    exact (mul_ne_zero hyk h0) hxy.symm
  have hmk : (m : k) ≠ 0 := Nat.cast_ne_zero.mpr hm
  obtain ⟨w', hw'⟩ : ∃ w' : 𝓞 k, x = y + m * w' := by
    have hle : ∀ v : Pl k, v.valuation k (algebraMap (𝓞 k) k (x - y) / (m : k)) ≤ 1 := by
      intro v
      have hvm : v.valuation k (m : k) ≠ 0 := (Valuation.ne_zero_iff _).mpr hmk
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr hvm)]
      by_cases hv : (m : 𝓞 k) ∈ v.asIdeal
      · have : algebraMap (𝓞 k) k (x - y) = algebraMap (𝓞 k) k y * (ξ - 1) := by rw [map_sub, hxy]; ring
        rw [this, map_mul]
        calc _ ≤ 1 * v.valuation k (ξ - 1) := mul_le_mul_left (v.valuation_le_one y) _
          _ ≤ _ := by rw [one_mul]; exact hS v hv
      · have : v.valuation k (m : k) = 1 := by
          rw [val_nat]
          exact le_antisymm (v.valuation_le_one _) (not_lt.mp fun hh => hv ((v.valuation_lt_one_iff_mem _).mp hh))
        rw [this]; exact v.valuation_le_one _
    obtain ⟨w', hw'⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one k _ hle
    refine ⟨w', ?_⟩
    apply FaithfulSMul.algebraMap_injective (𝓞 k) k
    rw [map_add, map_mul, hw', map_natCast, map_sub]
    field_simp
    ring
  have hNxy := norm_congr m x y w' hw'
  have hab : χ (((Algebra.norm ℤ x).natAbs : ℕ) : ZMod m) = χ (((Algebra.norm ℤ y).natAbs : ℕ) : ZMod m) := by
    rw [even_abs m χ he, even_abs m χ he, hNxy]
  obtain ⟨fx, px⟩ := prod_int m χ x hx0
  obtain ⟨fy, py⟩ := prod_int m χ y hy0
  have hpt : ∀ v : Pl k, (χ ((Ideal.absNorm v.asIdeal : ℕ) : ZMod m) : ℂ) ^ (-WithZero.log (v.valuation k ξ)) =
      F m χ v.asIdeal ^ cnt v x / F m χ v.asIdeal ^ cnt v y := by
    intro v
    rw [ord_div v ξ x y hx0 hy0 hxy]
    show F m χ v.asIdeal ^ _ = _
    by_cases hF : F m χ v.asIdeal = 0
    · have hv : (m : 𝓞 k) ∈ v.asIdeal := by
        by_contra hv
        exact ((unit_norm m v hv).map χ).ne_zero hF
      have hyv : y ∉ v.asIdeal := by
        intro hh
        apply v.isPrime.ne_top
        rw [Ideal.eq_top_iff_one]
        have : (1 : 𝓞 k) = y - m * w := by rw [hy]; ring
        rw [this]
        exact v.asIdeal.sub_mem hh (v.asIdeal.mul_mem_right _ hv)
      have c0 := cnt_zero v y hy0 hyv
      have hh := ord_div v ξ x y hx0 hy0 hxy
      rw [hv1 v hv, WithZero.log_one, c0] at hh
      have c1 : cnt v x = 0 := by push_cast at hh; omega
      rw [c0, c1]; simp
    · rw [zpow_sub₀ hF, zpow_natCast, zpow_natCast]
  rw [finprod_congr hpt, finprod_div_distrib fx fy, px, py, hab]
  exact div_self (hUy.map χ).ne_zero

end GeneralLinearForms.Proofs₂.MatrixZetaHeckeCharacter
