import Gln.AbelianVarieties.MumfordTate.TateForms.Statements.AbelianFamily.ArithmeticLemmas

noncomputable section
namespace MumfordTateTateForms.LG

open Polynomial

theorem exists_padicAlgCl_eq_of_isIntegral (p : ℕ) [Fact p.Prime] (y : ℂ_[p]) (hy : IsIntegral ℚ_[p] y) :
    ∃ z : PadicAlgCl p, algebraMap (PadicAlgCl p) ℂ_[p] z = y := by
  have hroots := roots_map_of_injective_of_card_eq_natDegree
    (algebraMap (PadicAlgCl p) ℂ_[p]).injective
    (IsAlgClosed.card_roots_eq_natDegree
      (p := (minpoly ℚ_[p] y).map (algebraMap ℚ_[p] (PadicAlgCl p))))
  have hmap : ((minpoly ℚ_[p] y).map (algebraMap ℚ_[p] (PadicAlgCl p))).map
      (algebraMap (PadicAlgCl p) ℂ_[p]) = (minpoly ℚ_[p] y).map (algebraMap ℚ_[p] ℂ_[p]) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hmem : y ∈ ((minpoly ℚ_[p] y).map (algebraMap ℚ_[p] ℂ_[p])).roots := by
    rw [mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hy)), IsRoot, eval_map,
      ← aeval_def, minpoly.aeval]
  rw [← hmap, ← hroots, Multiset.mem_map] at hmem
  obtain ⟨z, -, hz⟩ := hmem
  exact ⟨z, hz⟩

theorem padicComplex_norm_le_one_iff_minpoly_coeff (p : ℕ) [Fact p.Prime] (y : ℂ_[p]) (hy : IsIntegral ℚ_[p] y) :
    ‖y‖ ≤ 1 ↔ ∀ n, ‖(minpoly ℚ_[p] y).coeff n‖ ≤ 1 := by
  obtain ⟨z, rfl⟩ := exists_padicAlgCl_eq_of_isIntegral p y hy
  have h1 : ‖algebraMap (PadicAlgCl p) ℂ_[p] z‖ = spectralValue (minpoly ℚ_[p] z) := by
    rw [← PadicComplex.coe_eq, PadicComplex.norm_extends, ← PadicAlgCl.spectralNorm_eq]
    rfl
  rw [h1, minpoly.algebraMap_eq (algebraMap (PadicAlgCl p) ℂ_[p]).injective z]
  exact spectralValue_le_one_iff (minpoly.monic (Algebra.IsIntegral.isIntegral z))

theorem sepSet (p : ℕ) [Fact p.Prime] (k : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] k] (m : ℕ) :
    ∃ A : Finset ℂ_[p], A.card = p ^ (Module.finrank ℚ_[p] k * m) ∧ (∀ a ∈ A, a ∈ k ∧ ‖a‖ ≤ 1) ∧
      ∀ a ∈ A, ∀ b ∈ A, ‖a - b‖ ≤ ((p : ℝ) ^ m)⁻¹ → a = b := by
  classical
  letI : Algebra ℤ_[p] k := ((algebraMap ℚ_[p] k).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  haveI : IsScalarTower ℤ_[p] ℚ_[p] k := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hint : ∀ y : k, IsIntegral ℚ_[p] (y : ℂ_[p]) := fun y =>
    IntermediateField.isIntegral_iff.mp (Algebra.IsIntegral.isIntegral y)
  have hA : ∀ y : k, ‖(y : ℂ_[p])‖ ≤ 1 → IsIntegral ℤ_[p] y := by
    intro y hy
    have hc := (padicComplex_norm_le_one_iff_minpoly_coeff p _ (hint y)).mp hy
    rw [← IntermediateField.minpoly_eq] at hc
    have hl : minpoly ℚ_[p] y ∈ Polynomial.lifts (algebraMap ℤ_[p] ℚ_[p]) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨_, hc n⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl
      (minpoly.monic (Algebra.IsIntegral.isIntegral y))
    refine ⟨q, hqm, ?_⟩
    rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] k, ← Polynomial.eval₂_map, hq,
      ← Polynomial.aeval_def, minpoly.aeval]
  have hB : ∀ y : k, IsIntegral ℤ_[p] y → ‖(y : ℂ_[p])‖ ≤ 1 := by
    intro y hy
    rw [padicComplex_norm_le_one_iff_minpoly_coeff p _ (hint y), ← IntermediateField.minpoly_eq,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p] hy]
    intro n
    rw [Polynomial.coeff_map]
    exact PadicInt.norm_le_one _
  have hpC : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap', Padic.norm_p]
  haveI : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  haveI : Module.IsTorsionFree ℤ_[p] k := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (show Function.Injective ((algebraMap ℚ_[p] k) ∘ (algebraMap ℤ_[p] ℚ_[p])) from
      (algebraMap ℚ_[p] k).injective.comp (IsFractionRing.injective ℤ_[p] ℚ_[p]))
  set C := integralClosure ℤ_[p] k
  haveI : Module.Free ℤ_[p] C := IsIntegralClosure.module_free ℤ_[p] ℚ_[p] k C
  haveI : Module.Finite ℤ_[p] C := IsIntegralClosure.finite ℤ_[p] ℚ_[p] k C
  have hrank : Module.finrank ℤ_[p] C = Module.finrank ℚ_[p] k :=
    IsIntegralClosure.rank ℤ_[p] ℚ_[p] k C
  let bs : Module.Basis (Fin (Module.finrank ℚ_[p] k)) ℤ_[p] C :=
    Module.finBasisOfFinrankEq ℤ_[p] C hrank
  let v : (Fin (Module.finrank ℚ_[p] k) → Fin (p ^ m)) → C :=
    fun x => bs.equivFun.symm (fun i => ((x i : ℕ) : ℤ_[p]))
  have key : ∀ x x', ‖((v x : k) : ℂ_[p]) - ((v x' : k) : ℂ_[p])‖ ≤ ((p : ℝ) ^ m)⁻¹ →
      x = x' := by
    intro x x' hxx
    set d : C := v x - v x' with hd_def
    have hd : ((d : k) : ℂ_[p]) = ((v x : k) : ℂ_[p]) - ((v x' : k) : ℂ_[p]) := by
      simp [d]
    have hpk : (p : k) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    set y : k := ((p : k) ^ m)⁻¹ * (d : k) with hy_def
    have hyC : ((y : k) : ℂ_[p]) = ((p : ℂ_[p]) ^ m)⁻¹ * ((d : k) : ℂ_[p]) := by
      simp [y]
    have hy : ‖(y : ℂ_[p])‖ ≤ 1 := by
      rw [hyC, norm_mul, norm_inv, norm_pow, hpC, hd, inv_pow, inv_inv]
      have hpos : (0 : ℝ) < (p : ℝ) ^ m := by
        have := (Fact.out : p.Prime).pos
        positivity
      calc (p : ℝ) ^ m * ‖((v x : k) : ℂ_[p]) - ((v x' : k) : ℂ_[p])‖
          ≤ (p : ℝ) ^ m * ((p : ℝ) ^ m)⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hpos.ne'
    let c : C := ⟨y, hA y hy⟩
    have hdc : d = ((p : ℤ_[p]) ^ m) • c := by
      apply Subtype.ext
      change (d : k) = ((p : ℤ_[p]) ^ m) • y
      rw [Algebra.smul_def, map_pow, map_natCast, hy_def, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hpk), one_mul]
    have hcoord := congrArg bs.equivFun hdc
    rw [map_smul, hd_def, map_sub] at hcoord
    simp only [v, LinearEquiv.apply_symm_apply] at hcoord
    funext i
    have hi := congrFun hcoord i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
    have hz : ‖((((x i : ℕ) : ℤ) - ((x' i : ℕ) : ℤ) : ℤ) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
      push_cast
      rw [hi, norm_mul, norm_pow, PadicInt.norm_p]
      calc ((p : ℝ)⁻¹) ^ m * ‖bs.equivFun c i‖ ≤ ((p : ℝ)⁻¹) ^ m * 1 := by
            gcongr
            exact PadicInt.norm_le_one _
        _ = (p : ℝ) ^ (-(m : ℤ)) := by rw [mul_one, zpow_neg, zpow_natCast, inv_pow]
    replace hz := PadicInt.norm_int_le_pow_iff_dvd.mp hz
    have h1 := (x i).isLt
    have h2 := (x' i).isLt
    have hN : (p : ℤ) ^ m = ((p ^ m : ℕ) : ℤ) := by push_cast; ring
    rw [hN] at hz
    have h0 := Int.eq_zero_of_abs_lt_dvd hz (by rw [abs_lt]; constructor <;> omega)
    exact Fin.ext (by omega)
  refine ⟨Finset.univ.image (fun x => ((v x : k) : ℂ_[p])), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun x x' h => key x x' (by
      rw [h, sub_self, norm_zero]
      positivity)), Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      ← pow_mul, mul_comm]
  · intro a ha
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨(v x : k).2, hB _ (v x).2⟩
  · intro a ha b hb hab
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨x', -, rfl⟩ := Finset.mem_image.mp hb
    rw [key x x' hab]

end MumfordTateTateForms.LG
