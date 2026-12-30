import Gln.ArtinConjecture.GaloisFields.PadicGroups.BorelCoinvariants.OccurringCharacters
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BorelFunctionalGoodOrdering
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGalois.PrincipalSeriesJacquet ArtinGaloisProofs.JacquetOperatorsCommute ArtinGaloisProofs.GenEigenPartAdditive SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.Sph
variable {x : LocalCorrespondence.LF} {n : ℕ} {σ : LocalCorrespondence.Irr x n} {i : ℕ} {χ : x.K →*₀ ℂ}

theorem pair_side {a b : Fin n} (hab : b.val = a.val + 1) (h : a.val < i ↔ b.val < i) : Side i (ff hab) := by
  have key : ∀ j, ff hab j = a ∨ ff hab j = b := fun j => (exists_ff_eq_iff hab _).1 ⟨j, rfl⟩
  intro p q
  rcases key p with hp | hp <;> rcases key q with hq | hq <;> rw [hp, hq]
  · exact h
  · exact h.symm

theorem finite_alg : Finite (TorusCoinvariantAlgebra σ i χ →ₐ[ℂ] ℂ) := by
  have := finiteDimensional_borelCoinvariants σ
  have : Module.Finite ℂ (Module.End ℂ (BorelCoinvariantModule σ)) := inferInstance
  have : Module.Finite ℂ (TorusCoinvariantAlgebra σ i χ) := Module.Finite.of_injective (TorusCoinvariantAlgebra σ i χ).val.toLinearMap Subtype.val_injective
  have : Module.Finite ℂ ((TorusCoinvariantAlgebra σ i χ) →ₗ[ℂ] ℂ) :=
    (inferInstance : Module.Finite ℂ ((Subalgebra.toSubmodule (TorusCoinvariantAlgebra σ i χ)) →ₗ[ℂ] ℂ))
  exact (linearIndependent_algHom_toLinearMap ℂ (TorusCoinvariantAlgebra σ i χ) ℂ).finite

theorem best {y : JacquetModuleOfRep σ.π i} (hy : IsCompactLeviFixed σ χ y) (h0 : jacquetToBorelCoinvariants σ i y ≠ 0) :
    ∃ ψ : TorusCoinvariantAlgebra σ i χ →ₐ[ℂ] ℂ, CharacterOccursAt (TorusCoinvariantAlgebra σ i χ) (jacquetToBorelCoinvariants σ i y) ψ ∧
      ∀ k l : Fin n, k ≤ l → (k.val < i ↔ l.val < i) → ‖cv ψ l‖ ≤ ‖cv ψ k‖ := by
  have := finiteDimensional_borelCoinvariants σ
  have := finite_alg (σ := σ) (i := i) (χ := χ)
  let Φ : (TorusCoinvariantAlgebra σ i χ →ₐ[ℂ] ℂ) → ℝ := fun ψ => ∑ k : Fin n, ((n : ℝ) - k.val) * ‖cv ψ k‖
  obtain ⟨ψ, hψ, hmax⟩ := Set.exists_max_image {ψ | CharacterOccursAt (TorusCoinvariantAlgebra σ i χ) (jacquetToBorelCoinvariants σ i y) ψ} Φ (Set.toFinite _)
    (exists_characterOccursAt (mul_comm_of_mem_RA σ i χ) h0)
  refine ⟨ψ, hψ, ?_⟩
  have hq1 : 1 < qv x.v := one_lt_residueCard₇ x.v
  have adj : ∀ a b : Fin n, b.val = a.val + 1 → (a.val < i ↔ b.val < i) → ‖cv ψ b‖ ≤ ‖cv ψ a‖ := by
    intro a b hab hs
    have hne : a ≠ b := by rw [Ne, Fin.ext_iff]; omega
    have hN : ModulusExponent a = ModulusExponent b + 2 := by simp only [ModulusExponent, hab]; push_cast; ring
    have hzp : sq x ^ ModulusExponent a = sq x ^ ModulusExponent b * (qv x.v : ℂ) := by
      rw [hN, zpow_add₀ sq_ne, ← sq_mul]; congr 1; exact zpow_two _
    rcases eigenvalue_eq_or_swapped_character_occurs hab (pair_side hab hs) hy hψ with e | ⟨ψ', h', ea, eb, eo⟩
    · rw [cv, cv, e, hzp, norm_mul, norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (norm_nonneg _) ?_) (norm_nonneg _)
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hq1.le.trans (le_abs_self _)
    · have hq0 : (qv x.v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (residueCard_pos₃ x.v).ne'
      have ca : cv ψ' a = cv ψ b := by
        rw [cv, cv, ea, hzp]; field_simp
      have cb : cv ψ' b = cv ψ a := by
        rw [cv, cv, eb, hzp]; ring
      have co : ∀ k, k ≠ a → k ≠ b → cv ψ' k = cv ψ k := fun k h1 h2 => by rw [cv, cv, eo k h1 h2]
      have hΦ := hmax ψ' h'
      have split : ∀ φ : TorusCoinvariantAlgebra σ i χ →ₐ[ℂ] ℂ, Φ φ = ((n : ℝ) - a.val) * ‖cv φ a‖ + (((n : ℝ) - b.val) * ‖cv φ b‖ +
          ∑ k ∈ (univ.erase a).erase b, ((n : ℝ) - k.val) * ‖cv φ k‖) := fun φ => by
        rw [Finset.add_sum_erase _ (fun k : Fin n => ((n : ℝ) - k.val) * ‖cv φ k‖) (show b ∈ univ.erase a by simp [hne.symm]),
          Finset.add_sum_erase _ (fun k : Fin n => ((n : ℝ) - k.val) * ‖cv φ k‖) (Finset.mem_univ a)]
      rw [split, split, ca, cb, Finset.sum_congr rfl fun k hk => by
        rw [co k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk)]] at hΦ
      have : (b.val : ℝ) = a.val + 1 := by exact_mod_cast hab
      rw [this] at hΦ
      nlinarith
  intro k l hkl hs
  obtain ⟨d, hd⟩ : ∃ d, l.val = k.val + d := ⟨l.val - k.val, by have := Fin.le_def.1 hkl; omega⟩
  induction d generalizing l with
  | zero => rw [show l = k from Fin.ext hd]
  | succ d ih =>
    let l' : Fin n := ⟨k.val + d, by omega⟩
    have h1 : k.val < i ↔ l'.val < i := by simp only [l']; omega
    exact (adj l' l (by simp only [l']; omega) (h1.symm.trans hs)).trans (ih l' (Fin.le_def.2 (by simp [l'])) h1 rfl)

theorem borel_fun {y : JacquetModuleOfRep σ.π i} {ψ : TorusCoinvariantAlgebra σ i χ →ₐ[ℂ] ℂ} (h : CharacterOccursAt (TorusCoinvariantAlgebra σ i χ) (jacquetToBorelCoinvariants σ i y) ψ) :
    ∃ Λ : σ.V →ₗ[ℂ] ℂ, Λ ≠ 0 ∧ BorelFun σ (OccurringCharacter ψ) Λ := by
  have := finiteDimensional_borelCoinvariants σ
  obtain ⟨φ, h0, hφ⟩ := functional (mul_comm_of_mem_RA σ i χ) h
  refine ⟨φ.comp (cvU σ.π).mkQ, fun e => h0 (Submodule.linearMap_qext _ (by simpa using e)), fun b a hb => ?_⟩
  have hd : ∀ k, b.val k k ≠ 0 := by
    have hu := (Matrix.isUnit_iff_isUnit_det _).1 b.isUnit
    rw [Matrix.det_of_upperTriangular hb] at hu
    exact fun k => Finset.prod_ne_zero_iff.1 hu.ne_zero k (Finset.mem_univ k)
  let d : Fin n → x.Kˣ := fun k => Units.mk0 _ (hd k)
  let u := (dd d)⁻¹ * b
  have hu : IsUpperUnitriangularMatrix₅ u.val := by
    have e : u.val = diagonal (fun k => ((d k)⁻¹ : x.Kˣ).val) * b.val := by
      rw [Units.val_mul, ← map_inv, diagonalGL_val₅]; rfl
    refine ⟨fun k => ?_, fun k l hkl => ?_⟩
    · rw [e, diagonal_mul, Units.val_inv_eq_inv_val]; exact inv_mul_cancel₀ (hd k)
    · rw [e, diagonal_mul, hb hkl, mul_zero]
  have e0 : (Submodule.Quotient.mk (σ.π u a) : BorelCoinvariantModule σ) = Submodule.Quotient.mk a :=
    (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨u, a, hu, rfl⟩)
  have ew : normalisedBorelCharacter (OccurringCharacter ψ) b = th ψ d := by
    rw [← Finset.univ_prod_mulSingle d, map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hN : ((n : ℂ) - 1 - 2 * (k.val : ℂ)) = ((ModulusExponent k : ℤ) : ℂ) := by simp only [ModulusExponent]; push_cast; rfl
    rw [cK, dif_pos (hd k), Cs_apply, hN, norm_zpow_cpow (norm_nonneg _), mul_assoc, Units.val_mk0,
      ← zpow_add₀ (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (norm_pos_iff.2 (hd k)))), neg_add_cancel, zpow_zero,
      mul_one]
  show φ (Submodule.Quotient.mk (σ.π b a)) = _ * φ (Submodule.Quotient.mk a)
  rw [ew, show b = dd d * u from (mul_inv_cancel_left _ _).symm, map_mul, Module.End.mul_apply, ← D0_mk, e0]
  have key := hφ (TorusElement σ i χ d) (Submodule.Quotient.mk a)
  rw [show (TorusElement σ i χ d).1 = TwistedDiagonalAction σ i χ d from rfl, Dt_apply_eq_inv_character_smul, map_smul, smul_eq_mul] at key
  show φ (D0 σ d _) = χ (secondBlockDet i (dd d)) * ψ (TorusElement σ i χ d) * _
  rw [mul_assoc, ← key, mul_inv_cancel_left₀ (character_lowerBlockDet_diagonal_ne_zero d)]

end ArtinGaloisProofs.BorelFunctionalGoodOrdering
