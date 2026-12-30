import Gln.ArtinConjecture.GaloisFields.PadicGroups.SplitPlaceTestFunctions.UnramifiedCharacter
import Gln.ArtinConjecture.GaloisFields.PadicGroups.ToralDimension.CongruenceSubgroups
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitUnramifiedTestFunctions
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis.HeckeMeanIdentity ArtinGaloisProofs.PrincipalSeriesFixedDimension
open ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace (conjugateMaximalCompactTestFunction phiNu cocharacterDiagonal casselmanShalikaValue₂ FamHyp)
variable {x : LocalCorrespondence.LF} {N : ℕ}

theorem v_le_one_iff {a : x.K} : Valued.v a ≤ 1 ↔ ‖a‖ ≤ 1 := (Valued.toNormedField.norm_le_one_iff).symm

theorem v_det_le {A : Matrix (Fin N) (Fin N) x.K} (h : EntriesValuationLe 1 A) : Valued.v A.det ≤ 1 := by
  rw [Matrix.det_apply]
  refine Valued.v.map_sum_le fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · rw [one_smul, map_prod]; exact Finset.prod_le_one' fun i _ => h _ _
  · rw [Units.neg_smul, one_smul, Valuation.map_neg, map_prod]; exact Finset.prod_le_one' fun i _ => h _ _

theorem integral_inv_of_valuation_det_eq_one {A : Matrix (Fin N) (Fin N) x.K} (h : EntriesValuationLe 1 A) (hd : Valued.v A.det = 1) : EntriesValuationLe 1 A⁻¹ := by
  intro i j
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, map_mul, Matrix.adjugate_apply]
  have hd0 : A.det ≠ 0 := fun h0 => by rw [h0, map_zero] at hd; exact zero_ne_one hd
  rw [Ring.inverse_eq_inv', map_inv₀, hd, inv_one, one_mul]
  refine v_det_le fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs
    · rw [map_one]
    · rw [map_zero]; exact zero_le'
  · exact h a b

theorem v_eq_one_of {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1) (hab : a * b = 1) : a = 1 :=
  le_antisymm ha (by
    calc (1 : WithZero (Multiplicative ℤ)) = a * b := hab.symm
      _ ≤ a * 1 := by gcongr
      _ = a := mul_one a)

theorem congruent_zero_of_mem_integralGL {g : x.G N} (hg : g ∈ RamanujanSelberg.KO x.v N) : IsPrincipalCongruent g.val 0 := by
  obtain ⟨h1, h2⟩ := mem_maximalCompact_iff_entriesValuationLe.1 hg
  have hd : Valued.v g.val.det = 1 := by
    refine v_eq_one_of (v_det_le h1) (v_det_le h2) ?_
    rw [← map_mul, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, map_one]
  refine ⟨fun i j => v_le_one_iff.1 (h1 i j), norm_one_iff.2 hd, fun i j => ?_⟩
  rw [Nat.cast_zero, neg_zero, zpow_zero, ← v_le_one_iff]
  exact (EntriesValuationLe.add h1 EntriesValuationLe.one.neg) i j |>.trans_eq' (by rw [sub_eq_add_neg])

theorem exists_mem_KO_val_eq_of_CongO_zero {M : Matrix (Fin N) (Fin N) x.K} (hM : IsPrincipalCongruent M 0) :
    ∃ g : x.G N, g ∈ RamanujanSelberg.KO x.v N ∧ g.val = M := by
  have h1 : EntriesValuationLe 1 M := fun i j => v_le_one_iff.2 (hM.1 i j)
  have hd : Valued.v M.det = 1 := norm_one_iff.1 hM.2.1
  have hd0 : M.det ≠ 0 := fun h0 => by rw [h0, map_zero] at hd; exact zero_ne_one hd
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M hd0, mem_maximalCompact_iff_entriesValuationLe.2 ⟨h1, ?_⟩, rfl⟩
  show EntriesValuationLe 1 (GeneralLinearGroup.mkOfDetNeZero M hd0)⁻¹.val
  rw [Matrix.coe_units_inv]
  exact integral_inv_of_valuation_det_eq_one h1 hd

theorem congruent_zero_iff_exists_integralGL {M : Matrix (Fin N) (Fin N) x.K} : IsPrincipalCongruent M 0 ↔ ∃ g : x.G N, g ∈ RamanujanSelberg.KO x.v N ∧ g.val = M :=
  ⟨exists_mem_KO_val_eq_of_CongO_zero, fun ⟨g, hg, e⟩ => e ▸ congruent_zero_of_mem_integralGL hg⟩

theorem congruent_zero_mul {A B : Matrix (Fin N) (Fin N) x.K} (hA : IsPrincipalCongruent A 0) (hB : IsPrincipalCongruent B 0) : IsPrincipalCongruent (A * B) 0 := by
  obtain ⟨g, hg, rfl⟩ := exists_mem_KO_val_eq_of_CongO_zero hA
  obtain ⟨h, hh, rfl⟩ := exists_mem_KO_val_eq_of_CongO_zero hB
  rw [← Units.val_mul]; exact congruent_zero_of_mem_integralGL (mul_mem hg hh)

theorem congruent_zero_integralGL_mul_mul_iff {k₁ k₂ : x.G N} (h₁ : k₁ ∈ RamanujanSelberg.KO x.v N) (h₂ : k₂ ∈ RamanujanSelberg.KO x.v N)
    (M : Matrix (Fin N) (Fin N) x.K) : IsPrincipalCongruent (k₁.val * M * k₂.val) 0 ↔ IsPrincipalCongruent M 0 := by
  constructor
  · intro h
    have e : M = (k₁⁻¹).val * (k₁.val * M * k₂.val) * (k₂⁻¹).val := by
      simp only [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
      rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    rw [e]
    exact congruent_zero_mul (congruent_zero_mul (congruent_zero_of_mem_integralGL (inv_mem h₁)) h) (congruent_zero_of_mem_integralGL (inv_mem h₂))
  · intro h; exact congruent_zero_mul (congruent_zero_mul (congruent_zero_of_mem_integralGL h₁) h) (congruent_zero_of_mem_integralGL h₂)

theorem norm_eq_one_of_congruent_zero_smul {A : Matrix (Fin N) (Fin N) x.K} (hN : N ≠ 0) {y : x.K} (hA : IsPrincipalCongruent A 0)
    (hy : IsPrincipalCongruent (y • A) 0) : ‖y‖ = 1 := by
  have := hy.2.1
  rw [Matrix.det_smul, norm_mul, hA.2.1, mul_one, norm_pow, Fintype.card_fin] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg y) hN).1 this
end ArtinGaloisProofs.SplitUnramifiedTestFunctions
