import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointsFromCrossedMaps.FixedElementsStatement
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisHomomorphism.ConstantsAndFixedFields

noncomputable section

namespace PadicSections
namespace G
namespace ConstantExtensionConjugation

open HE Polynomial

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

def TT (K : Type) [Field K] (p m : ℕ) : Set (Cl K) := {x | x ^ (p ^ m) = x}

theorem pow_pow_mul_eq_self_of_pow_pow_eq_self₁₁ {p : ℕ} {y : Cl K} {a : ℕ} (h : y ^ (p ^ a) = y) (b : ℕ) : y ^ (p ^ (a * b)) = y := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem TT_mono {p a : ℕ} (b : ℕ) : TT K p a ⊆ TT K p (a * b) := fun _ h => pow_pow_mul_eq_self_of_pow_pow_eq_self₁₁ h b

theorem const_TT {p : ℕ} [CharP ka p] (hp : p.Prime) (T : Finset (Cl K))
    (hT : (T : Set (Cl K)) ⊆ constSet ka (Cl K)) : ∃ m, 1 ≤ m ∧ (T : Set (Cl K)) ⊆ TT K p m := by
  classical
  have : Fintype ka := Fintype.ofFinite ka
  obtain ⟨f, -, hf⟩ := FiniteField.card ka p
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, by simp⟩
  | insert t T ht ih =>
    obtain ⟨m, hm, hmT⟩ := ih (fun x hx => hT (Finset.mem_insert_of_mem hx))
    obtain ⟨n, hn, htn⟩ := hT (Finset.mem_insert_self t T)
    rw [Nat.card_eq_fintype_card, hf, ← pow_mul] at htn
    refine ⟨m * ((f : ℕ) * n), Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega)
      (Nat.mul_ne_zero f.ne_zero (by omega))), ?_⟩
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · show x ^ (p ^ (m * (f * n))) = x
      rw [mul_comm m]; exact pow_pow_mul_eq_self_of_pow_pow_eq_self₁₁ htn m
    · exact TT_mono _ (hmT hx)

theorem exists_adjoin_TT_of_finset_subset_Kk {p : ℕ} [CharP ka p] (hp : p.Prime) (T : Finset (Cl K))
    (hT : (T : Set (Cl K)) ⊆ ConstantFieldCompositum₃ ka K) :
    ∃ m, 1 ≤ m ∧ ∀ y ∈ T, y ∈ IntermediateField.adjoin K (TT K p m) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, by simp⟩
  | insert t T ht ih =>
    obtain ⟨m, hm, hmT⟩ := ih (fun x hx => hT (Finset.mem_insert_of_mem hx))
    obtain ⟨S, hS, htS⟩ := IntermediateField.exists_finset_of_mem_adjoin (hT (Finset.mem_insert_self t T))
    obtain ⟨n, hn, hnS⟩ := const_TT (ka := ka) hp S hS
    refine ⟨m * n, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · refine IntermediateField.adjoin.mono K _ _ ?_ htS
      intro x hx; rw [mul_comm]; exact TT_mono m (hnS hx)
    · exact IntermediateField.adjoin.mono K _ _ (TT_mono n) (hmT y hy)


theorem ext_conj {p : ℕ} [CharP ka p] (hp : p.Prime) (α : Cl K) (D : ℕ) (hD : 0 < D) :
    ∃ m, 1 ≤ m ∧ D ∣ m ∧ ∀ σ : GK K, (∀ x ∈ TT K p m, σ x = x) →
      ∃ b : GK K, (∀ z ∈ kSet (K := K) p, b z = z) ∧ b α = σ α := by
  classical
  set F := ConstantFieldCompositum₃ ka K
  set h := minpoly F α
  obtain ⟨m, hm, hmT⟩ := exists_adjoin_TT_of_finset_subset_Kk (ka := ka) hp (h.support.image (fun i => ((h.coeff i : F) : Cl K)))
    (by intro y hy; simp only [Finset.coe_image, Set.mem_image] at hy
        obtain ⟨i, -, rfl⟩ := hy; exact (h.coeff i).2)
  refine ⟨m * D, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)),
    dvd_mul_left D m, fun σ hσ => ?_⟩
  have hfix : ∀ i, σ ((h.coeff i : F) : Cl K) = (h.coeff i : Cl K) := by
    intro i
    by_cases hi : i ∈ h.support
    · have := hmT _ (Finset.mem_image_of_mem _ hi)
      exact ConstantExtensionAutomorphisms.fix_adjoin σ _ hσ _ (IntermediateField.adjoin.mono K _ _ (TT_mono D) this)
    · rw [Polynomial.notMem_support_iff.1 hi]; simp
  set hC := h.map (algebraMap F (Cl K))
  have hCσ : hC.map (σ : Cl K →+* Cl K) = hC := by
    ext i
    simp only [hC, Polynomial.coeff_map]
    exact hfix i
  have hint : IsIntegral F α := (Algebra.IsIntegral.isIntegral (R := K) α).tower_top
  have hroot : Polynomial.aeval (σ α) h = 0 := by
    rw [← Polynomial.eval_map_algebraMap]
    change Polynomial.eval (σ α) hC = 0
    rw [← hCσ, Polynomial.eval_map]
    have : (σ : Cl K →+* Cl K) α = σ α := rfl
    rw [← this, Polynomial.eval₂_at_apply, Polynomial.eval_map_algebraMap, minpoly.aeval, map_zero]
  have heq : h = minpoly F (σ α) :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hroot (minpoly.monic hint)
  have : Normal F (Cl K) := Normal.tower_top_of_normal K F (Cl K)
  obtain ⟨b0, hb0⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := F) (E := Cl K)).1 heq.symm
  refine ⟨b0.restrictScalars K, fun z hz => ?_, ?_⟩
  · have hzF : z ∈ F := ConstantExtensionAutomorphisms.mem_Kk_of_mem_kSet (ka := ka) hp hz
    exact b0.commutes ⟨z, hzF⟩
  · exact hb0

end ConstantExtensionConjugation
end G
end PadicSections
