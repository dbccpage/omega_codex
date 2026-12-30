import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FrobeniusModels.ModelExistence

noncomputable section

namespace PadicSections
namespace G
namespace ValuationLemmas

open Polynomial KummerReductionSourceData

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem val_one_of_mul (V : ValuationSubring K) {c d : K} (hc : c ∈ V) (hd : d ∈ V)
    (h : V.valuation (c * d) = 1) : V.valuation c = 1 := by
  rcases V.valuation_lt_one_or_eq_one ⟨c, hc⟩ with h1 | h1
  · exfalso
    have h2 : V.valuation d ≤ 1 := (V.valuation_le_one_iff d).mpr hd
    have h3 : V.valuation (c * d) < 1 := by
      rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' h2) h1
    rw [h] at h3; exact lt_irrefl _ h3
  · exact h1

theorem not_mem_nonUnitPlacesOfTranslates (V : ValuationSubring K) (y : K) (Fs : Finset k) (hV : V ∈ PlacesOverSubfield (K := K) k)
    (hy : y ∈ V) (he : (LinearFactorProduct₃ y Fs)⁻¹ ∈ V) (hne : LinearFactorProduct₃ y Fs ≠ 0) : V ∉ NonUnitPlacesOfTranslates k y Fs := by
  classical
  have hk : ∀ a : k, algebraMap k K a ∈ V := hV.2
  have hpr : ∀ T : Finset k, ∏ a ∈ T, (y - algebraMap k K a) ∈ V := fun T =>
    prod_mem fun a _ => V.sub_mem hy (hk a)
  have hE : LinearFactorProduct₃ y Fs ∈ V := mul_mem hy (hpr Fs)
  have hE1 : V.valuation (LinearFactorProduct₃ y Fs) = 1 :=
    val_one_of_mul V hE he (by rw [mul_inv_cancel₀ hne, map_one])
  rintro ⟨-, h | ⟨a, ha, h⟩⟩
  · exact h (val_one_of_mul V hy (hpr Fs) hE1)
  · apply h
    have hfac : LinearFactorProduct₃ y Fs = (y - algebraMap k K a) * (y * ∏ b ∈ Fs.erase a, (y - algebraMap k K b)) := by
      unfold LinearFactorProduct₃; rw [← Finset.mul_prod_erase Fs _ ha]; ring
    exact val_one_of_mul V (V.sub_mem hy (hk a)) (mul_mem hy (hpr _)) (hfac ▸ hE1)

theorem exists_monic (y th b : K) (Fs : Finset k) (hne : LinearFactorProduct₃ y Fs ≠ 0)
    (hb : ∀ v ∈ PlacesOverSubfield (K := K) k, v ∉ NonUnitPlacesOfTranslates k y Fs → v.valuation b = 1) :
    ∃ p : K[X], p.Monic ∧
      (∀ i, p.coeff i ∈ Algebra.adjoin k ({y, (LinearFactorProduct₃ y Fs)⁻¹, th} : Set K)) ∧ p.eval b = 0 := by
  set s : Set K := Set.range (algebraMap k K) ∪ {y, (LinearFactorProduct₃ y Fs)⁻¹, th} with hs
  have hmem : b ∈ ⨅ V : {V : ValuationSubring K // s ⊆ V.toSubring}, V.1.toSubring := by
    rw [Subring.mem_iInf]
    rintro ⟨V, hV⟩
    by_cases htop : V = ⊤
    · subst htop; exact ValuationSubring.mem_top b
    · have hk : ∀ a : k, algebraMap k K a ∈ V := fun a => hV (Or.inl ⟨a, rfl⟩)
      have hy : y ∈ V := hV (Or.inr (by simp))
      have he : (LinearFactorProduct₃ y Fs)⁻¹ ∈ V := hV (Or.inr (by simp))
      have hP : V ∈ PlacesOverSubfield (K := K) k := ⟨htop, hk⟩
      exact (V.valuation_le_one_iff b).mp (le_of_eq (hb V hP (not_mem_nonUnitPlacesOfTranslates V y Fs hP hy he hne)))
  rw [iInf_valuationSubring_superset] at hmem
  have hint : IsIntegral (Subring.closure s) b :=
    (mem_integralClosure_iff _ _).mp (Subalgebra.mem_toSubring.mp hmem)
  obtain ⟨q, hq, hqe⟩ := hint
  have hle : Subring.closure s ≤
      (Algebra.adjoin k ({y, (LinearFactorProduct₃ y Fs)⁻¹, th} : Set K)).toSubring := by
    rw [Subring.closure_le]
    rintro x (⟨a, rfl⟩ | hx)
    · exact Subalgebra.algebraMap_mem _ a
    · exact Algebra.subset_adjoin hx
  refine ⟨q.map (algebraMap (Subring.closure s) K), hq.map _, fun i => ?_, ?_⟩
  · rw [coeff_map]; exact hle (q.coeff i).2
  · rw [eval_map]; exact hqe

theorem exists_mv {y e th b : K} (hb : b ∈ Algebra.adjoin k ({y, e, th} : Set K)) :
    ∃ P : MvPolynomial (Fin 3) k, MvPolynomial.aeval ![y, e, th] P = b := by
  have hr : Set.range ![y, e, th] = {y, e, th} := by
    ext x; simp [eq_comm]; tauto
  rw [← hr, Algebra.adjoin_range_eq_range_aeval] at hb
  obtain ⟨P, hP⟩ := hb
  exact ⟨P, hP⟩

end ValuationLemmas
end G
end PadicSections
