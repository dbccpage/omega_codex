import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionDimension.ClearingDenominators

noncomputable section

universe u

namespace PadicSections
namespace K

open B V Polynomial

variable {E : Type u} [Field E] {O : ValuationSubring E} {F : Type u} [Field F] [Algebra E F]
  {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem linearIndependent_pow_of_transcendental₈ {K S : Type*} [Field K] [CommRing S] [Algebra K S] {t : S}
    (ht : Transcendental K t) : LinearIndependent K (fun a : ℕ => t ^ a) := by
  have hinj := (transcendental_iff_injective).1 ht
  have := (Polynomial.basisMonomials K).linearIndependent.map' (Polynomial.aeval t).toLinearMap
    (LinearMap.ker_eq_bot.2 hinj)
  have e : (fun a : ℕ => t ^ a) = ⇑(Polynomial.aeval t).toLinearMap ∘ ⇑(Polynomial.basisMonomials K) := by
    ext a
    simp [Polynomial.coe_basisMonomials]
  rw [e]
  exact this

theorem aeval_mul_mem_span_pow_mul (x : F) {n : ℕ} (y : Fin n → F) (q : E[X]) {m : F}
    (hm : m ∈ Submodule.span E (Set.range fun p : ℕ × Fin n => x ^ p.1 * y p.2)) :
    aeval x q * m ∈ Submodule.span E (Set.range fun p : ℕ × Fin n => x ^ p.1 * y p.2) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨⟨a, j⟩, rfl⟩ := hm
    rw [aeval_eq_sum_range, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [smul_mul_assoc, ← mul_assoc, ← pow_add]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i + a, j), rfl⟩)
  | zero => simp
  | add m m' _ _ h h' => rw [mul_add]; exact Submodule.add_mem _ h h'
  | smul c m _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h

theorem linearIndependent_adjoin_of_pow_mul₃ (x : F) {n : ℕ} (y : Fin n → F)
    (hb : LinearIndependent E fun p : ℕ × Fin n => x ^ p.1 * y p.2) :
    LinearIndependent (IntermediateField.adjoin E ({x} : Set F)) y := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg j0
  obtain ⟨q, hq, hP⟩ := exists_common_denominator_aeval₂ x (P := fun f => ∃ p : E[X], aeval x p = f)
    (fun q f ⟨p, hp⟩ => ⟨q * p, by rw [map_mul, hp]⟩) Finset.univ (fun j => (g j : F))
    (fun j _ => by
      obtain ⟨q, hq, p, hp⟩ := exists_aeval_mul_eq_aeval_of_mem_adjoin x (g j).2
      exact ⟨q, hq, p, hp⟩)
  choose p hp using fun j => hP j (Finset.mem_univ j)
  set N := (Finset.univ.sup fun j => (p j).natDegree) + 1 with hN
  have hdeg : ∀ j, (p j).natDegree < N := fun j =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (p j).natDegree) (Finset.mem_univ j))
  have h0 : aeval x q * ∑ j, g j • y j = 0 := by rw [hg, mul_zero]
  rw [Finset.mul_sum] at h0
  have hsum : ∑ ij ∈ Finset.range N ×ˢ (Finset.univ : Finset (Fin n)),
      (p ij.2).coeff ij.1 • (x ^ ij.1 * y ij.2) = 0 := by
    rw [Finset.sum_product_right]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h0
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, ← mul_assoc, ← hp j,
      aeval_eq_sum_range' (hdeg j), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc]
  rw [linearIndependent_iff'] at hb
  have hc := hb _ _ hsum
  have hpj : p j0 = 0 := by
    ext i
    rw [coeff_zero]
    by_cases hi : i < N
    · exact hc (i, j0) (Finset.mem_product.2 ⟨Finset.mem_range.2 hi, Finset.mem_univ _⟩)
    · exact coeff_eq_zero_of_natDegree_lt (by have := hdeg j0; omega)
  have h1 : aeval x q * (g j0 : F) = 0 := by rw [← hp j0, hpj, map_zero]
  have h2 : (g j0 : F) = 0 := (mul_eq_zero.1 h1).resolve_left hq
  exact_mod_cast h2

end K
end PadicSections
