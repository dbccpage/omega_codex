import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero

noncomputable section

namespace PadicSections
namespace G
namespace HR

variable {k' : Type} [Field k'] {l n : ℕ} {a : Fin n → Option k'}

theorem exists_pow_apply_eq_self₃ (σ : MarkedLineGaloisGroup l a) (b : MarkedLineTower l a) : ∃ N : ℕ, 1 ≤ N ∧ (σ ^ N) b = b := by
  classical
  have hint : IsIntegral (RatFunc k') b := by
    have h1 : IsIntegral (RatFunc k') (b : AlgebraicClosure (RatFunc k')) :=
      Algebra.IsIntegral.isIntegral _
    exact (IntermediateField.isIntegral_iff).2 h1
  set P := minpoly (RatFunc k') b
  have hP : P ≠ 0 := minpoly.ne_zero hint
  have hfin : (P.rootSet (MarkedLineTower l a)).Finite := (P.rootSet (MarkedLineTower l a)).toFinite
  let f : ℕ → P.rootSet (MarkedLineTower l a) := fun m => ⟨(σ ^ m) b, by
    rw [Polynomial.mem_rootSet_of_ne hP, Polynomial.aeval_algEquiv, AlgHom.comp_apply]
    simp [P, minpoly.aeval]⟩
  have : Finite (P.rootSet (MarkedLineTower l a)) := hfin.to_subtype
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have he' : (σ ^ i) b = (σ ^ j) b := congrArg Subtype.val he
  rcases lt_or_gt_of_ne hij with h | h
  · refine ⟨j - i, by omega, ?_⟩
    have : (σ ^ j) b = (σ ^ i) ((σ ^ (j - i)) b) := by
      rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le]
    rw [this] at he'
    exact ((σ ^ i).injective he').symm
  · refine ⟨i - j, by omega, ?_⟩
    have : (σ ^ i) b = (σ ^ j) ((σ ^ (i - j)) b) := by
      rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le]
    rw [this] at he'
    exact (σ ^ j).injective he'

end HR
end G
end PadicSections

namespace PadicSections
namespace G
namespace HR
variable {k' : Type} [Field k'] {l n : ℕ} {a : Fin n → Option k'}

theorem prod_pow_apply_div_telescope (σ : MarkedLineGaloisGroup l a) (b : MarkedLineTower l a) (hb : b ≠ 0) (N : ℕ) :
    ∏ k ∈ Finset.range N, (σ ^ k) (σ b / b) = (σ ^ N) b / b := by
  induction N with
  | zero => simp [div_self hb]
  | succ N ih =>
    rw [Finset.prod_range_succ, ih, map_div₀, ← AlgEquiv.mul_apply, ← pow_succ]
    have h1 : (σ ^ N) b ≠ 0 := fun h => hb ((σ ^ N).injective (h.trans (map_zero _).symm))
    field_simp

theorem apply_div_mem_valuationSubring (w : ValuationSubring (MarkedLineTower l a)) (σ : MarkedLineGaloisGroup l a) (hσ : ∀ y, σ y ∈ w ↔ y ∈ w)
    (b : MarkedLineTower l a) (hb : b ≠ 0) : σ b / b ∈ w := by
  by_contra hc
  obtain ⟨N, hN, hNb⟩ := exists_pow_apply_eq_self₃ σ b
  have hk : ∀ k : ℕ, 1 < w.valuation ((σ ^ k) (σ b / b)) := by
    intro k
    have : (σ ^ k) (σ b / b) ∉ w := by
      induction k with
      | zero => simpa using hc
      | succ k ih =>
        rw [pow_succ', AlgEquiv.mul_apply]
        exact fun h => ih ((hσ _).1 h)
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact this
  have hprod : 1 < w.valuation (∏ k ∈ Finset.range N, (σ ^ k) (σ b / b)) := by
    rw [map_prod]
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    clear hNb hN
    induction M with
    | zero => simpa using hk 0
    | succ M ih =>
      rw [Finset.prod_range_succ]
      exact one_lt_mul'' ih (hk _)
  rw [prod_pow_apply_div_telescope σ b hb, hNb, div_self hb, map_one] at hprod
  exact lt_irrefl _ hprod

theorem valuation_apply_div_self_eq_one (w : ValuationSubring (MarkedLineTower l a)) (σ : MarkedLineGaloisGroup l a) (hσ : ∀ y, σ y ∈ w ↔ y ∈ w)
    (b : MarkedLineTower l a) (hb : b ≠ 0) : w.valuation (σ b / b) = 1 := by
  have h1 := apply_div_mem_valuationSubring w σ hσ b hb
  have hσ' : ∀ y, σ⁻¹ y ∈ w ↔ y ∈ w := fun y => by
    rw [← hσ (σ⁻¹ y)]; simp
  have hsb : σ b ≠ 0 := by simpa using hb
  have h2 := apply_div_mem_valuationSubring w σ⁻¹ hσ' (σ b) hsb
  have h2' : (σ b / b)⁻¹ ∈ w := by
    have : σ⁻¹ (σ b) = b := by simp
    rw [this] at h2; rwa [inv_div]
  have hne : σ b / b ≠ 0 := div_ne_zero hsb hb
  rw [← ValuationSubring.valuation_le_one_iff] at h1 h2'
  rw [map_inv₀] at h2'
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hne))).1 h2')
end HR
end G
end PadicSections
