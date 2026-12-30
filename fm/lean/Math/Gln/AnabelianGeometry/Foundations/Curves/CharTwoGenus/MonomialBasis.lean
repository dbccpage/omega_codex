import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoGenus.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoGenus.DistinctOrders

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {K Y : Type} [Field K] [Field Y] [Algebra K Y]

def KloostermanMonomial (z y : Y) (k : ℤ × Fin 2) : Y := z ^ k.1 * y ^ (k.2 : ℕ)

def KloostermanExponentSet (m : ℤ) : Finset (ℤ × Fin 2) :=
  Finset.Icc (-m) m ×ˢ {0} ∪ Finset.Icc (-(m - 11)) (m - 11) ×ˢ {1}

def MonomialOrderAtInfty (k : ℤ × Fin 2) : ℤ := -2 * k.1 + -21 * ((k.2 : ℕ) : ℤ)

def MonomialOrderAtZero (k : ℤ × Fin 2) : ℤ := 2 * k.1 + -21 * ((k.2 : ℕ) : ℤ)

theorem monomialOrderAtInfty_inj : Function.Injective MonomialOrderAtInfty := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  unfold MonomialOrderAtInfty at h
  fin_cases j <;> fin_cases j' <;> simp at h ⊢ <;> omega

theorem monomialOrderAtZero_inj : Function.Injective MonomialOrderAtZero := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  unfold MonomialOrderAtZero at h
  fin_cases j <;> fin_cases j' <;> simp at h ⊢ <;> omega

theorem valuation_kloostermanMonomial (V : HPlace K Y) {t z y : Y} (ht : IsUnif V t) {A B : ℤ}
    (hz : V.1.valuation z = V.1.valuation t ^ A) (hy : V.1.valuation y = V.1.valuation t ^ B)
    (k : ℤ × Fin 2) :
    V.1.valuation (KloostermanMonomial z y k) = V.1.valuation t ^ (A * k.1 + B * ((k.2 : ℕ) : ℤ)) := by
  unfold KloostermanMonomial
  rw [map_mul, map_zpow₀, map_pow, hz, hy, ← zpow_mul, ← zpow_natCast, ← zpow_mul,
    ← zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem valuationSubring_zpow_mem_of_mem_of_inv_mem (V : ValuationSubring Y) {z : Y} (h1 : z ∈ V) (h2 : z⁻¹ ∈ V) (i : ℤ) :
    z ^ i ∈ V := by
  rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast]; exact V.pow_mem h1 n
  · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact V.pow_mem h2 n

theorem kloosterman_root_mem_place_of_mem_of_inv_mem {a : K} {z y : Y} (hy : y ^ 2 + y = z ^ 21 + (algebraMap K Y a / z) ^ 21)
    (V : HPlace K Y) (h1 : z ∈ V.1) (h2 : z⁻¹ ∈ V.1) : y ∈ V.1 := by
  apply mem_valuationSubring_of_sq_add_self_mem
  rw [hy, div_eq_mul_inv]
  exact V.1.add_mem _ _ (V.1.pow_mem h1 _) (V.1.pow_mem (V.1.mul_mem _ _ (V.2.1 a) h2) _)

theorem kloostermanMonomial_mem_place {a : K} {z y : Y} (hy : y ^ 2 + y = z ^ 21 + (algebraMap K Y a / z) ^ 21)
    (V : HPlace K Y) (h1 : z ∈ V.1) (h2 : z⁻¹ ∈ V.1) (k : ℤ × Fin 2) : KloostermanMonomial z y k ∈ V.1 :=
  V.1.mul_mem _ _ (valuationSubring_zpow_mem_of_mem_of_inv_mem V.1 h1 h2 _) (V.1.pow_mem (kloosterman_root_mem_place_of_mem_of_inv_mem hy V h1 h2) _)

theorem valuation_unif_zpow_le_zpow_of_le (V : HPlace K Y) {t : Y} (ht : IsUnif V t) {e L : ℤ} (h : L ≤ e) :
    V.1.valuation t ^ e ≤ V.1.valuation t ^ L := by
  by_contra hc
  have := le_of_zpow_le_zpow_of_lt_one₃ (Voc_unif_ne_zero V ht) ht.1 (not_le.1 hc).le
  have he : e = L := by omega
  rw [he] at hc
  exact hc le_rfl

end G
end PadicSections
