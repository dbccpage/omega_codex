import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.JetDeterminant.FormOrder
import Gln.AnabelianGeometry.Foundations.Curves.JetDeterminant.Cartier

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O PadicSections.Z

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem VDetLoc_upper {p : ℕ} {w : HPlace k F} {π t μ : F} (hπ : IsUnif w π) (a : Fin p → F)
    (ht : w.1.valuation t ≤ 1) (hμ : dd (k := k) t = μ • dd (k := k) π) (hμv : w.1.valuation μ ≤ 1)
    (n : ℤ) (ha : ∀ s, w.1.valuation (a s) ≤ w.1.valuation π ^ n) :
    ∃ g : F, (∑ j : Fin p, a j ^ p * t ^ (j : ℕ)) • dd (k := k) t = g • dd (k := k) π ∧
      w.1.valuation g ≤ w.1.valuation π ^ ((p : ℤ) * n) := by
  refine ⟨(∑ j : Fin p, a j ^ p * t ^ (j : ℕ)) * μ, by rw [hμ, smul_smul], ?_⟩
  rw [map_mul]
  refine le_trans (mul_le_of_le_one_right' hμv) ?_
  refine Valuation.map_sum_le _ (fun j _ => ?_)
  rw [map_mul, map_pow, map_pow]
  refine le_trans (mul_le_of_le_one_right' (pow_le_one₀ zero_le' ht)) ?_
  rw [mul_comm, zpow_mul, zpow_natCast]
  exact pow_le_pow_left₀ zero_le' (ha j) p

theorem VDetLoc_lower [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hF : IsFunField k F)
    {C : KaehlerDifferential k F →+ KaehlerDifferential k F} (hC : IsCartier p C)
    {w : HPlace k F} {π t μ : F} (hπ : IsUnif w π) (a : Fin p → F) (ω : KaehlerDifferential k F)
    (hω : ω = (∑ j : Fin p, a j ^ p * t ^ (j : ℕ)) • dd (k := k) t) (m : ℤ) (g : F)
    (hg : ω = g • dd (k := k) π) (hv : w.1.valuation g ≤ w.1.valuation π ^ ((p : ℤ) * m))
    (P : ℤ) (hP0 : 0 ≤ P) (ht : w.1.valuation t ≤ w.1.valuation π ^ (-P))
    (hμ : dd (k := k) t = μ • dd (k := k) π) (o : ℤ) (hμv : w.1.valuation μ = w.1.valuation π ^ o)
    (s : Fin p) : w.1.valuation (a s) ≤ w.1.valuation π ^ (m - P - o) := by
  have hvπ : w.1.valuation π ≠ 0 := Voc_unif_ne_zero w hπ
  have hπ1 : w.1.valuation π ≤ 1 := le_of_lt hπ.1
  have hdπ := dUniformizerNeZero_univ_zero p k F hp hF w π hπ
  have hs := s.isLt
  have h1 : w.1.valuation (t ^ (p - 1 - (s : ℕ)) * g) ≤ w.1.valuation π ^ ((p : ℤ) * (m - P)) := by
    rw [map_mul, map_pow]
    have h2 : w.1.valuation t ^ (p - 1 - (s : ℕ)) ≤ w.1.valuation π ^ (-(P * ((p - 1 - (s : ℕ) : ℕ) : ℤ))) := by
      rw [neg_mul_eq_neg_mul, zpow_mul, zpow_natCast]
      exact pow_le_pow_left₀ zero_le' ht _
    calc _ ≤ w.1.valuation π ^ (-(P * ((p - 1 - (s : ℕ) : ℕ) : ℤ))) * w.1.valuation π ^ ((p : ℤ) * m) :=
          mul_le_mul' h2 hv
      _ = w.1.valuation π ^ (-(P * ((p - 1 - (s : ℕ) : ℕ) : ℤ)) + (p : ℤ) * m) := by
          rw [zpow_add₀ hvπ]
      _ ≤ _ := by
          apply zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 hvπ) hπ1
          have : ((p - 1 - (s : ℕ) : ℕ) : ℤ) ≤ p := by omega
          nlinarith
  obtain ⟨h'', hC'', hv''⟩ := cartierDividesOrder_univ_zero p k F hp hF C hC w π hπ _ _ (m - P) le_rfl h1
  have hcoef := cartier_pow_smul_pthPower_expansion hp hC t a s
  rw [← hω, hg, smul_smul, hC''] at hcoef
  rw [hμ, smul_smul] at hcoef
  have heq : a s * μ = h'' := smul_left_injective F hdπ hcoef.symm
  have hv2 : w.1.valuation (a s) * w.1.valuation π ^ o ≤ w.1.valuation π ^ (m - P) := by
    rw [← hμv, ← map_mul, heq]
    exact hv''
  have hpos : (0 : _) < w.1.valuation π ^ (-o) := zpow_pos (zero_lt_iff.2 hvπ) _
  calc w.1.valuation (a s) = w.1.valuation (a s) * w.1.valuation π ^ o * w.1.valuation π ^ (-o) := by
        rw [mul_assoc, ← zpow_add₀ hvπ, add_neg_cancel, zpow_zero, mul_one]
    _ ≤ w.1.valuation π ^ (m - P) * w.1.valuation π ^ (-o) := by gcongr
    _ = _ := by rw [← zpow_add₀ hvπ]; ring_nf

end G
end PadicSections
