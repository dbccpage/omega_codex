import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantCusps.DegreeStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantCusps.FiniteExtension
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.ProfiniteInteger

noncomputable section

namespace PadicSections
namespace G
namespace LabelledCurveModuli

open B HR

theorem galois_apply_mem_constants₂ {p : ℕ} {K : Type} [Field K] (g : HE.GK K) {x : HE.Cl K}
    (hx : x ∈ HE.kSet (K := K) p) : g x ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, hxn⟩ := hx
  exact ⟨n, hn, by rw [← map_pow, hxn]⟩

theorem frobenius_on_constants_sub {p : ℕ} {K : Type} [Field K] (g h : HE.GK K) (j f : ℕ) (hjf : f ≤ j)
    (hg : ∀ x ∈ HE.kSet (K := K) p, g x = x ^ (p ^ j))
    (hh : ∀ x ∈ HE.kSet (K := K) p, h x = x ^ (p ^ f)) :
    ∀ x ∈ HE.kSet (K := K) p, (g * h⁻¹) x = x ^ (p ^ (j - f)) := by
  intro x hx
  have hy := galois_apply_mem_constants₂ (p := p) h⁻¹ hx
  have hhy : h (h⁻¹ x) = x := by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  rw [AlgEquiv.mul_apply, hg _ hy]
  have e : (h⁻¹ x) ^ (p ^ f) = x := by rw [← hh _ hy, hhy]
  calc (h⁻¹ x) ^ (p ^ j) = ((h⁻¹ x) ^ (p ^ f)) ^ (p ^ (j - f)) := by
        rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hjf]
    _ = x ^ (p ^ (j - f)) := by rw [e]

theorem frobenius_on_constants_mod {p : ℕ} {K : Type} [Field K] (H : Subgroup (HE.GK K)) (f j : ℕ)
    (hf : ∃ h ∈ H, ∀ x ∈ HE.kSet (K := K) p, h x = x ^ (p ^ f))
    (hj : ∃ g ∈ H, ∀ x ∈ HE.kSet (K := K) p, g x = x ^ (p ^ j)) :
    ∃ g ∈ H, ∀ x ∈ HE.kSet (K := K) p, g x = x ^ (p ^ (j % f)) := by
  obtain ⟨h, hH, hh⟩ := hf
  have step : ∀ k, f * k ≤ j → ∃ g ∈ H, ∀ x ∈ HE.kSet (K := K) p, g x = x ^ (p ^ (j - f * k)) := by
    intro k
    induction k with
    | zero => intro _; simpa using hj
    | succ k ih =>
      intro hk
      have hk' : f * k + f ≤ j := by rw [Nat.mul_succ] at hk; exact hk
      obtain ⟨g, hg, hgx⟩ := ih (by omega)
      refine ⟨g * h⁻¹, H.mul_mem hg (H.inv_mem hH), ?_⟩
      have := frobenius_on_constants_sub g h (j - f * k) f (by omega) hgx hh
      rw [Nat.mul_succ, show j - (f * k + f) = j - f * k - f by omega]
      exact this
  have e := Nat.mod_add_div j f
  have e2 : j % f = j - f * (j / f) := by omega
  rw [e2]
  exact step _ (by omega)

end LabelledCurveModuli
end G
end PadicSections
