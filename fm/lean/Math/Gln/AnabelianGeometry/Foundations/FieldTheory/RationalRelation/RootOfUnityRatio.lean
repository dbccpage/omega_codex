import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalRelation.TwistedCoefficients

noncomputable section

namespace PadicSections
namespace G

theorem eval_ne_zero_of_notMem_kSet {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP (HE.Cl K) p]
    {y : HE.Cl K} (hy : y ∉ HE.kSet (K := K) p) (R : Polynomial (HE.Cl K))
    (hR : ∀ n, R.coeff n ∈ HE.kSet (K := K) p) (h0 : R ≠ 0) : R.eval y ≠ 0 := by
  intro h
  exact hy (root_fixed_by_frobenius_power p (HE.Cl K) R y h0 hR h)

theorem galois_apply_eval_of_kSet {K : Type} [Field K] {p : ℕ} (g : HE.GK K)
    (hg : ∀ x ∈ HE.kSet (K := K) p, g x = x) (R : Polynomial (HE.Cl K))
    (hR : ∀ n, R.coeff n ∈ HE.kSet (K := K) p) (y : HE.Cl K) : g (R.eval y) = R.eval (g y) := by
  have hmap : R.map (g : HE.Cl K →+* HE.Cl K) = R := by
    ext n
    rw [Polynomial.coeff_map]
    exact hg _ (hR n)
  have e := Polynomial.eval₂_hom (g : HE.Cl K →+* HE.Cl K) y (p := R)
  rw [← Polynomial.eval_map, hmap] at e
  exact e.symm

theorem mem_kSet_of_pow_eq_one₂ {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP (HE.Cl K) p] {n : ℕ}
    (hn : 1 ≤ n) {z : HE.Cl K} (hz : z ^ n = 1) : z ∈ HE.kSet (K := K) p := by
  have h0 : (Polynomial.X ^ n - Polynomial.C 1 : Polynomial (HE.Cl K)) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero (by omega) 1
  refine root_fixed_by_frobenius_power p (HE.Cl K) _ z h0 (fun k => ⟨1, le_rfl, ?_⟩) (by simp [hz])
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C, pow_one]
  split_ifs <;> simp [neg_one_pow_char, (Fact.out : p.Prime).ne_zero]

theorem eval_ne_zero_of_notMem_algebraicConstants {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP (HE.Cl K) p]
    (D : HE.Datum K) (hDen : HE.Den p D) (hE : HE.EvAx p D) {t : D.Om} (ht : t ∉ HE.algebraicConstants p D)
    (P : Polynomial D.Om) (hk : ∀ n, P.coeff n ∈ HE.algebraicConstants p D) (hP : P ≠ 0) : P.eval t ≠ 0 := by
  haveI : CharP D.Om p := HE.charP_of_evaluation (D := D) (Fact.out : p.Prime) hDen hE
  intro h
  exact ht (root_fixed_by_frobenius_power p D.Om P t hP hk h)

theorem galois_div_root_mem_kSet {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP (HE.Cl K) p]
    (g : HE.GK K) {c : HE.Cl K} (hc : g c = c)
    (hc0 : c ≠ 0) {n : ℕ} (hn : 1 ≤ n) {w : HE.Cl K} (hw : w ^ n = c) :
    w ≠ 0 ∧ g w / w ∈ HE.kSet (K := K) p ∧ g w = (g w / w) * w := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hw
    exact hc0 hw.symm
  refine ⟨hw0, mem_kSet_of_pow_eq_one₂ hn ?_, by field_simp⟩
  rw [div_pow, ← map_pow, hw, hc, div_self hc0]

end G
end PadicSections
