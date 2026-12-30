import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.JetDeterminant.SmallDeterminant
import Gln.AnabelianGeometry.Foundations.Curves.JetDeterminant.DifferentialDivisor

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O PadicSections.Z

variable {k F K₁ : Type} [Field k] [Field F] [Field K₁] [Algebra k F] [Algebra k K₁]

theorem zpow_right_inj_of_lt_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (h0 : a ≠ 0)
    (h1 : a < 1) {m n : ℤ} (h : a ^ m = a ^ n) : m = n := by
  rcases lt_trichotomy m n with hmn | hmn | hmn
  · exact absurd h (ne_of_gt (zpow_lt_zpow_right_of_lt_one₀ (zero_lt_iff.2 h0) h1 hmn))
  · exact hmn
  · exact absurd h (ne_of_lt (zpow_lt_zpow_right_of_lt_one₀ (zero_lt_iff.2 h0) h1 hmn))

theorem le_of_zpow_le_zpow_of_lt_one₄ {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (h0 : a ≠ 0)
    (h1 : a < 1) {m n : ℤ} (h : a ^ m ≤ a ^ n) : n ≤ m := by
  by_contra hc
  exact absurd h (not_le.2 (zpow_lt_zpow_right_of_lt_one₀ (zero_lt_iff.2 h0) h1 (not_le.1 hc)))

theorem pullback_apply_eq_ramification_mul (z : F →ₐ[k] K₁) {D : HDiv k F} {D' : HDiv k K₁} (hD : IsDivisorPullback z D D')
    {P : HPlace k K₁} {w : HPlace k F} (hw : VBelow z P w) {π : F} {T : K₁} (hπ : IsUnif w π)
    (hT : IsUnif P T) (e : ℤ) (he : P.1.valuation (z π) = P.1.valuation T ^ e) :
    D' P = e * D w := by
  have h := (hD P T hT).1 w π hw hπ
  rw [he, ← zpow_mul] at h
  exact (zpow_right_inj_of_lt_one (Voc_unif_ne_zero P hT) hT.1 h).symm

theorem valuation_det_le_zpow_sum {N q : ℕ} (z : Fin N → F →ₐ[k] K₁) (P : HPlace k K₁) (ws : Fin N → HPlace k F)
    (hw : ∀ j, VBelow (z j) P (ws j)) (πs : Fin N → F) (hπ : ∀ j, IsUnif (ws j) (πs j))
    (T : K₁) (hT : IsUnif P T) (e : Fin N → ℤ)
    (he : ∀ j, P.1.valuation (z j (πs j)) = P.1.valuation T ^ (e j)) (nn : Fin N → ℤ)
    (x : Fin N × Fin q → Fin N × Fin q → F)
    (hx : ∀ i (c : Fin N × Fin q), (ws c.1).1.valuation (x i c) ≤ (ws c.1).1.valuation (πs c.1) ^ (nn c.1)) :
    P.1.valuation (Matrix.det (fun i (c : Fin N × Fin q) => z c.1 (x i c))) ≤
      P.1.valuation T ^ (∑ j, (q : ℤ) * (e j * nn j)) := by
  have hvT : P.1.valuation T ≠ 0 := Voc_unif_ne_zero P hT
  have h1 := VDetMat_det_le P.1.valuation (fun i (c : Fin N × Fin q) => z c.1 (x i c))
    (fun c => P.1.valuation T ^ (e c.1 * nn c.1))
    (fun i c => VDetMat_pull_le (z c.1) (hw c.1) (hπ c.1) (e c.1) (he c.1) _ _ (hx i c))
  refine le_trans h1 (le_of_eq ?_)
  rw [prod_zpow_eq_zpow_sum₈ hvT]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [Finset.sum_const, Finset.card_univ]

theorem VDetG_lowF [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hF : IsFunField k F)
    {C : KaehlerDifferential k F →+ KaehlerDifferential k F} (hC : IsCartier p C) {t : F}
    (Dt Kt : HDiv k F)
    (hDt : ∀ (w : HPlace k F) (π : F), IsUnif w π → w.1.valuation t = w.1.valuation π ^ (Dt w))
    (hKt : ∀ (w : HPlace k F) (π μ : F), IsUnif w π → dd (k := k) t = μ • dd (k := k) π →
        w.1.valuation μ = w.1.valuation π ^ (Kt w))
    (hμex : ∀ (w : HPlace k F) (π : F), IsUnif w π → ∃ μ : F, dd (k := k) t = μ • dd (k := k) π)
    (E : HDiv k F) (ω : KaehlerDifferential k F) (hω : FormIn ((p : ℤ) • E) ω) (a : Fin p → F)
    (ha : ω = (∑ j : Fin p, a j ^ p * t ^ (j : ℕ)) • dd (k := k) t)
    (w : HPlace k F) (π : F) (hπ : IsUnif w π) (s : Fin p) :
    w.1.valuation (a s) ≤ w.1.valuation π ^ (-(E w) - (Kt w + max 0 (-(Dt w)))) := by
  obtain ⟨g, hg, hgv⟩ := hω w π hπ
  obtain ⟨μ, hμ⟩ := hμex w π hπ
  have hvπ : w.1.valuation π ≠ 0 := Voc_unif_ne_zero w hπ
  have ht : w.1.valuation t ≤ w.1.valuation π ^ (-(max 0 (-(Dt w)))) := by
    rw [hDt w π hπ]
    exact zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 hvπ) (le_of_lt hπ.1) (by omega)
  have hg' : w.1.valuation g ≤ w.1.valuation π ^ ((p : ℤ) * (-(E w))) := by
    have : -(((p : ℤ) • E) w) = (p : ℤ) * (-(E w)) := by
      rw [Finsupp.smul_apply, smul_eq_mul]; ring
    rw [← this]; exact hgv
  have := VDetLoc_lower hp hF hC hπ a ω ha (-(E w)) g hg hg' (max 0 (-(Dt w))) (le_max_left _ _) ht hμ
    (Kt w) (hKt w π μ hπ hμ) s
  refine le_trans this (le_of_eq ?_)
  congr 1
  ring

end G
end PadicSections
