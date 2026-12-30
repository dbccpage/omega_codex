import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroUniqueness.RootsOfUnity

noncomputable section

namespace PadicSections
namespace G
namespace CrossRatioResidues

open B CrossRatioConstants

theorem lt_one_iff {F : Type} [Field F] (W : ValuationSubring F) (z : F) :
    W.valuation z < 1 ↔ z ∈ W ∧ (z ≠ 0 → z⁻¹ ∉ W) := by
  constructor
  · intro h
    refine ⟨(W.valuation_le_one_iff z).1 h.le, fun hz hi => ?_⟩
    have h1 := (W.valuation_le_one_iff _).2 hi
    rw [map_inv₀] at h1
    have h0 : W.valuation z ≠ 0 := by simpa using hz
    have : 1 ≤ W.valuation z := (inv_le_one₀ (zero_lt_iff.2 h0)).1 h1
    exact absurd h (not_lt.2 this)
  · rintro ⟨hm, hi⟩
    by_cases hz : z = 0
    · subst hz; simp
    · have hle := (W.valuation_le_one_iff z).2 hm
      refine lt_of_le_of_ne hle fun he => hi hz ?_
      apply (W.valuation_le_one_iff _).1
      rw [map_inv₀, he, inv_one]

theorem prod_lt {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
    (s : Multiset F) (h : v s.prod < 1) : ∃ x ∈ s, v x < 1 := by
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons x s ih =>
    rw [Multiset.prod_cons, map_mul] at h
    by_cases hx : v x < 1
    · exact ⟨x, Multiset.mem_cons_self _ _, hx⟩
    · push Not at hx
      have hs : v s.prod < 1 := by
        by_contra hs
        push Not at hs
        exact absurd h (not_lt.2 (one_le_mul hx hs))
      obtain ⟨z, hz, hz'⟩ := ih hs
      exact ⟨z, Multiset.mem_cons_of_mem hz, hz'⟩

variable {k' : Type} [Field k'] {l n : ℕ} {a : Fin n → Option k'}

theorem const_val (W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (HR.ptS a)) {c : k'} (hc : c ≠ 0) : W.1.valuation (HR.cM l a c) = 1 := by
  have h1 := (W.1.valuation_le_one_iff _).2 (W.2.2 c)
  have h2 := (W.1.valuation_le_one_iff _).2 (W.2.2 c⁻¹)
  have e : algebraMap (RatFunc k') (HR.MarkedLineTower l a) (algebraMap k' (RatFunc k') c⁻¹) = (HR.cM l a c)⁻¹ := by
    rw [map_inv₀, map_inv₀]; rfl
  rw [e, map_inv₀] at h2
  have h0 : W.1.valuation (HR.cM l a c) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    intro h; exact hc (cM_inj (h.trans cM_zero.symm))
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h2)

theorem const_lt (W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (HR.ptS a)) {c : k'} (h : W.1.valuation (HR.cM l a c) < 1) : c = 0 := by
  by_contra hc
  rw [const_val W hc] at h
  exact lt_irrefl _ h

theorem over_lt (W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (HR.ptS a)) {am : k'}
    (hW : twOverSet k' (RatFunc k') {V | HR.OverPt (some am) V} _ W.1) :
    W.1.valuation (HR.tM l a - HR.cM l a am) < 1 := by
  obtain ⟨V, hV, he⟩ := hW
  have h : V.1.valuation (RatFunc.X - algebraMap k' (RatFunc k') am) < 1 := hV
  rw [← he, lt_one_iff] at h
  rw [lt_one_iff]
  have e : HR.tM l a - HR.cM l a am =
      algebraMap (RatFunc k') (HR.MarkedLineTower l a) (RatFunc.X - algebraMap k' (RatFunc k') am) := by
    rw [map_sub]; rfl
  rw [e]
  refine ⟨h.1, fun hz hi => h.2 ?_ ?_⟩
  · intro h0; apply hz; rw [h0, map_zero]
  · rw [ValuationSubring.mem_comap, map_inv₀]; exact hi

theorem keep_lt (W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (HR.ptS a)) (ρ : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a) (hρ : ∀ x, ρ x ∈ W.1 ↔ x ∈ W.1)
    {z : HR.MarkedLineTower l a} (h : W.1.valuation z < 1) : W.1.valuation (ρ z) < 1 := by
  rw [lt_one_iff] at h ⊢
  refine ⟨(hρ z).2 h.1, fun hz hi => h.2 (fun h0 => hz (by rw [h0, map_zero])) ?_⟩
  rw [← map_inv₀, hρ] at hi
  exact hi

theorem red_root [IsAlgClosed k'] (W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (HR.ptS a)) {N : ℕ} (hN : 0 < N) (y : HR.MarkedLineTower l a) (b : k')
    (h : W.1.valuation (y ^ N - HR.cM l a b) < 1) :
    ∃ rh : k', rh ^ N = b ∧ W.1.valuation (y - HR.cM l a rh) < 1 := by
  let f : k' →+* HR.MarkedLineTower l a := (algebraMap (RatFunc k') (HR.MarkedLineTower l a)).comp (algebraMap k' (RatFunc k'))
  have hf : ∀ c, f c = HR.cM l a c := fun c => rfl
  let P : Polynomial k' := Polynomial.X ^ N - Polynomial.C b
  have hP : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hN b
  have hmon : (P.map f).Monic := (Polynomial.monic_X_pow_sub_C b hN.ne').map f
  have hsp : (P.map f).Splits := (IsAlgClosed.splits P).map f
  have hev : (P.map f).eval y = y ^ N - HR.cM l a b := by
    simp [P, Polynomial.map_sub, Polynomial.map_pow, hf]
  rw [← hev, hsp.eval_eq_prod_roots_of_monic hmon] at h
  obtain ⟨x, hx, hxv⟩ := prod_lt W.1.valuation _ h
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
  have hzr : (P.map f).IsRoot z := (Polynomial.mem_roots (Polynomial.map_ne_zero hP)).1 hz
  obtain ⟨rh, rfl⟩ := (IsAlgClosed.splits P).mem_range_of_isRoot hP hzr
  refine ⟨rh, ?_, hxv⟩
  have := hzr
  simp only [Polynomial.IsRoot, P, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at this
  rw [← map_pow] at this
  exact f.injective this

theorem resid [IsAlgClosed k'] (W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (HR.ptS a))
    {am ai : k'} (hW : twOverSet k' (RatFunc k') {V | HR.OverPt (some am) V} _ W.1) {N : ℕ} (hN : 0 < N)
    (y : HR.MarkedLineTower l a) (hy : y ^ N = HR.tM l a - HR.cM l a ai)
    (ρ : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a) (hρW : ∀ x, ρ x ∈ W.1 ↔ x ∈ W.1) (g : k' → k')
    (hρc : ∀ c, ρ (HR.cM l a c) = HR.cM l a (g c)) (ζ : k') (hζ : ρ y = HR.cM l a ζ * y) :
    ∃ rh : k', rh ^ N = am - ai ∧ g rh = ζ * rh := by
  have h0 : W.1.valuation (y ^ N - HR.cM l a (am - ai)) < 1 := by
    have e : y ^ N - HR.cM l a (am - ai) = HR.tM l a - HR.cM l a am := by
      rw [hy, cM_sub]; ring
    rw [e]; exact over_lt W hW
  obtain ⟨rh, hrh, hv⟩ := red_root W hN y _ h0
  refine ⟨rh, hrh, ?_⟩
  have h1 := keep_lt W ρ hρW hv
  rw [map_sub, hρc, hζ] at h1
  have h2 : W.1.valuation (HR.cM l a ζ * (y - HR.cM l a rh)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((W.1.valuation_le_one_iff _).2 (W.2.2 ζ))) hv
  have e : HR.cM l a (ζ * rh - g rh) =
      (HR.cM l a ζ * y - HR.cM l a (g rh)) - HR.cM l a ζ * (y - HR.cM l a rh) := by
    rw [cM_sub, cM_mul]; ring
  have h3 : W.1.valuation (HR.cM l a (ζ * rh - g rh)) < 1 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
  exact (sub_eq_zero.1 (const_lt W h3)).symm

end CrossRatioResidues
end G
end PadicSections
