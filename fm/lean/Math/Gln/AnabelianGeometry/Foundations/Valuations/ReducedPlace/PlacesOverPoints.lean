import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReducedPlace.Statement

noncomputable section

namespace PadicSections
namespace G
namespace TowerPlacesOverLinePoints

open B GenusZeroSpecialisation HR

theorem comap_val_lt {F T : Type} [Field F] [Field T] (B : ValuationSubring T) (f : F →+* T) (x : F) :
    (B.comap f).valuation x < 1 ↔ B.valuation (f x) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap, map_inv₀, map_eq_zero_iff f f.injective]

theorem exists_valuationSubring_valuation_lt_one₂ {k T : Type} [Field k] [Field T] (φ : k →+* T) (s : T)
    (hs : ∀ P : Polynomial k, P.eval₂ φ s = 0 → P = 0) :
    ∃ O : ValuationSubring T, O ≠ ⊤ ∧ (∀ c, φ c ∈ O) ∧ O.valuation s < 1 := by
  let A : Subring T := (Polynomial.eval₂RingHom φ s).range
  have hsA : s ∈ A := ⟨Polynomial.X, by simp⟩
  let I : Ideal A := Ideal.span {⟨s, hsA⟩}
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : A) ∈ I := h ▸ Submodule.mem_top
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 h1
    obtain ⟨p, hp⟩ := a.2
    have e : (Polynomial.X * p - 1).eval₂ φ s = 0 := by
      have := congrArg Subtype.val ha
      simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at this
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_one]
      have hp' : p.eval₂ φ s = a.1 := hp
      rw [hp', mul_comm, this, sub_self]
    have := congrArg (fun q => q.coeff 0) (hs _ e)
    simp at this
  obtain ⟨O, hAO, hIO⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hsO : O.valuation s < 1 := by
    have : s ∈ O.nonunits := hIO ⟨⟨s, hsA⟩, Ideal.subset_span rfl, rfl⟩
    exact (ValuationSubring.mem_nonunits_iff O).1 this
  have hs0 : s ≠ 0 := by
    intro h0
    have := hs Polynomial.X (by rw [Polynomial.eval₂_X, h0])
    exact Polynomial.X_ne_zero this
  refine ⟨O, ?_, fun c => hAO ⟨Polynomial.C c, by simp⟩, hsO⟩
  rintro rfl
  have : s⁻¹ ∈ (⊤ : ValuationSubring T) := trivial
  rw [← ValuationSubring.valuation_le_one_iff, map_inv₀] at this
  have h0 : 0 < (⊤ : ValuationSubring T).valuation s :=
    lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff _).2 hs0))
  exact absurd ((inv_le_one₀ h0).1 this) (not_le.2 hsO)

variable {k : Type} [Field k] {l n : ℕ} {a : Fin n → Option k}

def cH (l : ℕ) (a : Fin n → Option k) : k →+* MarkedLineTower l a :=
  (algebraMap (RatFunc k) (MarkedLineTower l a)).comp (algebraMap k (RatFunc k))

theorem constantHom_apply₃ (c : k) : cH l a c = cM l a c := rfl

theorem eval_alg (P : Polynomial k) (y : RatFunc k) :
    P.eval₂ (cH l a) (algebraMap (RatFunc k) (MarkedLineTower l a) y) =
      algebraMap (RatFunc k) (MarkedLineTower l a) (P.eval₂ (algebraMap k (RatFunc k)) y) := by
  rw [Polynomial.hom_eval₂]; rfl

theorem inj_sub (c : k) (P : Polynomial k)
    (h : P.eval₂ (cH l a) (tM l a - cM l a c) = 0) : P = 0 := by
  have e : tM l a - cM l a c = algebraMap (RatFunc k) (MarkedLineTower l a) (RatFunc.X - algebraMap k _ c) := by
    rw [map_sub]; rfl
  rw [e, eval_alg, map_eq_zero_iff _ (algebraMap (RatFunc k) (MarkedLineTower l a)).injective] at h
  have h2 : (P.comp (Polynomial.X - Polynomial.C c)).eval₂ (algebraMap k (RatFunc k)) RatFunc.X = 0 := by
    rw [Polynomial.eval₂_comp]; simpa using h
  have h3 : P.comp (Polynomial.X - Polynomial.C c) = 0 := by
    have := (transcendental_iff_injective (R := k)).1 (RatFunc.transcendental_X (K := k))
    apply this
    rw [map_zero, Polynomial.aeval_def]
    exact h2
  rcases Polynomial.comp_eq_zero_iff.1 h3 with h4 | ⟨-, h4⟩
  · exact h4
  · exfalso
    have := congrArg Polynomial.natDegree h4
    rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_C] at this
    exact one_ne_zero this

end TowerPlacesOverLinePoints
end G
end PadicSections

namespace PadicSections
namespace G
namespace TowerPlacesOverLinePoints

open B GenusZeroSpecialisation HR

variable {k : Type} [Field k] {l n : ℕ} {a : Fin n → Option k}

theorem inj_inv (P : Polynomial k) (h : P.eval₂ (cH l a) (tM l a)⁻¹ = 0) : P = 0 := by
  have e : (tM l a)⁻¹ = algebraMap (RatFunc k) (MarkedLineTower l a) (RatFunc.X)⁻¹ := by
    rw [map_inv₀]; rfl
  rw [e, eval_alg, map_eq_zero_iff _ (algebraMap (RatFunc k) (MarkedLineTower l a)).injective] at h
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  let _ : Invertible ((RatFunc.X : RatFunc k)⁻¹) := invertibleOfNonzero (inv_ne_zero hX)
  have h2 := Polynomial.eval₂_reflect_mul_pow (algebraMap k (RatFunc k)) ((RatFunc.X : RatFunc k)⁻¹)
    P.natDegree P le_rfl
  rw [h, invOf_eq_inv, inv_inv] at h2
  have h3 : (Polynomial.reflect P.natDegree P).eval₂ (algebraMap k (RatFunc k)) RatFunc.X = 0 := by
    rcases mul_eq_zero.1 h2 with h4 | h4
    · exact h4
    · exact absurd (pow_eq_zero_iff'.1 h4).1 (inv_ne_zero hX)
  have h4 : Polynomial.reflect P.natDegree P = 0 := by
    have := (transcendental_iff_injective (R := k)).1 (RatFunc.transcendental_X (K := k))
    apply this
    rw [map_zero, Polynomial.aeval_def]
    exact h3
  exact Polynomial.reflect_eq_zero_iff.1 h4

theorem ne_top_of {T : Type} [Field T] (O : ValuationSubring T) (x : T) (hx : x ≠ 0)
    (h : O.valuation x < 1) : O ≠ ⊤ := by
  rintro rfl
  have : x⁻¹ ∈ (⊤ : ValuationSubring T) := trivial
  rw [← ValuationSubring.valuation_le_one_iff, map_inv₀] at this
  have h0 : 0 < (⊤ : ValuationSubring T).valuation x :=
    lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff _).2 hx))
  exact absurd ((inv_le_one₀ h0).1 this) (not_le.2 h)

theorem tM_sub_cM_ne_zero (c : k) : tM l a - cM l a c ≠ 0 := by
  intro h
  have := inj_sub (l := l) (a := a) c Polynomial.X (by rw [Polynomial.eval₂_X]; exact h)
  exact Polynomial.X_ne_zero this

theorem tM_ne_zero : tM l a ≠ 0 := by
  intro h
  have := inj_sub (l := l) (a := a) 0 Polynomial.X (by rw [Polynomial.eval₂_X, h, cM, map_zero, map_zero, sub_zero])
  exact Polynomial.X_ne_zero this

theorem exists_over (be : Option k) :
    ∃ W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a), Over l a be W := by
  have mk : ∀ (s : MarkedLineTower l a) (x : RatFunc k), algebraMap (RatFunc k) (MarkedLineTower l a) x = s → x ≠ 0 →
      (∀ P : Polynomial k, P.eval₂ (cH l a) s = 0 → P = 0) →
      ∃ W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a),
        (W.1.comap (algebraMap (RatFunc k) (MarkedLineTower l a))).valuation x < 1 ∧
        ∃ V : HPlace k (RatFunc k), V.1 = W.1.comap (algebraMap (RatFunc k) (MarkedLineTower l a)) := by
    intro s x hxs hx0 hs
    obtain ⟨O, hO, hc, hv⟩ := exists_valuationSubring_valuation_lt_one₂ (cH l a) s hs
    refine ⟨⟨O, hO, hc⟩, ?_, ?_⟩
    · rw [comap_val_lt, hxs]; exact hv
    · refine ⟨⟨O.comap (algebraMap (RatFunc k) (MarkedLineTower l a)), fun c => hc c, ?_⟩, rfl⟩
      exact ne_top_of _ x hx0 (by rw [comap_val_lt, hxs]; exact hv)
  cases be with
  | some c =>
    obtain ⟨W, hW, V, hV⟩ := mk (tM l a - cM l a c) (RatFunc.X - algebraMap k _ c)
      (by rw [map_sub]; rfl) (by
        intro h; apply tM_sub_cM_ne_zero (l := l) (a := a) c
        rw [show tM l a - cM l a c = algebraMap (RatFunc k) (MarkedLineTower l a) (RatFunc.X - algebraMap k _ c) by
          rw [map_sub]; rfl, h, map_zero]) (inj_sub c)
    refine ⟨W, V, ?_, hV.symm⟩
    show V.1.valuation (RatFunc.X - algebraMap k (RatFunc k) c) < 1
    rw [hV]; exact hW
  | none =>
    obtain ⟨W, hW, V, hV⟩ := mk (tM l a)⁻¹ (RatFunc.X)⁻¹
      (by rw [map_inv₀]; rfl) (inv_ne_zero RatFunc.X_ne_zero) inj_inv
    refine ⟨W, V, ?_, hV.symm⟩
    show 1 < V.1.valuation RatFunc.X
    rw [hV]
    rw [map_inv₀] at hW
    have h0 : 0 < (W.1.comap (algebraMap (RatFunc k) (MarkedLineTower l a))).valuation RatFunc.X :=
      lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff _).2 RatFunc.X_ne_zero))
    exact (inv_lt_one₀ h0).1 hW

theorem over_some {W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)} {c : k}
    (h : Over l a (some c) W) : W.1.valuation (tM l a - cM l a c) < 1 := by
  obtain ⟨V, hV, e⟩ := h
  have hV' : V.1.valuation (RatFunc.X - algebraMap k (RatFunc k) c) < 1 := hV
  rw [← e, comap_val_lt, map_sub] at hV'
  exact hV'

theorem over_none {W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)}
    (h : Over l a none W) : 1 < W.1.valuation (tM l a) := by
  obtain ⟨V, hV, e⟩ := h
  have hV' : 1 < V.1.valuation RatFunc.X := hV
  have h0 : 0 < V.1.valuation RatFunc.X :=
    lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff _).2 RatFunc.X_ne_zero))
  have h1 : V.1.valuation (RatFunc.X)⁻¹ < 1 := by rw [map_inv₀]; exact (inv_lt_one₀ h0).2 hV'
  rw [← e, comap_val_lt, map_inv₀] at h1
  have h2 : 0 < W.1.valuation (tM l a) :=
    lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff _).2 tM_ne_zero))
  exact (inv_lt_one₀ h2).1 h1

end TowerPlacesOverLinePoints
end G
end PadicSections
