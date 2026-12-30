import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreier.CoordinateValuation
noncomputable section
open Classical Polynomial
namespace PadicSections.G.ArtinSchreierPicard.FiniteUniformizer
open PadicSections.B PadicSections.H PadicSections.G.ArtinSchreierPicard PadicSections.G.ArtinSchreierPicard.ArtinSchreierExistence₂ PadicSections.G.ArtinSchreierPicard.ArtinSchreierCoordinateIntegral

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem v_lt {U : HPlace k F} {x : F} {c : k} (h : Val U x c) :
    U.1.valuation (x - algebraMap k F c) < 1 := h

theorem v_mem {U : HPlace k F} {x : F} {c : k} (h : Val U x c) : x ∈ U.1 := by
  have h1 : x - algebraMap k F c ∈ U.1 := (U.1.valuation_le_one_iff _).1 (v_lt h).le
  have h2 := add_mem h1 (U.2.1 c)
  rwa [sub_add_cancel] at h2

theorem v_const (U : HPlace k F) (c : k) : Val U (algebraMap k F c) c := by
  show U.1.valuation (algebraMap k F c - algebraMap k F c) < 1
  rw [sub_self, map_zero]; exact zero_lt_one

theorem v_add {U : HPlace k F} {x y : F} {c e : k} (hx : Val U x c) (hy : Val U y e) :
    Val U (x + y) (c + e) := by
  show U.1.valuation (x + y - algebraMap k F (c + e)) < 1
  have : x + y - algebraMap k F (c + e) = (x - algebraMap k F c) + (y - algebraMap k F e) := by
    rw [map_add]; ring
  rw [this]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (v_lt hx) (v_lt hy))

theorem v_neg {U : HPlace k F} {x : F} {c : k} (hx : Val U x c) : Val U (-x) (-c) := by
  show U.1.valuation (-x - algebraMap k F (-c)) < 1
  have : -x - algebraMap k F (-c) = -(x - algebraMap k F c) := by rw [map_neg]; ring
  rw [this, Valuation.map_neg]; exact v_lt hx

theorem v_sub {U : HPlace k F} {x y : F} {c e : k} (hx : Val U x c) (hy : Val U y e) :
    Val U (x - y) (c - e) := by
  have := v_add hx (v_neg hy)
  rwa [← sub_eq_add_neg, ← sub_eq_add_neg] at this

theorem v_mul {U : HPlace k F} {x y : F} {c e : k} (hx : Val U x c) (hy : Val U y e) :
    Val U (x * y) (c * e) := by
  show U.1.valuation (x * y - algebraMap k F (c * e)) < 1
  have : x * y - algebraMap k F (c * e) =
      x * (y - algebraMap k F e) + (x - algebraMap k F c) * algebraMap k F e := by
    rw [map_mul]; ring
  rw [this]
  have hx1 : U.1.valuation x ≤ 1 := (U.1.valuation_le_one_iff _).2 (v_mem hx)
  have he1 : U.1.valuation (algebraMap k F e) ≤ 1 := (U.1.valuation_le_one_iff _).2 (U.2.1 e)
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hx1) (v_lt hy)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' he1) (v_lt hx)

theorem v_pow {U : HPlace k F} {x : F} {c : k} (hx : Val U x c) (n : ℕ) : Val U (x ^ n) (c ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← map_one (algebraMap k F)]; exact v_const U 1
  | succ n ih => rw [pow_succ, pow_succ]; exact v_mul ih hx

theorem v_one {U : HPlace k F} {x : F} {c : k} (hx : Val U x c) (hc : c ≠ 0) :
    U.1.valuation x = 1 := by
  have h1 := valuation_const_eq_one U c hc
  have e : x = algebraMap k F c + (x - algebraMap k F c) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h1]; exact v_lt hx), h1]

theorem v_uniq {U : HPlace k F} {x : F} {c e : k} (hc : Val U x c) (he : Val U x e) : c = e := by
  by_contra hne
  have h := v_sub hc he
  rw [sub_self] at h
  have := v_one h (sub_ne_zero.2 hne)
  rw [map_zero] at this
  exact zero_ne_one this

theorem v_zero {U : HPlace k F} {x : F} {c : k} (hc : Val U x c) (hx : x = 0) : c = 0 := by
  rw [hx] at hc
  exact (v_uniq hc (by rw [← map_zero (algebraMap k F)]; exact v_const U 0))

theorem two_ne {l : ℕ} {Y w : F} (hA : IsArtinSchreierCurve (k := k) l Y w) : (2 : k) ≠ 0 := by
  have := hA.2.2.1
  intro h
  have h2 : ((2 : ℕ) : k) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff k l] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  have := hA.1.two_le
  have : l = 2 := by omega
  exact hA.2.1 this

theorem rel {l : ℕ} {Y w : F} (hA : IsArtinSchreierCurve (k := k) l Y w) {U : HPlace k F} {c d : k}
    (hY : Val U Y c) (hw : Val U w d) : d ^ l - d = c ^ 2 := by
  have h := v_sub (v_sub (v_pow hw l) hw) (v_pow hY 2)
  have h0 : w ^ l - w - Y ^ 2 = 0 := by rw [hA.2.2.2.2.2.2, sub_self]
  have := v_zero h h0
  exact sub_eq_zero.1 this

theorem coords {l : ℕ} {Y w : F} (hA : IsArtinSchreierCurve (k := k) l Y w) (U : HPlace k F) (hY : Y ∈ U.1) :
    ∃ c d : k, Val U Y c ∧ Val U w d := by
  have := hA.2.2.2.1
  have hdeg := (PadicSections.V.CBaseT_base k F (ArtinSchreierExistence₂.artinSchreier_model_ff_holds l k F Y w hA)).2.2.2.2.2.1 U
  obtain ⟨c, hc⟩ := res U hdeg Y hY
  obtain ⟨d, hd⟩ := res U hdeg w (wmem hA U hY)
  exact ⟨c, d, hc, hd⟩

theorem sp {l : ℕ} {Y w : F} (hA : IsArtinSchreierCurve (k := k) l Y w) (U : HPlace k F) (c d : k)
    (hY : Val U Y c) (hw : Val U w d) :
    IsUnif U (Y - algebraMap k F c) ∧ ∀ U' : HPlace k F, Val U' Y c → Val U' w d → U' = U := by
  have := hA.2.2.1
  have hder : ev (RingHom.id k) c d (derivative (X ^ l - X - C (X ^ 2) : P2 k)) ≠ 0 := by
    simp only [ev, derivative_sub, derivative_X_pow, derivative_X, derivative_C, sub_zero, eval₂_sub, eval₂_mul,
      eval₂_C, eval₂_X_pow, eval₂_one, coe_eval₂RingHom, CharP.cast_eq_zero]
    simp
  exact smoothPoint_holds k F Y w (X ^ l - X - C (X ^ 2)) c d U (ArtinSchreierExistence₂.artinSchreier_model_ff_holds l k F Y w hA) hA.2.2.2.2.2.1
    (root_eq hA.2.2.2.2.2.2) hder hY hw

theorem unif_eq {U : HPlace k F} {π π' : F} (h : IsUnif U π) (h' : IsUnif U π') :
    U.1.valuation π = U.1.valuation π' := le_antisymm (h'.2 π h.1) (h.2 π' h'.1)

theorem vw1 {l : ℕ} {Y w : F} (hA : IsArtinSchreierCurve (k := k) l Y w) {U : HPlace k F} {c d : k}
    (hY : Val U Y c) (hw : Val U w d) (hc : c ≠ 0) (π : F) (hπ : IsUnif U π) :
    U.1.valuation (w - algebraMap k F d) = U.1.valuation π := by
  have : Fact l.Prime := ⟨hA.1⟩
  have := hA.2.2.1
  have : CharP F l := charP_of_injective_algebraMap (algebraMap k F).injective l
  have hU := (sp hA U c d hY hw).1
  have h1 := unif_eq hU hπ
  have hs := small U l hA.1.two_le _ (v_lt hw)
  have hr := rel hA hY hw
  have e : (w - algebraMap k F d) ^ l - (w - algebraMap k F d) =
      (Y - algebraMap k F c) * (Y + algebraMap k F c) := by
    rw [sub_pow_char, ← map_pow]
    have : algebraMap k F (d ^ l) = algebraMap k F d + algebraMap k F c ^ 2 := by
      rw [← map_pow, ← map_add, ← hr]; ring_nf
    rw [this]
    linear_combination hA.2.2.2.2.2.2
  have h2 : U.1.valuation (Y + algebraMap k F c) = 1 := by
    refine v_one (v_add hY (v_const U c)) ?_
    rw [← two_mul]; exact mul_ne_zero (two_ne hA) hc
  rw [← hs, e, map_mul, h2, mul_one, h1]
end PadicSections.G.ArtinSchreierPicard.FiniteUniformizer
