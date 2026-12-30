import Mathlib
open Filter Relation
namespace ArtinSoluble.Jacquet
variable {N : ℕ} (e : Fin N → Fin N → ℕ)

structure Tight (f : Fin N → Fin N → ℤ) : Prop where
  conc : ∀ k l m, f k m ≤ f k l + f l m
  sum : ∀ k l, k ≠ l → f k l + f l k = e k l + 1

def Move (f g : Fin N → Fin N → ℤ) : Prop :=
  Tight e f ∧ Tight e g ∧ ∃ i j, i < j ∧ g i j + 1 = f i j ∧ ∀ k l, s(k, l) ≠ s(i, j) → f k l = g k l

variable {e}

theorem le_of_moves {f g} (h : ReflTransGen (Move e) f g) {k l : Fin N} (lt : k < l) : g k l ≤ f k l := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨-, -, i, j, a, b, c⟩ := h
    have := c k l
    simp only [Ne, Sym2.eq_iff] at this
    grind

variable (N) in
theorem exists_generic : ∃ (ε : Fin N → ℝ) (L : Fin N → ℝ →ₗ[ℚ] ℚ), ∀ k, (∀ q : ℚ, L k q = 0) ∧ ∀ i, L k (ε i) = if k = i then 1 else 0 := by
  obtain ⟨τ, hτ⟩ := ((Algebraic.countable ℚ ℝ).dense_compl ℝ).nonempty
  obtain ⟨g, hg⟩ := (Polynomial.aeval (R := ℚ) τ).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 hτ))
  have h P : g (Polynomial.aeval τ P) = P := LinearMap.congr_fun hg P
  refine ⟨fun i => Polynomial.aeval τ (.X ^ (i.1 + 1) : Polynomial ℚ), fun k => Polynomial.lcoeff ℚ (k.1 + 1) ∘ₗ g, fun k => ⟨fun q => ?_, fun i => ?_⟩⟩
  · have : g q = .C q := by simpa using h (.C q)
    simp [this]
  · rw [LinearMap.comp_apply, h]; simp [Fin.ext_iff]

theorem exists_line (symm : ∀ k l, e k l = e l k) (tri : ∀ k l m, e k m ≤ e k l + e l m) : ∃ f₀, Tight e f₀ ∧ ∀ B : ℤ, ∃ f g,
    Tight e g ∧ ReflTransGen (Move e) f f₀ ∧ ReflTransGen (Move e) f₀ g ∧ ∀ i j, i < j → B < f i j ∧ g i j ≤ -B := by
  obtain ⟨ε, L, hL⟩ := exists_generic N
  let y (t : ℚ) (i j : Fin N) : ℝ := ε i - ε j + (t * (i.1 - j.1) + e i j / 2 : ℚ)
  obtain ⟨f, hf⟩ : ∃ f : ℚ → Fin N → Fin N → ℤ, ∀ t i j, f t i j = ⌈y t i j⌉ := ⟨_, fun _ _ _ => rfl⟩
  have tight t : Tight e (f t) := by
    refine ⟨fun k l m => ?_, fun k l h => ?_⟩ <;> simp only [hf]
    · have : (e k m : ℝ) ≤ e k l + e l m := by exact_mod_cast tri k l m
      exact (Int.ceil_mono (by simp only [y]; push_cast; linarith)).trans (Int.ceil_add_le _ _)
    · have h1 : y t l k = e k l - y t k l := by simp only [y, symm l k]; push_cast; ring
      have h2 : y t k l ≠ ((⌈y t k l⌉ : ℚ) : ℝ) := ne_of_apply_ne (L k) (by simp only [y, map_add, map_sub, hL]; simp [h])
      have := (Int.le_ceil (y t k l)).lt_of_ne (by exact_mod_cast h2)
      rw [← eq_sub_iff_add_eq', Int.ceil_eq_iff, h1]
      push_cast
      constructor <;> linarith [Int.ceil_lt_add_one (y t k l)]
  let T (i j : Fin N) (m : ℤ) : ℝ := (j.1 - i.1 : ℚ)⁻¹ • (ε i - ε j + (e i j / 2 - m : ℚ))
  have pos {i j : Fin N} (h : i < j) : (0 : ℚ) < j.1 - i.1 := sub_pos.2 (by exact_mod_cast h)
  have hT {i j} (h : i < j) {t m} : f t i j ≤ m ↔ T i j m ≤ t := by
    simp only [hf, Int.ceil_le, T, y, Rat.smul_def, Rat.cast_inv]
    rw [inv_mul_le_iff₀ (Rat.cast_pos.2 (pos h))]
    push_cast
    constructor <;> intro <;> linarith
  have inj {i j k l m m'} (h : i < j) (h' : k < l) (E : T i j m = T k l m') : i = k ∧ j = l ∧ m = m' := by
    have E' a := congrArg (L a) E
    simp only [T, map_smul, map_add, map_sub, hL, smul_eq_mul] at E'
    have a := inv_pos.2 (pos h)
    have b := inv_pos.2 (pos h')
    obtain rfl : i = k := by by_contra c; have := E' i; rw [if_pos rfl, if_neg h.ne, if_neg c] at this; split_ifs at this <;> linarith
    obtain rfl : j = l := by by_contra c; have := E' j; rw [if_pos rfl, if_neg h.ne', if_neg c] at this; linarith
    simpa using smul_right_injective ℝ a.ne' E
  clear_value T
  have anti {i j} (h : i < j) {s t} (le : s ≤ t) : f t i j ≤ f s i j := (hT h).2 (((hT h).1 le_rfl).trans (by exact_mod_cast le))
  have same s t k l (h : ∀ i j, i < j → s(k, l) = s(i, j) → f s i j = f t i j) : f s k l = f t k l := by
    rcases lt_trichotomy k l with c | rfl | c
    · exact h k l c rfl
    · simp [hf, y]
    · linarith [h l k c Sym2.eq_swap, (tight s).sum k l c.ne', (tight t).sum k l c.ne']
  have moves s t (le : s ≤ t) : ReflTransGen (Move e) (f s) (f t) := by
    induction hn : ∑ x : {x : Fin N × Fin N // x.1 < x.2}, (f s x.1.1 x.1.2 - f t x.1.1 x.1.2).toNat using Nat.strong_induction_on
      generalizing s t with | _ n ih
    subst hn
    by_contra H
    have key {i j k l m m'} (h : i < j) (h' : k < l) (a : m < f s i j) (b : f t k l ≤ m') : T k l m' ≤ T i j m := by
      by_contra! c
      obtain ⟨q, q1, q2⟩ := exists_rat_btwn c
      have q1 := (hT h).2 q1.le
      have q2 := (hT h').not.2 q2.not_ge
      have sq : s ≤ q := le_of_not_ge fun c => by have := anti h c; omega
      have qt : q ≤ t := le_of_not_ge fun c => by have := anti h' c; omega
      refine H ((ih _ ?_ s q sq rfl).trans (ih _ ?_ q t qt rfl))
      · exact Finset.sum_lt_sum (fun x _ => by have := anti x.2 qt; omega) ⟨⟨(k, l), h'⟩, Finset.mem_univ _, by have := anti h' sq; dsimp only; omega⟩
      · exact Finset.sum_lt_sum (fun x _ => by have := anti x.2 sq; omega) ⟨⟨(i, j), h⟩, Finset.mem_univ _, by have := anti h qt; dsimp only; omega⟩
    obtain ⟨i, j, h, lt⟩ : ∃ i j, i < j ∧ f t i j < f s i j := by
      by_contra! c
      exact H (funext₂ (fun k l => same s t k l fun i j h _ => (c i j h).antisymm (anti h le)) ▸ .refl)
    have one {k l m} (h' : k < l) (a : m < f s k l) (b : f t k l ≤ m) := inj h h' ((key h' h a le_rfl).antisymm (key h h' lt b))
    refine H (.single ⟨tight s, tight t, i, j, h, ?_, fun k l ne => same s t k l fun a b h' E => ?_⟩)
    · have := (one (m := f s i j - 1) h (by omega) (by omega)).2.2; omega
    · refine ((anti h' le).eq_of_not_lt fun c => ?_).symm
      obtain ⟨rfl, rfl, -⟩ := one h' c le_rfl
      exact ne E
  refine ⟨f 0, tight 0, fun B => ?_⟩
  have ev (r : ℝ) : ∀ᶠ t : ℕ in atTop, r < t := tendsto_natCast_atTop_atTop.eventually_gt_atTop r
  obtain ⟨t, ht⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => (ev (-T i j B)).and (ev (T i j (-B)))).exists
  refine ⟨f (-t), f t, tight _, moves _ _ (by simp), moves _ _ (by simp), fun i j h => ?_⟩
  rw [← not_le, hT h, hT h]
  push_cast
  constructor <;> linarith [(ht i j).1, (ht i j).2]

end ArtinSoluble.Jacquet
