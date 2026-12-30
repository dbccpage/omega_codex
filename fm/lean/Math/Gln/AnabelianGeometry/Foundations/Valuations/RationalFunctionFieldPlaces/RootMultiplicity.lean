import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.ConjugateProductFixed

noncomputable section

attribute [local instance] Classical.propDecidable

namespace PadicSections
namespace G
namespace QuotientRootMultiplicity

open Polynomial HE LineArithmeticStep ConstantResidueUnique ChebotarevFiniteFieldSplit

variable (p : ℕ) [Fact p.Prime]

theorem rootMult_prod (c : ℕ → kF p) (s : ℕ) (w : kF p) :
    (∏ j ∈ Finset.range s, (C (c j) - X)).rootMultiplicity w =
      ((Finset.range s).filter (fun j => w = c j)).card := by
  classical
  have h1 : (∏ j ∈ Finset.range s, (C (c j) - X) : Polynomial (kF p)) =
      C ((-1) ^ s) * (((Finset.range s).val.map c).map fun a => X - C a).prod := by
    have h2 : ∏ j ∈ Finset.range s, (X - C (c j)) =
        (((Finset.range s).val.map c).map fun a => X - C a).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
    rw [← h2]
    calc (∏ j ∈ Finset.range s, (C (c j) - X) : Polynomial (kF p))
        = ∏ j ∈ Finset.range s, ((-1) * (X - C (c j))) :=
          Finset.prod_congr rfl fun j _ => by ring
      _ = (∏ j ∈ Finset.range s, (-1 : Polynomial (kF p))) * ∏ j ∈ Finset.range s, (X - C (c j)) :=
          Finset.prod_mul_distrib
      _ = C ((-1) ^ s) * ∏ j ∈ Finset.range s, (X - C (c j)) := by
          rw [Finset.prod_const, Finset.card_range]; simp
  have hne : (((Finset.range s).val.map c).map fun a => X - C a).prod ≠ 0 :=
    (Polynomial.monic_multiset_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a).ne_zero
  have hC : C ((-1 : kF p) ^ s) ≠ 0 := by
    rw [Ne, Polynomial.C_eq_zero]; exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [h1, ← Polynomial.count_roots, Polynomial.roots_C_mul _ (by
      rw [Ne, ← Polynomial.C_eq_zero]; exact hC),
    Polynomial.roots_multiset_prod_X_sub_C, Multiset.count_map]
  rfl

theorem iter_q {x : RatFuncZModClosure p} {q o : ℕ} (h : x ^ (q ^ o) = x) (k : ℕ) : x ^ (q ^ (o * k)) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem count_not_dvd {l q s : ℕ} (x : RatFuncZModClosure p) (hs : 1 ≤ s) (hx : x ^ (q ^ s) = x) (hls : ¬ l ∣ s) :
    ¬ l ∣ ((Finset.range s).filter (fun j => x = x ^ (q ^ j))).card := by
  have hex : ∃ o, 1 ≤ o ∧ x ^ (q ^ o) = x := ⟨s, hs, hx⟩
  set o := Nat.find hex
  have ho1 : 1 ≤ o := (Nat.find_spec hex).1
  have hox : x ^ (q ^ o) = x := (Nat.find_spec hex).2
  have hper : ∀ j, x ^ (q ^ j) = x ↔ o ∣ j := by
    intro j
    constructor
    · intro hj
      have hmod : x ^ (q ^ (j % o)) = x := by
        have e : x ^ (q ^ j) = (x ^ (q ^ (o * (j / o)))) ^ (q ^ (j % o)) := by
          rw [← pow_mul, ← pow_add, Nat.div_add_mod]
        rw [iter_q p hox, hj] at e
        exact e.symm
      by_contra hnd
      have hpos : 0 < j % o := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
      exact Nat.find_min hex (Nat.mod_lt j (by omega)) ⟨hpos, hmod⟩
    · rintro ⟨k, rfl⟩; exact iter_q p hox k
  have hos : o ∣ s := (hper s).mp hx
  have hfil : (Finset.range s).filter (fun j => x = x ^ (q ^ j)) =
      (Finset.range (s / o)).image (fun i => o * i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hj, hjx⟩
      obtain ⟨k, rfl⟩ := (hper j).mp hjx.symm
      refine ⟨k, ?_, rfl⟩
      obtain ⟨t, ht⟩ := hos
      rw [ht, Nat.mul_div_cancel_left _ (by omega)]
      rw [ht] at hj
      exact Nat.lt_of_mul_lt_mul_left hj
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, ((hper _).mpr ⟨k, rfl⟩).symm⟩
      obtain ⟨t, ht⟩ := hos
      rw [ht, Nat.mul_div_cancel_left _ (by omega)] at hk
      rw [ht]; exact Nat.mul_lt_mul_of_pos_left hk (by omega)
  rw [hfil, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h),
    Finset.card_range]
  intro hl
  exact hls (hl.trans (Nat.div_dvd_of_dvd hos))

def PP (q s : ℕ) (w₀ : kF p) : Polynomial (kF p) := ∏ j ∈ Finset.range s, (C (w₀ ^ (q ^ j)) - X)

def FrobeniusOrbitPolynomial (q s : ℕ) (w₁ : Option (kF p)) : Polynomial (kF p) :=
  w₁.elim 1 fun w => ∏ j ∈ Finset.range s, (C (w ^ (q ^ j)) - X)

theorem eval_prod (q s : ℕ) (w : kF p) :
    (∏ j ∈ Finset.range s, (C (w ^ (q ^ j)) - X)).eval₂ (kF p).subtype (cX p) =
      ∏ j ∈ Finset.range s, ((w : RatFuncZModClosure p) ^ (q ^ j) - cX p) := by
  rw [Polynomial.eval₂_finsetProd]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_X]
  simp

theorem eval_frobeniusOrbitPolynomial_cX_ne_zero (q s : ℕ) (w₁ : Option (kF p)) : (FrobeniusOrbitPolynomial p q s w₁).eval₂ (kF p).subtype (cX p) ≠ 0 := by
  cases w₁ with
  | none => simp [FrobeniusOrbitPolynomial]
  | some w =>
    simp only [FrobeniusOrbitPolynomial, Option.elim_some]
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro j _
    exact sub_ne_zero.mpr (cX_ne_of_mem_kF p ((kF p).pow_mem w.2 _)).symm

theorem Ph_mul_eval_frobeniusOrbitPolynomial (q s : ℕ) (w₀ : kF p) (w₁ : Option (kF p)) :
    FrobeniusConjugateProduct q s (w₀ : RatFuncZModClosure p) (w₁.map Subtype.val) (cX p) * (FrobeniusOrbitPolynomial p q s w₁).eval₂ (kF p).subtype (cX p) =
      (PP p q s w₀).eval₂ (kF p).subtype (cX p) := by
  rw [PP, eval_prod]
  cases w₁ with
  | none => simp [FrobeniusOrbitPolynomial, FrobeniusConjugateProduct, fz]
  | some w =>
    simp only [FrobeniusOrbitPolynomial, Option.elim_some, FrobeniusConjugateProduct, fz, Option.map_some, Option.elim_some]
    rw [eval_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [div_mul_cancel₀]
    exact sub_ne_zero.mpr (cX_ne_of_mem_kF p ((kF p).pow_mem w.2 _)).symm

theorem QQ_eval_ne_zero (q s : ℕ) (w₀ : kF p) (w₁ : Option (kF p))
    (hs : ∀ w ∈ w₁, (w : RatFuncZModClosure p) ^ (q ^ s) = w)
    (hne : ∀ w ∈ w₁, ∀ j : ℕ, (w₀ : RatFuncZModClosure p) ^ (q ^ j) ≠ w) : (FrobeniusOrbitPolynomial p q s w₁).eval w₀ ≠ 0 := by
  cases w₁ with
  | none => simp [FrobeniusOrbitPolynomial]
  | some w =>
    simp only [FrobeniusOrbitPolynomial, Option.elim_some, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp only [eval_sub, eval_C, eval_X]
    intro h
    have h1 : w ^ (q ^ j) = w₀ := sub_eq_zero.mp h
    apply hne w rfl (s - j)
    have : ((w : RatFuncZModClosure p) ^ (q ^ j)) ^ (q ^ (s - j)) = w := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hj'.le, hs w rfl]
    rw [← this]
    exact_mod_cast congrArg (fun z : kF p => (z : RatFuncZModClosure p) ^ (q ^ (s - j))) h1.symm

theorem not_dvd_rootMultiplicity_PP {l q s : ℕ} (w₀ : kF p) (hs : 1 ≤ s) (hx : (w₀ : RatFuncZModClosure p) ^ (q ^ s) = w₀)
    (hls : ¬ l ∣ s) : ¬ l ∣ (PP p q s w₀).rootMultiplicity w₀ := by
  classical
  rw [PP, rootMult_prod]
  have := count_not_dvd p (l := l) (w₀ : RatFuncZModClosure p) hs hx hls
  have hfe : (Finset.range s).filter (fun j => w₀ = w₀ ^ (q ^ j)) =
      (Finset.range s).filter (fun j => (w₀ : RatFuncZModClosure p) = (w₀ : RatFuncZModClosure p) ^ (q ^ j)) :=
    Finset.filter_congr (fun j _ => by rw [Subtype.ext_iff]; simp)
  rw [hfe]; exact this

end QuotientRootMultiplicity
end G
end PadicSections
