import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLine.LinearPrimes

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace ProjectiveLineBranchPlaces

open Polynomial IsDedekindDomain Valuation WithZero RatFuncValuations RatFuncFinitePlaces RatFuncPlaceDegree RatFuncGenusZero
  RatFuncLinearPrimes KummerReductionSourceData CharacterLPolynomial

variable {k : Type} [Field k]

theorem SV_eq_image_four_places [Finite k] (c : k) : FourPuncturePlaces k c =
    (fun o => (pl o).1) '' ({some (ue 0), some (ue 1), some (ue c), none} :
      Set (Option (HeightOneSpectrum k[X]))) := by
  ext v
  constructor
  · intro hv
    have hP := fourPlaces_subset_places c hv
    obtain ⟨o, ho⟩ := pl_surjective₃ ⟨v, fun x => hP.2 x, hP.1⟩
    have hv' : (pl o).1 = v := by rw [← ho]
    have hm : (pl o).1 ∈ FourPuncturePlaces k c := by rw [hv']; exact hv
    exact ⟨o, (pl_mem_SV_iff c o).1 hm, hv'⟩
  · rintro ⟨o, ho, rfl⟩
    exact (pl_mem_SV_iff c o).2 ho

theorem fourPlaces_finite [Finite k] (c : k) : (FourPuncturePlaces k c).Finite := by
  rw [SV_eq_image_four_places]; exact Set.Finite.image _ (Set.toFinite _)

theorem fourPlaces_nonempty (c : k) : (FourPuncturePlaces k c).Nonempty :=
  ⟨(pl none).1, (pl_mem_SV_iff c none).2 (by simp)⟩

theorem placeSetDegree_SV_eq_four [Finite k] (c : k) (hc0 : c ≠ 0) (hc1 : c ≠ 1) : placeSetDegree k (FourPuncturePlaces k c) = 4 := by
  let T : Finset (B.HPlace k (RatFunc k)) :=
    {pl (some (ue 0)), pl (some (ue 1)), pl (some (ue c)), pl none}
  have hT : ∀ P : B.HPlace k (RatFunc k), P.1 ∈ FourPuncturePlaces k c ↔ P ∈ (T : Set _) := by
    intro P
    obtain ⟨o, rfl⟩ := pl_surjective₃ P
    rw [pl_mem_SV_iff]
    simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro (h | h | h | h) <;> simp [h]
    · rintro (h | h | h | h)
      · exact Or.inl (projectiveLinePlace_inj h)
      · exact Or.inr (Or.inl (projectiveLinePlace_inj h))
      · exact Or.inr (Or.inr (Or.inl (projectiveLinePlace_inj h)))
      · exact Or.inr (Or.inr (Or.inr (projectiveLinePlace_inj h)))
  have e : (fun P : B.HPlace k (RatFunc k) => ∑ᶠ (_ : P.1 ∈ FourPuncturePlaces k c), P.deg) =
      fun P => ∑ᶠ (_ : P ∈ (T : Set _)), P.deg := by
    funext P
    rw [show (P.1 ∈ FourPuncturePlaces k c) = (P ∈ (T : Set _)) from propext (hT P)]
  unfold placeSetDegree
  rw [show (∑ᶠ (P : B.HPlace k (RatFunc k)) (_ : P.1 ∈ FourPuncturePlaces k c), P.deg) =
    ∑ᶠ (P : B.HPlace k (RatFunc k)), ∑ᶠ (_ : P ∈ (T : Set _)), P.deg from congrArg finsum e,
    finsum_mem_coe_finset]
  have dp : ∀ {e e' : k}, e ≠ e' → pl (some (ue e)) ≠ pl (some (ue e')) := fun h E =>
    h (ue_injective (Option.some_inj.1 (projectiveLinePlace_inj E)))
  have dn : ∀ e : k, pl (some (ue e)) ≠ pl none := fun e E => Option.some_ne_none _ (projectiveLinePlace_inj E)
  have n01 : (0 : k) ≠ 1 := zero_ne_one
  rw [Finset.sum_insert (by simp [dp n01, dp hc0.symm, dn]),
    Finset.sum_insert (by simp [dp hc1.symm, dn]), Finset.sum_insert (by simp [dn]),
    Finset.sum_singleton, deg_pl_ue_eq_one, deg_pl_ue_eq_one, deg_pl_ue_eq_one, deg_none]
  rfl

theorem X1_ne : (RatFunc.X - 1 : RatFunc k) ≠ 0 := by rw [X1_eq]; exact lin_ne_zero 1

theorem fz_ne (c : k) (a : Fin 3 → ℕ) : fz k c a ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero) (pow_ne_zero _ X1_ne))
    (pow_ne_zero _ (lin_ne_zero c))

theorem unit_off (c : k) (a : Fin 3 → ℕ) (v : ValuationSubring (RatFunc k))
    (hn : v ∉ FourPuncturePlaces k c) : v.valuation (fz k c a) = 1 := by
  simp only [FourPuncturePlaces, Set.mem_ofPred_eq, not_or, not_not] at hn
  obtain ⟨h1, h2, h3⟩ := hn
  simp only [fz, map_mul, map_pow, h1, h2, h3, one_pow, one_mul]

theorem wv_ue_X_sub_C_eq_ite (e e' : k) :
    wv (some (ue e)) (RatFunc.X - RatFunc.C e') = if e = e' then exp (-1) else 1 := by
  by_cases h : e = e'
  · subst h; rw [if_pos rfl, wv_ue_X_sub_C_self]
  · rw [if_neg h]
    by_contra hne
    exact h (ue_injective ((wv_some_X_sub_C_ne_one_iff (ue e) e').1 hne))

theorem exp_pow' (m : ℕ) : (exp (-1 : ℤ) : ℤᵐ⁰) ^ m = exp (-(m : ℤ)) := by
  rw [← exp_nsmul]; simp

theorem wv_fz_eq_exp_neg (c : k) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (a : Fin 3 → ℕ) (w : Fin 3) :
    wv (some (ue (![0, 1, c] w))) (fz k c a) = exp (-((a w : ℕ) : ℤ)) := by
  simp only [fz, map_mul, map_pow]
  rw [X1_eq]
  nth_rw 1 [X_eq]
  rw [wv_ue_X_sub_C_eq_ite, wv_ue_X_sub_C_eq_ite, wv_ue_X_sub_C_eq_ite]
  fin_cases w <;> simp [hc0, hc1, Ne.symm hc0, Ne.symm hc1]

theorem no_root (e : k) (N m : ℕ) (hm0 : m ≠ 0) (hmN : m < N) (c : k) (a : Fin 3 → ℕ)
    (hval : wv (some (ue e)) (fz k c a) = exp (-(m : ℤ))) :
    ¬ ∃ y : RatFunc k, (pl (some (ue e))).1.valuation (fz k c a) =
      (pl (some (ue e))).1.valuation y ^ N := by
  rintro ⟨y, hy⟩
  rw [← map_pow] at hy
  have h := ((pl_valuation_isEquiv_wv (some (ue e))).eq_iff).1 hy
  rw [hval, map_pow] at h
  by_cases y0 : y = 0
  · rw [y0, map_zero, zero_pow (by omega)] at h
    exact exp_ne_zero h
  rw [← exp_log (wv_ne_zero_of_ne_zero (some (ue e)) y0), ← exp_nsmul] at h
  have h2 := exp_injective h
  simp only [nsmul_eq_mul] at h2
  have hm : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have hN : (m : ℤ) < N := by exact_mod_cast hmN
  rcases le_or_gt 0 (wv (some (ue e)) y).log with h3 | h3
  · nlinarith
  · nlinarith

end ProjectiveLineBranchPlaces

namespace CharacterLPolynomial

open RatFuncValuations RatFuncLinearPrimes ProjectiveLineBranchPlaces

theorem line_holds : ProjectiveLineFourPlaces := by
  intro p k _ _ _ c hc0 hc1
  refine ⟨isFunField, RatFuncGenusZero.isGenus, fourPlaces_finite c, fourPlaces_nonempty c, fourPlaces_subset_places c, placeSetDegree_SV_eq_four c hc0 hc1,
    fun n hn a => ⟨fz_ne c _, fun v _ hv => unit_off c _ v hv, fun ha => ?_⟩⟩
  have hq : 1 < Nat.card k := Finite.one_lt_card
  have hQ : 1 < Nat.card k ^ n := Nat.one_lt_pow (by omega) hq
  have : NeZero (Nat.card k ^ n - 1) := ⟨by omega⟩
  obtain ⟨w, hw⟩ := Function.ne_iff.1 ha
  have hw0 : (a w).val ≠ 0 := by simpa [ZMod.val_eq_zero] using hw
  refine ⟨(pl (some (ue (![0, 1, c] w)))).1, (pl_mem_SV_iff c _).2 ?_,
    no_root _ _ _ hw0 (ZMod.val_lt (a w)) c _ (wv_fz_eq_exp_neg c hc0 hc1 _ w)⟩
  fin_cases w <;> simp

end CharacterLPolynomial
end G
end PadicSections
