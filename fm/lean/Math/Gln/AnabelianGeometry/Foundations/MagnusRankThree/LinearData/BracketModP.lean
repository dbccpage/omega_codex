import Gln.AnabelianGeometry.Foundations.MagnusRankThree.LinearData.Centraliser

namespace PadicSections
namespace MagnusRankThree

open PadicSections.MagnusFiltration

theorem linearLetterCoeff_apply_letter {E R : Type} [DecidableEq E] [CommRing R] (x : Fin 3 → E)
    (hx : Function.Injective x) (u : Fin 3 → R) (k : Fin 3) : LinearLetterCoeff x u (x k) = u k := by
  unfold LinearLetterCoeff
  simp [hx.eq_iff]

theorem exists_linearLetterCoeff_ne_zero {E R : Type} [DecidableEq E] [CommRing R] (x : Fin 3 → E)
    (hx : Function.Injective x) (u : Fin 3 → R) (hu : u ≠ 0) : ∃ k, LinearLetterCoeff x u (x k) ≠ 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hu
  exact ⟨k, by rw [linearLetterCoeff_apply_letter x hx]; simpa using hk⟩

theorem letterSpanElement_apply {E R : Type} [DecidableEq E] [CommRing R] (x : Fin 3 → E) (u : Fin 3 → R)
    (w : List E) : letterSpanElement x u w = if h : w.length = 1 then LinearLetterCoeff x u (w.get ⟨0, by omega⟩) else 0 := by
  unfold letterSpanElement LinearLetterCoeff
  rw [Finsupp.finsetSum_apply]
  rcases w with _ | ⟨c, _ | ⟨d, w⟩⟩
  · simp [Finsupp.single_apply]
  · simp [Finsupp.single_apply]
  · simp [Finsupp.single_apply]

theorem exists_eq_smul_of_wordBracket_eq_zero {E K : Type} [DecidableEq E] [Field K] (x : Fin 3 → E)
    (hx : Function.Injective x) (u : Fin 3 → K) (hu : u ≠ 0) (f : List E →₀ K) (hf : M3Homog 1 f)
    (hz : wordBracket x u f = 0) : ∃ t : K, f = t • letterSpanElement x u := by
  obtain ⟨k, hk⟩ := exists_linearLetterCoeff_ne_zero x hx u hu
  refine ⟨(LinearLetterCoeff x u (x k))⁻¹ * f [x k], ?_⟩
  ext w
  rw [Finsupp.smul_apply, smul_eq_mul, letterSpanElement_apply]
  have h0 : ∀ v : List E, v.length ≠ 1 → f v = 0 := fun v hv => by
    by_contra hne; exact hv (hf v (Finsupp.mem_support_iff.mpr hne))
  rcases w with _ | ⟨c, _ | ⟨d, w⟩⟩
  · simp [h0 [] (by simp)]
  · have e := linearLetterCoeff_pow_mul_apply_append x u f hz (x k) [c] []
    simp only [List.length_singleton, pow_one, List.singleton_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, List.nil_append, List.replicate_one] at e
    simp only [List.length_singleton, dite_true, List.get_eq_getElem, List.getElem_cons_zero]
    calc f [c] = (LinearLetterCoeff x u (x k))⁻¹ * (LinearLetterCoeff x u (x k) * f [c]) := by
          rw [← mul_assoc, inv_mul_cancel₀ hk, one_mul]
      _ = _ := by rw [e]; ring
  · simp [h0 (c :: d :: w) (by simp)]

theorem eq_zero_of_wordBracket_eq_zero_of_replicate {E K : Type} [DecidableEq E] [Field K] (x : Fin 3 → E) (u : Fin 3 → K)
    (h : List E →₀ K) (d : ℕ) (hh : M3Homog d h) (hz : wordBracket x u h = 0) (a0 : E)
    (ha : LinearLetterCoeff x u a0 ≠ 0) (h0 : h (List.replicate d a0) = 0) : h = 0 := by
  ext w
  rw [Finsupp.zero_apply]
  by_cases hw : w.length = d
  · have e := linearLetterCoeff_pow_mul_apply_append x u h hz a0 w []
    rw [List.append_nil, List.nil_append, hw, h0, mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ ha)
  · by_contra hne; exact hw (hh w (Finsupp.mem_support_iff.mpr hne))

theorem apply_replicate_of_mem_rankThreeSymbolSubgroup {g : ℕ} (hg : 1 ≤ g) (f : IntWordComb (SL g)) (hf : f ∈ rankThreeSymbolSubgroup g hg) (d : ℕ)
    (hd : 2 ≤ d) (a : SL g) : f (List.replicate d a) = 0 := by
  have h3 := ((mem_rankThreeSymbolSubgroup_iff hg f).1 hf).2 d hd
  have e := congrArg (fun F => F ((List.replicate d a : List (SL g)) : Multiset (SL g))) h3
  simp only [Finsupp.zero_apply] at e
  unfold Finsupp.mapDomain at e
  rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single (List.replicate d a)] at e
  · rw [Finsupp.single_eq_same, Finsupp.filter_apply, if_pos (List.length_replicate)] at e
    exact e
  · intro l _ hl
    rw [Finsupp.single_apply, if_neg]
    intro hc
    exact hl (List.perm_replicate.mp (Multiset.coe_eq_coe.mp hc))
  · intro hn
    rw [Finsupp.notMem_support_iff.mp hn, Finsupp.single_zero, Finsupp.zero_apply]

theorem exists_eq_smul_of_wordBracket_eq_zero_modP (p : ℕ) [Fact p.Prime] (g : ℕ) (hg : 3 ≤ g) (u : Fin 3 → ZMod p) (hu : u ≠ 0)
    (f : ModPWordComb p (SL g)) (hf : M3Homog 1 f) (hz : wordBracket (rankThreeLetter g hg) u f = 0) :
    ∃ t : ZMod p, f = t • letterSpanElement (rankThreeLetter g hg) u :=
  exists_eq_smul_of_wordBracket_eq_zero _ (rankThreeLetter_injective g hg) u hu f hf hz

theorem red_eq_zero_of_wordBracket_eq_zero (p : ℕ) [Fact p.Prime] (g : ℕ) (hg : 3 ≤ g) (u : Fin 3 → ZMod p) (hu : u ≠ 0)
    (d : ℕ) (hd : 2 ≤ d) (f : IntWordComb (SL g)) (hf : f ∈ rankThreeSymbolSubgroup g (by omega)) (hh : M3Homog d f)
    (hz : wordBracket (rankThreeLetter g hg) u (wordCombModP p f) = 0) : wordCombModP p f = 0 := by
  obtain ⟨k, hk⟩ := exists_linearLetterCoeff_ne_zero _ (rankThreeLetter_injective g hg) u hu
  refine eq_zero_of_wordBracket_eq_zero_of_replicate _ u _ d ?_ hz _ hk ?_
  · intro l hl
    exact hh l (Finsupp.support_mapRange hl)
  · unfold wordCombModP
    rw [Finsupp.mapRange_apply, apply_replicate_of_mem_rankThreeSymbolSubgroup _ f hf d hd, Int.cast_zero]

end MagnusRankThree
end PadicSections
