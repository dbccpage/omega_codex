import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Reduction
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitUnionBound.ExceptionalFraction

noncomputable section

namespace PadicSections
namespace G
namespace DigitBackgroundSet

open Finset KummerReductionSourceData BackgroundBlockBounds DigitWordValues ExceptionalSetUnion ExceptionalFractionLimit

open Classical

private theorem et_pos_and_le_one (K : Type) [Field K] (X : Src K) (hq : 2 < qq X) (len : ℕ) :
    0 < et X len ∧ et X len ≤ 1 := by
  unfold et
  have hM : (1 : ℝ) ≤ (((3 * qq X) ^ (X.J - 1) * qq X ^ X.t : ℕ) : ℝ) := by
    have : 1 ≤ (3 * qq X) ^ (X.J - 1) * qq X ^ X.t := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact_mod_cast this
  have h0 : (0 : ℝ) < (((3 * qq X) ^ (X.J - 1) * qq X ^ X.t : ℕ) : ℝ)⁻¹ := by positivity
  have h1 : (((3 * qq X) ^ (X.J - 1) * qq X ^ X.t : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  exact ⟨pow_pos h0 _, pow_le_one₀ h0.le h1⟩

private theorem exists_one_sub_et_pow_le (K : Type) [Field K] (X : Src K) (hq : 2 < qq X) (wj : Fin X.J → List (Idx X.J X.t → ℕ))
    (ε : ℝ) (hε : 0 < ε) : ∃ N, 1 ≤ N ∧ ∀ j, (1 - et X (wj j).length) ^ N ≤ ε := by
  have hj : ∀ j, ∃ Nj : ℕ, (1 - et X (wj j).length) ^ Nj < ε := fun j =>
    exists_pow_lt_of_lt_one hε (by linarith [(et_pos_and_le_one K X hq (wj j).length).1])
  choose Nj hNj using hj
  refine ⟨1 + ∑ j, Nj j, by omega, fun j => ?_⟩
  have h0 : 0 ≤ 1 - et X (wj j).length := by linarith [(et_pos_and_le_one K X hq (wj j).length).2]
  have h1 : 1 - et X (wj j).length ≤ 1 := by linarith [(et_pos_and_le_one K X hq (wj j).length).1]
  have hle : Nj j ≤ 1 + ∑ j, Nj j := by
    have := Finset.single_le_sum (f := Nj) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j); omega
  exact le_trans (pow_le_pow_of_le_one h0 h1 hle) (hNj j).le

end DigitBackgroundSet
end G
end PadicSections


namespace PadicSections
namespace G
namespace DigitBackgroundSet

open Finset KummerReductionSourceData BackgroundBlockBounds DigitWordValues ExceptionalSetUnion ExceptionalFractionLimit

open Classical

theorem digit_union_bound_holds {K : Type} [Field K] : Un (K := K) := by
  intro hPos hRot hEst p X hX hq hFar hInd wep wj f1 f2 n₀ b₀ Bad hwep hwj hwl hwjl hf1 hf2 hbg hBad
  have hq0 : 0 < qq X := by omega
  set β : ℝ := ((qq X : ℝ) ^ (X.t * wep.length))⁻¹ with hβdef
  have hβ : 0 < β := by positivity
  set ε : ℝ := β / (4 * ((X.J : ℝ) + 1)) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨N, hN1, hNe⟩ := exists_one_sub_et_pow_le K X hq wj ε hε
  have hblt := blk_lt X wj f1 f2 N hf1 hf2 hwjl
  obtain ⟨i1, hi1⟩ := hPos p X hX hFar wep.length (blkOf X wj f1 f2 N).length n₀
  obtain ⟨i2, hi2⟩ := hEst p X hX hq hFar hInd wep wj f1 f2 hwep hwj hwl hwjl hf1 hf2 hbg N hN1 ε hε
  obtain ⟨i3, hi3⟩ := eventually X hq hRot wep (blkOf X wj f1 f2 N) hwl hblt b₀ Bad hBad ε hε
  obtain ⟨hn0, ta, hPOK⟩ := hi1 (i1 + i2 + i3) (by omega)
  obtain ⟨hE0, hNC⟩ := hi2 (i1 + i2 + i3) (by omega) ta hPOK
  have hbd := hi3 (i1 + i2 + i3) (by omega) ta
  set i := i1 + i2 + i3
  set blk := blkOf X wj f1 f2 N with hblk
  have hU := union_frac (q := qq X) (i := i)
    (fun h => ∀ x (hx : x < wep.length), ∀ r : Fin X.t,
        uL X i.factorial (dW X wep blk i ta h) x (Sum.inr r) = wep.get ⟨x, hx⟩ (Sum.inr r))
    (fun h => (∀ x (hx : x < wep.length), ∀ r : Fin X.t,
        uL X i.factorial (dW X wep blk i ta h) x (Sum.inr r) = wep.get ⟨x, hx⟩ (Sum.inr r)) ∧
      (∀ j, ∃ c < N, CopyOccurs X wj (offOf X wj f1 N) i.factorial ta (dW X wep blk i ta h) j c) ∧
      ¬ (aOf X i.factorial (dW X wep blk i ta h) ∈ Bad i.factorial ∨
        ∃ w, aOf X i.factorial (dW X wep blk i ta h) w = 0))
    (fun h => aOf X i.factorial (dW X wep blk i ta h) ∈ Bad i.factorial ∨
        ∃ w, aOf X i.factorial (dW X wep blk i ta h) w = 0)
    (fun j h => ¬ ∃ c < N, CopyOccurs X wj (offOf X wj f1 N) i.factorial ta (dW X wep blk i ta h) j c)
    (by
      intro h hE
      by_cases h1 : ∀ j, ∃ c < N, CopyOccurs X wj (offOf X wj f1 N) i.factorial ta (dW X wep blk i ta h) j c
      · by_cases h2 : aOf X i.factorial (dW X wep blk i ta h) ∈ Bad i.factorial ∨
            ∃ w, aOf X i.factorial (dW X wep blk i ta h) w = 0
        · exact Or.inr (Or.inr h2)
        · exact Or.inl ⟨hE, h1, h2⟩
      · push Not at h1
        obtain ⟨j, hj⟩ := h1
        exact Or.inr (Or.inl ⟨j, by push Not; exact hj⟩))
  have hS : ∑ j : Fin X.J, frac (q := qq X) (i := i) (fun h => ¬ ∃ c < N,
      CopyOccurs X wj (offOf X wj f1 N) i.factorial ta (dW X wep blk i ta h) j c) ≤ (X.J : ℝ) * (2 * ε) := by
    calc _ ≤ ∑ _j : Fin X.J, 2 * ε := by
          apply Finset.sum_le_sum; intro j _
          have := hNC j; have := hNe j; linarith
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hkey : (2 * (X.J : ℝ) + 2) * ε = β / 2 := by rw [hεdef]; field_simp; ring
  have hpos : 0 < frac (q := qq X) (i := i) (fun h => (∀ x (hx : x < wep.length), ∀ r : Fin X.t,
        uL X i.factorial (dW X wep blk i ta h) x (Sum.inr r) = wep.get ⟨x, hx⟩ (Sum.inr r)) ∧
      (∀ j, ∃ c < N, CopyOccurs X wj (offOf X wj f1 N) i.factorial ta (dW X wep blk i ta h) j c) ∧
      ¬ (aOf X i.factorial (dW X wep blk i ta h) ∈ Bad i.factorial ∨
        ∃ w, aOf X i.factorial (dW X wep blk i ta h) w = 0)) := by
    linarith
  obtain ⟨h, hE, hC, hnB⟩ : ∃ h : FreeDigitWord (qq X) i, (∀ x (hx : x < wep.length), ∀ r : Fin X.t,
        uL X i.factorial (dW X wep blk i ta h) x (Sum.inr r) = wep.get ⟨x, hx⟩ (Sum.inr r)) ∧
      (∀ j, ∃ c < N, CopyOccurs X wj (offOf X wj f1 N) i.factorial ta (dW X wep blk i ta h) j c) ∧
      ¬ (aOf X i.factorial (dW X wep blk i ta h) ∈ Bad i.factorial ∨
        ∃ w, aOf X i.factorial (dW X wep blk i ta h) w = 0) := by
    by_contra hne
    push Not at hne
    have hfalse : ∀ h : FreeDigitWord (qq X) i, ¬ ((∀ x (hx : x < wep.length), ∀ r : Fin X.t,
        uL X i.factorial (dW X wep blk i ta h) x (Sum.inr r) = wep.get ⟨x, hx⟩ (Sum.inr r)) ∧
      (∀ j, ∃ c < N, CopyOccurs X wj (offOf X wj f1 N) i.factorial ta (dW X wep blk i ta h) j c) ∧
      ¬ (aOf X i.factorial (dW X wep blk i ta h) ∈ Bad i.factorial ∨
        ∃ w, aOf X i.factorial (dW X wep blk i ta h) w = 0)) :=
      fun h ⟨a1, a2, a3⟩ => a3 (hne h a1 a2)
    have hfun : (fun h : FreeDigitWord (qq X) i => (∀ x (hx : x < wep.length), ∀ r : Fin X.t,
        uL X i.factorial (dW X wep blk i ta h) x (Sum.inr r) = wep.get ⟨x, hx⟩ (Sum.inr r)) ∧
      (∀ j, ∃ c < N, CopyOccurs X wj (offOf X wj f1 N) i.factorial ta (dW X wep blk i ta h) j c) ∧
      ¬ (aOf X i.factorial (dW X wep blk i ta h) ∈ Bad i.factorial ∨
        ∃ w, aOf X i.factorial (dW X wep blk i ta h) w = 0)) = fun _ => False :=
      funext fun h => propext ⟨hfalse h, False.elim⟩
    rw [hfun] at hpos
    unfold frac at hpos
    simp at hpos
  choose c hc using hC
  push Not at hnB
  obtain ⟨hnBad, hnz⟩ := hnB
  have hnz' : ∀ w, aOf X i.factorial (dW X wep blk i ta h) w ≠ 0 := hnz
  obtain ⟨hL, hB, hwrap, hd0, hdab, hjj, hjb, hjjj, -, -⟩ := hPOK
  have hdlt := digitWord_lt_base X wep blk i ta h hq0 hwl (fun l hl w => hblt l hl w)
  have hdmod := digitWord_mod_factorial X wep blk i ta h
  obtain ⟨hval, hprj⟩ := hRot X (by omega) i.factorial (Nat.factorial_pos i) (dW X wep blk i ta h)
    hdlt hdmod hnz'
  have : NeZero i.factorial := ⟨(Nat.factorial_pos i).ne'⟩
  have hpw : ∀ j, ∀ x (hx : x < wep.length), dW X wep blk i ta h
      ((i.factorial - (X.la j i.factorial).val + x) % i.factorial) = prj j (wep.get ⟨x, hx⟩) :=
    fun j x hx => digitWord_wep_eq_prj X wep blk i ta h hL hB hjj hjb j x hx
  have hpb : ∀ x (hx : x < blk.length), dW X wep blk i ta h ((ta + x) % i.factorial) = blk.get ⟨x, hx⟩ :=
    fun x hx => digitWord_block_eq X wep blk i ta h hL hB hjj hjb x hx
  have hbg' : ∀ x, x < i.factorial → (∀ j, x ∉ arc i.factorial (i.factorial - (X.la j i.factorial).val) wep.length) →
      x ∉ arc i.factorial ta blk.length → InBackground (qq X) (dW X wep blk i ta h x) :=
    fun x hx h1 h2 => digitWord_inBackground X wep blk i ta h x hx h1 h2
  have huw : ∀ x (hx : x < wep.length), uL X i.factorial (dW X wep blk i ta h) x = wep.get ⟨x, hx⟩ := by
    intro x hx
    funext idx
    rcases idx with ⟨j, w⟩ | r
    · show prj j (uL X i.factorial (dW X wep blk i ta h) x) w = prj j (wep.get ⟨x, hx⟩) w
      rw [hprj j x]
      have hla := ZMod.val_lt (X.la j i.factorial)
      have e : x + i.factorial - (X.la j i.factorial).val = i.factorial - (X.la j i.factorial).val + x := by omega
      rw [e, hpw j x hx]
    · exact hE x hx r
  have huc : ∀ j, c j < N ∧ ∀ x (hx : x < (wj j).length),
      uL X i.factorial (dW X wep blk i ta h)
        (ta + (X.la j i.factorial).val + offOf X wj f1 N j + c j * (wj j).length + x) = (wj j).get ⟨x, hx⟩ := by
    intro j
    refine ⟨(hc j).1, fun x hx => ?_⟩
    have hco := (hc j).2 x hx
    funext idx
    rcases idx with ⟨j', w⟩ | r
    · show prj j' (uL X i.factorial (dW X wep blk i ta h) _) w = prj j' ((wj j).get ⟨x, hx⟩) w
      rw [hprj j']
      by_cases hjj' : j' = j
      · subst hjj'
        have hg := blk_get X wj f1 f2 N j' (c j') x (hc j').1 hx
        rw [← hblk] at hg
        have hlt : offOf X wj f1 N j' + c j' * (wj j').length + x < blk.length := by
          by_contra hcon
          rw [List.getElem?_eq_none (by omega)] at hg
          simp at hg
        have e : ta + (X.la j' i.factorial).val + offOf X wj f1 N j' + c j' * (wj j').length + x +
            i.factorial - (X.la j' i.factorial).val =
            (ta + (offOf X wj f1 N j' + c j' * (wj j').length + x)) + i.factorial := by omega
        rw [e, Nat.add_mod_right, hpb _ hlt]
        rw [List.getElem?_eq_getElem hlt] at hg
        have := Option.some_injective _ hg
        rw [List.get_eq_getElem]; exact congrFun this w
      · exact congrFun (hco.2 j' hjj') w
    · exact hco.1 r
  exact ⟨N, hN1, i, dW X wep blk i ta h, ta, c, hn0, hnBad, hnz' 0, hnz' 1, hnz' 2, hdlt, hdmod, hval, hprj, hB,
    hpw, hpb, hbg', huw, huc, hL, hwrap, hd0, hdab, hjj, hjb, hjjj⟩

end DigitBackgroundSet
end G
end PadicSections



