import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NetClassMap.KeyRelation

noncomputable section

namespace PadicSections
namespace G

theorem netCombinatorialStep_holds : E3Comb := by
  intro k _ A _ A0 cc t Red De PL PL' ι _ c' cPT evb hA0 hRed hM hV hO hev hE
  classical
  haveI : Fintype ι := Fintype.ofFinite ι
  let rT : ι → MvPolynomial (Fin 3 ⊕ Fin 3) k := fun T =>
    if h : {P | ¬ cc (cPT P T)}.Infinite then Classical.choose (hE T h) else 1
  refine ⟨∏ T, rT T, ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro T _
    simp only [rT]
    split_ifs with h
    · exact (Classical.choose_spec (hE T h)).1
    · exact one_ne_zero
  · intro s hs
    have hRs := hRed s hs
    let ET : ι → Set PL := fun T =>
      if h : {P | ¬ cc (cPT P T)}.Infinite then
        {P | ¬ ∀ s s', Red s → Red s' → MvPolynomial.eval s De ≠ 0 →
          MvPolynomial.eval s' De ≠ 0 → MvPolynomial.eval s (evb T P) ≠ 0 →
          cc (cPT P T + t s - t s') →
            MvPolynomial.eval (Sum.elim s s') (Classical.choose (hE T h)) = 0}
      else {P | ¬ cc (cPT P T)}
    have hET : ∀ T, (ET T).Finite := by
      intro T
      simp only [ET]
      split_ifs with h
      · exact (Classical.choose_spec (hE T h)).2
      · exact Set.not_infinite.mp h
    let Φ : Set PL := (⋃ T, ET T) ∪ ⋃ T, {P | MvPolynomial.eval s (evb T P) = 0}
    have hΦ : Φ.Finite :=
      (Set.finite_iUnion hET).union (Set.finite_iUnion fun T => hev T s hRs)
    obtain ⟨Φ', hΦ', hmatch⟩ := hM Φ hΦ
    obtain ⟨Sg, hSg, hSgP⟩ := hV (Φ' ∪ {P' | cc (c' P')}) (hΦ'.union hO)
    refine ⟨Sg, hSg, ?_⟩
    intro s' hs' hde
    have hmem : t s - t s' ∈ A0 := A0.sub_mem (hA0 s) (hA0 s')
    obtain ⟨P', hP', hcc⟩ := hSgP _ hmem hde
    have hP'1 : P' ∉ Φ' := fun h => hP' (Or.inl h)
    have hP'2 : ¬ cc (c' P') := fun h => hP' (Or.inr h)
    obtain ⟨P, hP, T, hPT⟩ := hmatch P' hP'1
    have hnc : ¬ cc (cPT P T) := by rw [hPT]; exact hP'2
    have hP1 : P ∉ ET T := fun h => hP (Or.inl (Set.mem_iUnion.mpr ⟨T, h⟩))
    have hP2 : MvPolynomial.eval s (evb T P) ≠ 0 := fun h =>
      hP (Or.inr (Set.mem_iUnion.mpr ⟨T, h⟩))
    have hT : {P | ¬ cc (cPT P T)}.Infinite := by
      by_contra h
      apply hP1
      simp only [ET, dif_neg h]
      exact hnc
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ T) ?_
    simp only [rT, dif_pos hT]
    simp only [ET, dif_pos hT] at hP1
    have hall := Classical.byContradiction fun hh => hP1 hh
    exact hall s s' hRs (hRed s' hs') hs hs' hP2 (by rw [add_sub_assoc, hPT]; exact hcc)

end G
end PadicSections

end
