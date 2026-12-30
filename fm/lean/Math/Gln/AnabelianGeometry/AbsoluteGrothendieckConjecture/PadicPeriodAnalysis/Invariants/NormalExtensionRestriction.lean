import Mathlib

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.AxStep

open Polynomial

theorem exists_algHom_restrict_normal_of_ringHom {F : Type} [Field F] {L : Type} [Field L] [Algebra F L] [Normal F L]
    {Dd : Type} [CommRing Dd] [IsDomain Dd] (j : L →+* Dd) (hj : Function.Injective j)
    (τ : Dd →+* Dd) (hτ : ∀ c : F, τ (j (algebraMap F L c)) = j (algebraMap F L c)) :
    ∃ e : L →ₐ[F] L, ∀ l, j (e l) = τ (j l) := by
  classical
  have key : ∀ l : L, ∃ r : L, j r = τ (j l) := by
    intro l
    have hint : IsIntegral F l := Algebra.IsIntegral.isIntegral l
    set Q := (minpoly F l).map (algebraMap F L) with hQdef
    have hQs : Q.Splits := Normal.splits inferInstance l
    have hQm : Q.Monic := (minpoly.monic hint).map _
    have hQ := hQs.eq_prod_roots_of_monic hQm
    have hc : (Q.map j).map τ = Q.map j := by
      ext n
      simp only [Polynomial.coeff_map, hQdef]
      exact hτ _
    have hQl : (Q.map j).eval (j l) = 0 := by
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hQdef, Polynomial.eval_map,
        ← Polynomial.aeval_def, minpoly.aeval, map_zero]
    have h0 : (Q.map j).eval (τ (j l)) = 0 := by
      have : (Q.map j).eval (τ (j l)) = τ ((Q.map j).eval (j l)) := by
        conv_lhs => rw [← hc]
        rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
      rw [this, hQl, map_zero]
    rw [hQ, Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map,
      Multiset.map_map, Multiset.prod_eq_zero_iff] at h0
    obtain ⟨r, -, hr0⟩ := Multiset.mem_map.mp h0
    refine ⟨r, ?_⟩
    simp only [Function.comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hr0
    exact (sub_eq_zero.mp hr0).symm
  choose e he using key
  have hinj : ∀ a b : L, j a = j b → a = b := fun a b h => hj h
  have h1 : e 1 = 1 := hinj _ _ (by rw [he, map_one, map_one])
  have hm : ∀ a b, e (a * b) = e a * e b :=
    fun a b => hinj _ _ (by rw [he, map_mul, map_mul, map_mul, he, he])
  have h0 : e 0 = 0 := hinj _ _ (by rw [he, map_zero, map_zero])
  have ha : ∀ a b, e (a + b) = e a + e b :=
    fun a b => hinj _ _ (by rw [he, map_add, map_add, map_add, he, he])
  have hcm : ∀ c : F, e (algebraMap F L c) = algebraMap F L c :=
    fun c => hinj _ _ (by rw [he, hτ])
  exact ⟨⟨⟨⟨⟨e, h1⟩, hm⟩, h0, ha⟩, hcm⟩, fun l => he l⟩

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.AxStep
