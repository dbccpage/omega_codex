import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.Approximation
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace ZeroSetFiniteness
theorem vanishesToOrder_sum {κ L ι : Type} [Field κ] [Field L] [Algebra κ L] {W : HPlace κ L} {K : ℕ} (S : Finset ι) (f : ι → L)
    (h : ∀ j ∈ S, VanishesToOrder₃ W K (f j)) : VanishesToOrder₃ W K (∑ j ∈ S, f j) := by
  induction S using Finset.induction_on with
  | empty => simpa using (vanishesToOrder_zero₂ : VanishesToOrder₃ W K 0)
  | insert j S hj ih =>
    rw [Finset.sum_insert hj]
    exact vanishesToOrder_add₂ (h j (Finset.mem_insert_self _ _)) (ih fun j' hj' => h j' (Finset.mem_insert_of_mem hj'))
section M
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
theorem finite_setOf_valuation_aeval_red_ne_one {u : F} (hu : u = M.t ∨ u = M.t⁻¹) (δ : Polynomial κ) (hδ : δ ≠ 0) :
    {w : M.SpecialFibrePlace | M.red w.1 u ∈ w.2.1 ∧ w.2.1.valuation (aeval (M.red w.1 u) δ) ≠ 1}.Finite := by
  have := residueField_isAlgClosed_of_constants b
  have hsub : {w : M.SpecialFibrePlace | M.red w.1 u ∈ w.2.1 ∧ w.2.1.valuation (aeval (M.red w.1 u) δ) ≠ 1} ⊆
      ⋃ i, Sigma.mk i '' {W : HPlace κ (M.Fb i) | W.1.valuation (aeval (M.red i u) δ) ≠ 1} := by
    rintro ⟨i, W⟩ ⟨-, h⟩; exact Set.mem_iUnion.2 ⟨i, W, h, rfl⟩
  exact (Set.finite_iUnion fun i => (finite_valuation_ne_one₂ (M.rd i).1 (aeval_red_ne_zero M hu i hδ)).image _).subset hsub
theorem key (hM1 : M1) (hGu : GoodPlaceSeparatedUniformizer) (hCd : ConductorPolynomialExists) {u : F} (hu : u = M.t ∨ u = M.t⁻¹) :
    ∃ m : ℕ, ∀ g : ∀ i, M.Fb i, (∀ w : M.SpecialFibrePlace, M.red w.1 u ∈ w.2.1 → g w.1 ∈ w.2.1 ∧ (¬ M.Gd w → VanishesToOrder₃ w.2 m (g w.1))) →
      ∃ a ∈ IntegralOverChart b u, ∀ i, M.red i a = g i := by
  have := residueField_isAlgClosed_of_constants b
  obtain ⟨δ, hδ, hCδ⟩ := hCd l Ω κ F b M u hu
  have hZ := finite_setOf_valuation_aeval_red_ne_one M hu δ hδ
  set T := hZ.toFinset with hTdef
  have hTm : ∀ w ∈ T, M.red w.1 u ∈ w.2.1 ∧ w.2.1.valuation (aeval (M.red w.1 u) δ) ≠ 1 :=
    fun w hw => hZ.mem_toFinset.1 hw
  have hord : ∀ w ∈ T, ∃ m : ℕ, ∀ s, IsUnif w.2 s → w.2.1.valuation s ^ m ≤ w.2.1.valuation (aeval (M.red w.1 u) δ) :=
    fun w _ => ord_bd (M.rd w.1).1 w.2 (aeval_red_ne_zero M hu w.1 hδ)
  choose! mf hmf using hord
  refine ⟨T.sup mf, fun g hg => ?_⟩
  set m := T.sup mf with hm
  set G := T.filter (fun w => M.Gd w) with hG
  have hgood : ∀ w ∈ G, ∃ x : IntegralClosureSubalgebra.I b u, VanishesToOrder₃ w.2 m (g w.1 - rh M hM1 hu w.1 x) ∧
      ∀ w' ∈ T, w' ≠ w → VanishesToOrder₃ w'.2 m (rh M hM1 hu w'.1 x) := by
    intro w hwG
    obtain ⟨hwT, hGd⟩ := Finset.mem_filter.1 hwG
    have hwu := (hTm w hwT).1
    obtain ⟨hsep, π, hπI, hπ⟩ := hGu l Ω κ F b M u hu w hwu hGd
    obtain ⟨e, he1, he0⟩ := eps M hM1 hu hwu (T.erase w) (fun w' hw' => by
      obtain ⟨hne, hT'⟩ := Finset.mem_erase.1 hw'
      exact ⟨(hTm w' hT').1, hsep w' (hTm w' hT').1 hne⟩) m
    obtain ⟨P, hP⟩ := approx M hM1 hu (w := w) ⟨π, hπI⟩ hπ (hg w hwu).1 m
    refine ⟨e * P, ?_, ?_⟩
    · have hPm := rh_mem_of_red_mem M hM1 hu w hwu P
      have e2 : g w.1 - rh M hM1 hu w.1 (e * P) =
          (g w.1 - rh M hM1 hu w.1 P) - (rh M hM1 hu w.1 e - 1) * rh M hM1 hu w.1 P := by rw [map_mul]; ring
      rw [e2]; exact vanishesToOrder_sub₂ hP (vanishesToOrder_mul_right he1 hPm)
    · intro w' hw' hne
      rw [map_mul]
      exact vanishesToOrder_mul_right (he0 w' (Finset.mem_erase.2 ⟨hne, hw'⟩)) (rh_mem_of_red_mem M hM1 hu w' (hTm w' hw').1 P)
  choose! xf hxf using hgood
  set h : IntegralClosureSubalgebra.I b u := ∑ w ∈ G, xf w with hh
  have hsm : ∀ w ∈ T, VanishesToOrder₃ w.2 m (g w.1 - rh M hM1 hu w.1 h) := by
    intro w hwT
    have hwu := (hTm w hwT).1
    rw [hh, map_sum]
    by_cases hGd : M.Gd w
    · have hwG : w ∈ G := Finset.mem_filter.2 ⟨hwT, hGd⟩
      rw [← Finset.add_sum_erase G _ hwG]
      have e3 : g w.1 - (rh M hM1 hu w.1 (xf w) + ∑ x ∈ G.erase w, rh M hM1 hu w.1 (xf x)) =
          (g w.1 - rh M hM1 hu w.1 (xf w)) - ∑ x ∈ G.erase w, rh M hM1 hu w.1 (xf x) := by ring
      rw [e3]
      refine vanishesToOrder_sub₂ (hxf w hwG).1 (vanishesToOrder_sum _ _ fun w' hw' => ?_)
      obtain ⟨hne, hw'G⟩ := Finset.mem_erase.1 hw'
      exact (hxf w' hw'G).2 w hwT (Ne.symm hne)
    · refine vanishesToOrder_sub₂ ((hg w hwu).2 hGd) (vanishesToOrder_sum _ _ fun w' hw'G => ?_)
      have hne : w ≠ w' := fun he => hGd (he ▸ (Finset.mem_filter.1 hw'G).2)
      exact (hxf w' hw'G).2 w hwT hne
  have hf0 : ∀ i, aeval (M.red i u) δ ≠ 0 := fun i => aeval_red_ne_zero M hu i hδ
  have hy : ∀ w : M.SpecialFibrePlace, M.red w.1 u ∈ w.2.1 →
      (g w.1 - rh M hM1 hu w.1 h) / aeval (M.red w.1 u) δ ∈ w.2.1 := by
    intro w hwu
    apply (w.2.1.valuation_le_one_iff _).1
    rw [map_div₀]
    have hv0 : 0 < w.2.1.valuation (aeval (M.red w.1 u) δ) := zero_lt_iff.2 (by simpa using hf0 w.1)
    refine (div_le_one₀ hv0).2 ?_
    by_cases hwT : w ∈ T
    · obtain ⟨s, hs⟩ := unif_ex (M.rd w.1).1 w.2
      refine le_trans (hsm w hwT s hs) (le_trans ?_ (hmf w hwT s hs))
      exact pow_le_pow_of_le_one zero_le hs.1.le (Finset.le_sup hwT)
    · have h1 : w.2.1.valuation (aeval (M.red w.1 u) δ) = 1 := by
        by_contra hne; exact hwT (hZ.mem_toFinset.2 ⟨hwu, hne⟩)
      rw [h1]
      exact vle (sub_mem (hg w hwu).1 (rh_mem_of_red_mem M hM1 hu w hwu h))
  obtain ⟨a', ha', hred⟩ := hCδ (fun i => (g i - rh M hM1 hu i h) / aeval (M.red i u) δ) hy
  refine ⟨a' + h.1, (IntegralClosureSubalgebra.mem_It_iff_mem_I).2 (Subalgebra.add_mem _ ((IntegralClosureSubalgebra.mem_It_iff_mem_I).1 ha') h.2), fun i => ?_⟩
  rw [red_add M (itV M hM1 hu ha' i) (itV M hM1 hu h.2 i), hred i, mul_div_cancel₀ _ (hf0 i), ← rh_eq_red M hM1 hu i h]
  ring
end M
end ZeroSetFiniteness
theorem specialFibreConductor_of_finite_badPlaces (hM1 : M1) (hBd : FinitelyManyBadPlaces) (hGu : GoodPlaceSeparatedUniformizer) (hCd : ConductorPolynomialExists) : M3 := by
  intro l _ Ω κ F _ _ _ _ b M
  refine ⟨hBd l Ω κ F b M, ?_⟩
  obtain ⟨m1, h1⟩ := ZeroSetFiniteness.key M hM1 hGu hCd (Or.inl rfl)
  obtain ⟨m2, h2⟩ := ZeroSetFiniteness.key M hM1 hGu hCd (Or.inr rfl)
  refine ⟨max m1 m2, fun u hu g hg => ?_⟩
  rcases hu with rfl | rfl
  · exact h1 g fun w hw => ⟨(hg w hw).1, fun hb s hs =>
      le_trans ((hg w hw).2 hb s hs) (pow_le_pow_of_le_one zero_le hs.1.le (le_max_left _ _))⟩
  · exact h2 g fun w hw => ⟨(hg w hw).1, fun hb s hs =>
      le_trans ((hg w hw).2 hb s hs) (pow_le_pow_of_le_one zero_le hs.1.le (le_max_right _ _))⟩
end PadicSections.G.LocalCurveModels
