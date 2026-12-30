import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.SimplePoleFunctions

namespace AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped IntermediateField
noncomputable section

section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem eq_zero_of_mem_WW_single_of_genus_zero (hg : gen k F = 0) (P : Place k F) (f : F) (hf : f ∈ WW (Finsupp.single P 1 : Dv k F)) : f = 0 := by
  classical
  rcases hf with h | h
  · exact h
  by_contra h0
  have hs := ((riemannRochTheorem_holds k F (Finsupp.single P 1)).2.2.2 f h0).2
  have hfin := ((w63_Ord k F).2.1 f).2
  have hnn : ∀ V, 0 ≤ formOrder₂ V f := fun V => le_trans (by
    rw [Finsupp.single_apply]; split_ifs <;> norm_num) (h V)
  have h1 := single_le_finsum P hfin hnn
  have h2 : 1 ≤ formOrder₂ P f := by simpa using h P
  rw [hg] at hs
  omega

theorem dm_LL_single_eq_two_of_genus_zero (hg : gen k F = 0) (P : Place k F) : dm k (LL (Finsupp.single P 1 : Dv k F)) = 2 := by
  have h := (riemannRochTheorem_holds k F (Finsupp.single P 1)).2.2.1
  have hW : dm k (WW (Finsupp.single P 1 : Dv k F)) = 0 := by
    have : Submodule.span k (WW (Finsupp.single P 1 : Dv k F)) = ⊥ :=
      Submodule.span_eq_bot.2 fun f hf => eq_zero_of_mem_WW_single_of_genus_zero hg P f hf
    rw [dm, this, finrank_bot]
  have hd : deg (Finsupp.single P 1 : Dv k F) = 1 := by
    simp [deg, Finsupp.sum_single_index]
  rw [hW, hd, hg] at h
  omega

theorem exists_generator_simple_pole_of_genus_zero (hg : gen k F = 0) (P : Place k F) :
    ∃ τ : F, k⟮τ⟯ = ⊤ ∧ ord P τ = -1 ∧ ∀ V, V ≠ P → 0 ≤ ord V τ := by
  classical
  have hdm := dm_LL_single_eq_two_of_genus_zero hg P
  obtain ⟨τ, hτ, hnc⟩ : ∃ τ ∈ LL (Finsupp.single P 1 : Dv k F), τ ∉ Set.range (algebraMap k F) := by
    by_contra hc
    push Not at hc
    have hle : Submodule.span k (LL (Finsupp.single P 1 : Dv k F)) ≤ Submodule.span k {(1 : F)} := by
      rw [Submodule.span_le]
      intro f hf
      obtain ⟨c, rfl⟩ := hc f hf
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      exact ⟨c, (Algebra.algebraMap_eq_smul_one c).symm⟩
    have h1 := Submodule.finrank_mono hle
    have h2 : Module.finrank k (k ∙ (1 : F)) = 1 := finrank_span_singleton one_ne_zero
    rw [dm] at hdm
    omega
  have ht : Transcendental k τ := by
    intro ha
    obtain ⟨c, hc⟩ := const_of_algebraic ha
    exact hnc ⟨c, hc.symm⟩
  have hτ0 : τ ≠ 0 := fun h0 => hnc ⟨0, by rw [h0, map_zero]⟩
  have hb : ∀ V, -(Finsupp.single P (1 : ℤ)) V ≤ ord V τ := by
    rcases hτ with h | h
    · exact absurd h hτ0
    · exact h
  have hV : ∀ V, V ≠ P → 0 ≤ ord V τ := fun V hV => by
    have := hb V
    rwa [Finsupp.single_eq_of_ne hV, neg_zero] at this
  have hP : -1 ≤ ord P τ := by simpa using hb P
  obtain ⟨hfd, hPr⟩ := poleDivisorDegree_holds k F τ ht
  have hsum : ∑ᶠ V : Place k F, max 0 (-ord V τ) = max 0 (-ord P τ) :=
    finsum_eq_single _ P fun V hV' => max_eq_left (by have := hV V hV'; omega)
  rw [hsum] at hPr
  have hpos : 0 < Module.finrank k⟮τ⟯ F := Module.finrank_pos
  have h1 : Module.finrank k⟮τ⟯ F = 1 := by
    have : max 0 (-ord P τ) ≤ 1 := max_le (by norm_num) (by omega)
    omega
  refine ⟨τ, eq_top_of_finrank_eq_one _ h1, ?_, hV⟩
  rw [h1] at hPr
  rcases le_total 0 (-ord P τ) with h' | h'
  · rw [max_eq_right h'] at hPr; omega
  · rw [max_eq_left h'] at hPr; norm_num at hPr

end
end
end AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
