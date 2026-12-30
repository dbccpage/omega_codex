import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
def IsFixedFieldWithPlaceMap {k : Type} [Field k] (M : CoordinatisedFunctionField k) (D : Subgroup (M.F ≃ₐ[RatFunc k] M.F)) (L : CoordinatisedFunctionField k) (i : L.F →ₐ[RatFunc k] M.F) (q : M.FunctionFieldPlace → L.FunctionFieldPlace) : Prop :=
  (∀ f, f ∈ i.range ↔ ∀ γ ∈ D, γ f = f) ∧ (∀ P f, f ∈ (q P).1 ↔ i f ∈ P.1) ∧ q.Surjective ∧ ∀ P Q, q P = q Q ↔ ∃ γ : D, ∀ f, γ.1 f ∈ Q.1 ↔ f ∈ P.1
def QuotientCurveGenusFormula : Prop := ForAllBaseFields fun k _ => ∀ (M : CoordinatisedFunctionField k) (D : Subgroup (M.F ≃ₐ[RatFunc k] M.F)) (S : Set M.FunctionFieldPlace), S.Finite →
  (∀ (γ : D) (P Q : M.FunctionFieldPlace), (∀ f, γ.1 f ∈ Q.1 ↔ f ∈ P.1) → P ∈ S → Q ∈ S) → (∀ (γ : D) (P : M.FunctionFieldPlace), (∀ f, γ.1 f ∈ P.1 ↔ f ∈ P.1) → γ = 1 ∨ P ∈ S) →
  ∃ (L : CoordinatisedFunctionField k) (i : L.F →ₐ[RatFunc k] M.F) (q : M.FunctionFieldPlace → L.FunctionFieldPlace), IsFixedFieldWithPlaceMap M D L i q ∧ 2 * (gen k M.F : ℤ) - 2 + S.ncard = Nat.card D * (2 * gen k L.F - 2 + (q '' S).ncard)
def InertiaGeneratorsExist : Prop := ForAllBaseFields fun k _ => ∀ (M : CoordinatisedFunctionField k) (D : Subgroup (M.F ≃ₐ[RatFunc k] M.F)) L i q (p : ℕ), IsFixedFieldWithPlaceMap M D L i q → p.Prime → IsElementaryAbelianQuotient p ⊥ D →
  ∃ x : L.FunctionFieldPlace → D, (∀ (P : M.FunctionFieldPlace) (γ : D), γ ∈ Subgroup.zpowers (x (q P)) ↔ ∀ f, γ.1 f ∈ P.1 ↔ f ∈ P.1) ∧
    ∀ T : Set L.FunctionFieldPlace, T.Finite → (∀ R ∉ T, x R = 1) → ∀ χ : D →* Multiplicative (ZMod p), ∏ᶠ R ∈ T, χ (x R) = 1
def UnramifiedQuotientRankBound : Prop := ForAllBaseFields fun k _ => ∀ (M : CoordinatisedFunctionField k) (D : Subgroup (M.F ≃ₐ[RatFunc k] M.F)) L i q (p : ℕ), IsFixedFieldWithPlaceMap M D L i q → p.Prime → IsElementaryAbelianQuotient p ⊥ D →
  ∀ I : Subgroup D, (∀ (P : M.FunctionFieldPlace) (γ : D), (∀ f, γ.1 f ∈ P.1 ↔ f ∈ P.1) → γ ∈ I) → Nat.card D ≤ p ^ (2 * gen k L.F) * Nat.card I
theorem loc_join (h1 : QuotientCurveGenusFormula) (h2 : InertiaGeneratorsExist) (h3 : UnramifiedQuotientRankBound) : ComponentQuotient := by
  intro k _ _ _ M D S m hm hS hm1 hm2
  obtain ⟨L, i, q, hq, hg⟩ := h1 k M D S hS (fun γ P Q h => hm1 γ P Q ((hm _ _ _).2 h)) (fun γ P h => hm2 γ P ((hm _ _ _).2 h))
  refine ⟨L, i, q, hq.1, hq.2.1, hq.2.2.1, fun P Q => by simp only [hm]; exact hq.2.2.2 P Q, hg, fun p hp he => ?_⟩
  obtain ⟨x, hx, hχ⟩ := h2 k M D L i q p hq hp he
  refine ⟨x, fun P γ => by rw [hm]; exact hx P γ, hχ _ (hS.image q) fun R hR => ?_, h3 k M D L i q p hq hp he _ fun P γ h => ?_⟩
  · obtain ⟨P, rfl⟩ := hq.2.2.1 R
    rcases hm2 _ P ((hm _ _ _).2 ((hx P _).1 (Subgroup.mem_zpowers _))) with h | h
    · exact h
    · exact absurd ⟨P, h, rfl⟩ hR
  · rcases hm2 _ P ((hm _ _ _).2 h) with h' | h'
    · rw [h']; exact one_mem _
    · exact (Subgroup.zpowers_le_of_mem (Subgroup.subset_closure (Set.mem_image_of_mem x (Set.mem_image_of_mem q h')))) ((hx P γ).2 h)
end ProPGrothendieck.NodalCurveReduction
