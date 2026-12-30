import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTranslates.FixedScale

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.LatticeTranslates

open RamanujanBound PartialClassEmbedding Filter Topology GaussianFoundations.Laurent Tests.Filtration
open Transport (Dom IsAmple)
open Grand.Limit (Divisors IsConvex)
open scoped ENNReal NNReal

variable {d : ℕ} [NeZero d]

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

attribute [local irreducible] spanned

variable (d) in
set_option maxHeartbeats 400000 in
theorem exists_translate_test_bound (K : ℕ) : ∃ C : ℕ, 0 < C ∧ ∀ {P : Type} [Divisors P] {X : Model P d} {H}, X.IsBig H → IsLarge H → ∀ c ≥ (2 * d : ℝ), ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ m, ∃ ε > 0,
    ∀ {I κ : Type} {l : Filter I} {E : I → P → ℝ} {h q : I → (convex P).Convex} {g : I → _} {ρ : I → P → P} {T : ∀ i, PartialClassEmbedding.Test (X.self.all.axes (h i))}
      {D : ∀ i, PartialClassEmbedding.Test (X.self.all.axes (q i))} {z : ∀ i, κ → Deg (q i)} {R V : I → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)] [∀ i, AddCommGroup (V i)]
      [∀ i, Module (R i) (V i)] {w : ∀ i, X.self.flat.Fn →+* Module.End (R i) (V i)} {Z : ∀ i, Bool → _} {a : I → Bool → ℝ} {η ζ : ℝ≥0} {s A : ℝ},
      (∀ i, Differs (T i) (ρ i) s (D i)) → (∀ i, IsConvex (E i) ∧ 0 ≤ E i ∧ (h i).1 = H + E i) → HasDeepNorm X l D z A → A ∈ Set.Ioc 0 1 → 0 < η → 1 ≤ s →
      (∀ᶠ i in l, (T i).IsPlain ∧ Moves (X := X) (g i) (ρ i) ∧ E i ∘ ρ i = E i ∧ H ∘ ρ i ∈ ball X H ε ∧ IsPair (w i) (T i) (.range (z i ·)) c δ C m η ζ (Z i) (a i) ∧
        ∀ k, 0 ≤ (z i k).1 ∧ (convex P).Dominates ((C : ℝ)⁻¹ • E i) (z i k)) →
      ∀ᶠ i in l, ∃ b : Bool → ℝ, |b true - b false - (a i true - a i false)| ≤ s * C * (η + A * ζ) ∧ ∀ j, letI Λ := spanned X.self.wide (w i) (Z i j)
        Fits (T i) K δ m (C * η) (moved (g i) (w i)) (fun D => Λ ((D.1 + c • (h i).1) ∘ ρ i)) (fun n => (𝔤 (Λ ((n + c) • (h i).1)) ⊥).toNNReal) (b j) := by
  obtain ⟨N, C₁, pN, compare⟩ := exists_short d
  obtain ⟨B, level⟩ := exists_level d K pN
  obtain ⟨C, range, cost⟩ := ((eventually_gt_atTop B).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (C₁ * (B + 3 + 2) + 2 * B : ℝ))).exists
  refine ⟨C, range.pos, ?_⟩
  intro P _ X H big large c far δ mδ m
  obtain ⟨ε, pε, level⟩ := level big large c far δ mδ m
  refine ⟨ε, pε, ?_⟩
  intro I κ l E h q g ρ T D z R V _ _ _ _ _ w Z a η ζ s A differs deep norm mA pη one all
  refine mem_iff_ultrafilter.2 fun 𝒰 le => ?_
  obtain ⟨x, k⟩ := ((all.filter_mono le).mono fun i => level range (differs i) (deep i)).choice
  filter_upwards [k, compare le (fun i => ⟨(differs i).large (large_mono large ((deep i).2.2 ▸ le_add_of_nonneg_right (deep i).2.1)), (differs i).plain⟩) norm mA
    (show 0 < (B + 3) * η by positivity) (k.mono fun _ => And.left)] with i ⟨_, b, near, fits⟩ small
  exact ⟨b, bound near (by simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using small) mA one cost, fits⟩

end FormsAsCovers.Summit.Diagonal.LatticeTranslates
