import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTranslates.ShortQuotient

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
set_option maxHeartbeats 800000 in
theorem exists_level (K : ℕ) {N} (pN : 0 < N) : ∃ B : ℕ, ∀ {P : Type} [Divisors P] {X : Model P d} {H}, X.IsBig H → IsLarge H → ∀ c ≥ (2 * d : ℝ), ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ m, ∃ ε > 0,
    ∀ {κ : Type} {E : P → ℝ} {h q : (convex P).Convex} {g ρ} {T : PartialClassEmbedding.Test (X.self.all.axes h)} {D : PartialClassEmbedding.Test (X.self.all.axes q)} {z : κ → Deg q} {R V : Type} [Ring R] [Algebra ℚ R]
      [BigLength R] [AddCommGroup V] [Module R V] {w : X.self.flat.Fn →+* Module.End R V} {Z a η ζ s C}, B < C → Differs T ρ s D → IsConvex E ∧ 0 ≤ E ∧ h.1 = H + E →
      (T.IsPlain ∧ Moves (X := X) g ρ ∧ E ∘ ρ = E ∧ H ∘ ρ ∈ ball X H ε ∧ IsPair w T (.range (z ·)) c δ C m η ζ Z a ∧ ∀ k, 0 ≤ (z k).1 ∧ (convex P).Dominates ((C : ℝ)⁻¹ • E) (z k)) →
      ∃ x, IsShort D z R N (m * η) ((B + 3) * η) (η + ζ + η) x ∧ ∃ b : Bool → ℝ, |b true - b false - (a true - a false) - s * x| ≤ 2 * B * η ∧ ∀ j, letI Λ := spanned X.self.wide w (Z j)
        Fits T K δ m (C * η) (moved g w) (fun D => Λ ((D.1 + c • h.1) ∘ ρ)) (fun n => (𝔤 (Λ ((n + c) • h.1)) ⊥).toNNReal) (b j) := by
  obtain ⟨B, wide, translates⟩ := exists_translates d (K + N)
  refine ⟨B, fun {P _ X H} big large c far δ mδ m => ?_⟩
  have dim : (1 : ℝ) ≤ d := Nat.one_le_cast.2 NeZero.one_le
  have pδ := mδ.1; have pc : 0 < c := by linarith
  obtain ⟨⟨ε, pε, translates⟩, ε', pε', siu_theorem⟩ := And.intro (translates big large.nonneg c far δ mδ m) (exists_radius big (δ := δ / (B + c)) (by positivity))
  refine ⟨_, lt_min pε pε', ?_⟩
  rintro κ E h q g ρ T D z R V _ _ _ _ _ w Z a η ζ s C range differs ⟨cE, zE, eq⟩ ⟨plain, k, fixed, mem, pair, kill⟩
  have huge := large_mono large (eq ▸ le_add_of_nonneg_right zE : H ≤ h.1)
  have mean := differs.mean; have flat := differs.plain.1
  have each (j) := translates cE zE eq ((pair.mono huge.nonneg range.le).margins j)
  have rows (j) := (each j).1
  choose _ F f o old fits using fun j => (each j).2 plain ((pair.has j).mono range.le le_rfl) k fixed (ball_mono inf_le_left mem)
  have self := self_mem_ball (X := X) big.1 large.nonneg (lt_min pε pε')
  have half := convex_ball self mem (a := 2⁻¹) (b := 2⁻¹) (by simp) (by simp) (by norm_num)
  have split : (2⁻¹ : ℝ) • H + (2⁻¹ : ℝ) • H ∘ ρ + E = q := by rw [mean, eq, Pi.add_comp, fixed]; module
  generalize (2⁻¹ : ℝ) • H + _ = Q at half split
  have mq : q.1 ∈ (· + E) '' ball X H ε := ⟨_, ball_mono inf_le_left half, split⟩
  obtain ⟨dom, sees⟩ := k.sees_mean mean mq ⟨_, ball_mono inf_le_left (sup_mem_ball self mem), by simp only [eq, Pi.add_comp, fixed, sup_add]⟩
  have has (j) := ((moves_id X).has flat dom (o j) sees).mono le_add_self (δ := (B + 3) * η) (mul_le_mul_left le_self_add η)
  refine ⟨_, ⟨(pair.mono huge.nonneg range.le).related (B := B) huge cE zE eq split self half pδ far (wide.trans' le_add_self)
      ⟨2, Divisors.add_mem (Divisors.smul_mem two_pos.le q.2) h.2, Set.mem_of_eq_of_mem (by rw [mean]; module) (k.pull h.2)⟩
      (fun y => ⟨(kill y).1, fun _ l => (dominates_mono (kill y).2 cE (C.cast_inv_le_one.trans l)).2⟩) rows siu_theorem has,
    small_stage half.1 split fun y => dominates_mono (kill y).2 cE (inv_anti₀ (Nat.cast_pos.2 pN) (Nat.cast_le.2 ((le_add_self.trans wide).trans range.le)))⟩,
    _, ?_, fun j => ((fits j).mono le_self_add).weaken (mul_le_mul_left (Nat.cast_le.2 range.le) η)⟩
  rw [mul_sub, differs.value_eq k dom, differs.value_eq k dom]
  exact bound_sub (old true) (old false)

end FormsAsCovers.Summit.Diagonal.LatticeTranslates
