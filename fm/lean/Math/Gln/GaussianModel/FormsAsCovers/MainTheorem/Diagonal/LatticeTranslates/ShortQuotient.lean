import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTranslates.LatticeQuotient

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.LatticeTranslates

open RamanujanBound PartialClassEmbedding Filter Topology GaussianFoundations.Laurent Tests.Filtration
open Transport (Dom IsAmple)
open Grand.Limit (Divisors IsConvex)
open scoped ENNReal NNReal

variable {d : ℕ} [NeZero d]

variable {P κ : Type} [Divisors P] {X : Model P d} {q : (convex P).Convex} {H E Q u : P → ℝ}

theorem large_mono (large : IsLarge H) (l : H ≤ E) : IsLarge E := large.imp fun _ k => ⟨k.1, k.2.trans (smul_le_smul_of_nonneg_left l k.1.le)⟩

theorem Differs.large {h ρ s} {T : PartialClassEmbedding.Test (X.self.all.axes h)} {D : PartialClassEmbedding.Test (X.self.all.axes q)} (differs : Differs T ρ s D) (huge : IsLarge h.1) : IsLarge q.1 :=
  huge.elim fun e k => ⟨2 * e, by linarith [k.1], fun p => (k.2 p).trans (by have := mul_nonneg k.1.le (huge.nonneg (ρ p)); rw [differs.mean]; dsimp at this ⊢; linarith)⟩

theorem dominates_mono {s t : ℝ} (k : (convex P).Dominates (s • E) u) (c : IsConvex E) (l : s ≤ t) : (convex P).Dominates (t • E) u := k.imp
  (fun k => Set.mem_of_eq_of_mem (by module) (Divisors.add_mem k (Divisors.smul_mem (sub_nonneg.2 l) c)))
  fun k => Set.mem_of_eq_of_mem (by module) (Divisors.add_mem k (Divisors.smul_mem (sub_nonneg.2 l) c))

variable (D : PartialClassEmbedding.Test (X.self.all.axes q)) (z : κ → Deg q) (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (N : ℕ)

structure IsShort (m : ℝ) (η ζ : ℝ≥0) (x : ℝ) : Prop where
  related : PartialClassEmbedding.Test.Related (l := stage X q (.range z) R) D N m η ζ x
  small : (stage X q (.range z) R).κ.Small (X.self.all.rich q) ((N : ℝ)⁻¹ • (convex P).polar q)

variable {z R N} in
theorem small_stage (c : IsConvex Q) (split : Q + E = q) (k : ∀ y, (convex P).Dominates ((N : ℝ)⁻¹ • E) (z y)) :
    (stage X q (.range z) R).κ.Small (X.self.all.rich q) ((N : ℝ)⁻¹ • (convex P).polar q) := by
  have one {u} (k : (convex P).Dominates ((N : ℝ)⁻¹ • E) u) : (convex P).Dominates ((N : ℝ)⁻¹ • q.1) u := split ▸ k.imp
    (fun k => Set.mem_of_eq_of_mem (by module) (Divisors.add_mem k (Divisors.smul_mem (c := (N : ℝ)⁻¹) (by simp) c)))
    fun k => Set.mem_of_eq_of_mem (by module) (Divisors.add_mem k (Divisors.smul_mem (c := (N : ℝ)⁻¹) (by simp) c))
  exact ⟨Set.forall_mem_image.2 (Set.forall_mem_range.2 fun y => one (k y)), nofun⟩

variable (d) in
set_option maxHeartbeats 800000 in
theorem exists_short : ∃ N, ∃ C : ℝ≥0, 0 < N ∧ ∀ {P I κ : Type} [Divisors P] {X : Model P d} {l : Filter I} {q : I → (convex P).Convex} {D : ∀ i, PartialClassEmbedding.Test (X.self.all.axes (q i))}
    {z : ∀ i, κ → Deg (q i)} {R : I → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)] {A m η ζ} {x : I → ℝ} {𝒰 : Ultrafilter I}, 𝒰 ≤ l →
      (∀ i, IsLarge (q i).1 ∧ (D i).IsPlain ∧ (D i).γ = (convex P).polar (q i)) → HasDeepNorm X l D z A → A ∈ Set.Ioc 0 1 → 0 < η →
        (∀ᶠ i in 𝒰, IsShort (D i) (z i) (R i) N m η ζ (x i)) → ∀ᶠ i in 𝒰, |x i| ≤ C * (η + A * ζ) := by
  obtain ⟨N, C, pN, compare⟩ := exists_related d
  refine ⟨N, C, pN, fun {P I κ _ X l q D z R _ _ _ A m η ζ x 𝒰} le k norm mA pos short => ?_⟩
  have := Divisors.nonempty P
  exact compare (L := fun i => stage X (q i) (.range (z i)) (R i)) (fun i => (k i).2.1.suits (k i).1 (k i).2.2 _ (R i)) (short.mono fun _ k => k.2) (norm 𝒰 le R) mA pos (short.mono fun _ k => k.1)

end FormsAsCovers.Summit.Diagonal.LatticeTranslates
