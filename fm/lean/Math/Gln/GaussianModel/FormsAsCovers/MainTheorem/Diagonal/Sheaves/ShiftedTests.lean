import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.RegularLatticeScales

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations.Laurent RamanujanBound Filter
open Grand.Limit (Divisors)
open Transport (cost cost_twist_constant_pos cost_one_le_constant size_tw Dom)

variable {P I κ : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {h : (convex P).Convex}

theorem PartialClassEmbedding.sum_shifted_test {G : Type} [AddCommGroup G] (t : G →₀ ℝ) (c : ℝ) (g : G) (χ : G → ℝ) :
    letI u := (c • t).mapDomain (· + g); ∑ a ∈ u.support, u a * χ a = c * ∑ a ∈ t.support, t a * χ (a + g) :=
  (Finsupp.linearCombination_mapDomain ℝ (v' := χ) ..).trans (map_smul ..)

open Transport Robustness.Ranks in
def PartialClassEmbedding.Test.forwardShiftedTest (T : PartialClassEmbedding.Test (X.self.all.axes h)) (n : ℕ) : PartialClassEmbedding.Test (X.self.all.axes h) := { T with
  t := ((cost d n)⁻¹ • T.t).mapDomain (· + n • (convex P).polar h)
  bound {R _ _ _} E thick := by
    have le := (T.bound _ (thick.twist (X.self.all.rich h).toAmple (n • (convex P).polar h))).trans ((size_polar ..).ge.trans
      (size_tw (X.self.all.rich h).mem (show Dom (X.self.all.rich h) ((n : ℝ) • (convex P).polar h) _ by
        rw [← Nat.cast_smul_eq_nsmul ℝ n]; exact Dom.refl ((X.self.all.rich h).nef.smul_mem n.cast_nonneg (X.self.all.rich h).mem)) E))
    have pos : 0 < cost d n := cost_twist_constant_pos ..
    rw [show PartialClassEmbedding.value _ E = (cost d n)⁻¹ * PartialClassEmbedding.value T.t ((Shear.tw _ _ (n • (convex P).polar h)).obj E) from (sum_shifted_test ..).trans (by simp [PartialClassEmbedding.value, Axes.Large.chi]),
      abs_mul, abs_of_pos (inv_pos.2 pos), inv_mul_le_iff₀ pos]
    exact le.trans_eq (congrArg _ (size_polar ..)) }

theorem PartialClassEmbedding.Test.isShiftedMultiple_shift (T : PartialClassEmbedding.Test (X.self.all.axes h)) (n : ℕ) : (T.forwardShiftedTest n).IsShiftedMultiple T (cost d n)⁻¹ n := ⟨rfl, fun _ => sum_shifted_test ..⟩

namespace Scales
variable {B : Base X} {H : P → ℝ} {l : Filter I} (S : Scales κ B H l) {β : Set (X.self.Fn →ₒ X.self.Fn)} {ε s a : ℝ} {n K : ℕ}

abbrev forwardShiftedScales (n : ℕ) : Scales κ B H l := { S with T := (S.T · |>.forwardShiftedTest n), plain := S.plain }

variable {S} in
theorem IsSteady.isSteady_forwardShiftedScales (k : S.IsSteady β ε s a) (pos : 0 < K) (le : n ≤ K) : (S.forwardShiftedScales n).IsSteady β ε s a K := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_one.2 pos
  exact k.imp fun _ => .imp fun _ => .imp_right <| .imp_right <| .imp_right fun k γ => (k γ).imp fun _ => .imp fun _ => .imp fun _ => .imp_left fun differs =>
    ⟨n, le, fun i => ⟨S.T i, _, (abs_of_pos (inv_pos.2 (cost_twist_constant_pos d n))).trans_le (inv_le_one_of_one_le₀ (cost_one_le_constant ..)), (S.T i).isShiftedMultiple_shift n, id, differs i⟩⟩

end Scales

end FormsAsCovers.Summit.Diagonal
