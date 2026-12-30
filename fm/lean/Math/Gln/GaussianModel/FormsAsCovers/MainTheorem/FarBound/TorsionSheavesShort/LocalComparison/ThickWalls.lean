import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.GlobalTestAgreement

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Far.Short
open Filter Main Fibres Joint
open Grand.Limit (Divisors IsConvex)

variable {G : Given} {C : Choices G} {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {w : FactorWithLines C.pr C.total X} {s : ℝ}

theorem Rig.areFat (ρ : Rig w s) (c : Pick w) : Scales.HaveWallsOfEachSlope (ρ.lineTestList c) := by
  suffices ∀ x ∈ ρ.lineTestList c, x.IsFat 1 x.θ ∧ ∀ c > (0 : ℕ), ∃ f, x.IsFat c f ∧ ∀ ε > 0, Scales.Faint d ρ.b (f - x.θ) ε (ρ.b.V - x.υ ⊔ 0) from
    ⟨ρ.above.1, ρ.above.2, (this · · |>.1), fun c p x m => (this x m).2 c p⟩
  intro x m
  obtain m | m := List.mem_append.1 m <;> obtain ⟨y, k, rfl⟩ := List.mem_pmap.1 m
  · have fat := Scales.isFat_spare (ρ.long y k).1 ρ.scaleBoundLe (ρ.long y k).2 ρ.above.1
    exact ⟨fat 1, fun c _ => ⟨_, fat c, fun _ p => by simpa [Scales.spare, Pi.zero_def] using Scales.faint_zero p.le⟩⟩
  have i : y.1 ∈ w.l := c.eq ▸ List.mem_map_of_mem k
  have serves := ρ.serves y.1 i y.2
  obtain ⟨ζ, H, Z⟩ := ρ.same y.2
  have fat (c : ℕ) (p : 0 < c) := have h := ((eventually_ge_atTop ρ.R).and (ρ.fat _ i c)).exists.choose_spec
    serves.isFat (Nat.one_le_cast.2 p) (by rw [H]; exact ρ.middle _ i) h.1 (by rw [H, Z]; exact h.2)
  exact ⟨by simpa only [Nat.cast_one, serves.rename_line_eq_theta] using fat 1 one_pos,
    fun c p => ⟨_, fat c p, fun _ => serves.faint (ζ.symm ▸ C.classes.far.finite y.2) C.classes.family rfl C.classes.outer.le (Nat.one_le_cast.2 p)⟩⟩

end FormsAsCovers.Summit.Far.Short
