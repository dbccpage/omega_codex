import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.PureLifting
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.FreeLattice

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Boxes

open QuaternionForms Grand.Limit
open Submodule (map_le_iff_le_comap)

variable {P : Type} [Divisors P] {d e : ℕ} {X : Model P d} {a L : P → ℝ} {ρ : ℝ} {A : Diagonal.Native X} {Γ : (P → ℝ) → A.Sub} {z : Fin (e + 1) → X.self.Ring}

theorem IsFree.spreads (h : IsFree A Γ ρ) (cL : IsConvex L) (room : IsConvex (a - (d + e) • L)) (mem : ∀ i, z i ∈ X.self.all.sec L)
    (sum : ∀ s ∈ X.self.all.sec ((e + 1) • L), ∃ b : _ → X.self.Ring, (∀ i, b i ∈ X.self.all.sec (e • L)) ∧ ∑ i, z i * b i = s) :
    Spreads (Grand.ParametrisedFamilies.gauge _) (fun i => A.y (X.self.fn (z i))) fun n => Γ (a + n • L) := by
  have same {D E} (e : D = E := by module) : Γ D ≤ Γ E := e ▸ le_rfl
  refine ⟨fun i n _ m => same (by module) (h.maps (mem i) m), fun n => Gauge.eq_zero _ ?_⟩
  set c := a - (d + e) • L + n • L with eq
  have key (k : ℕ) : ∀ j, k + j = e + 1 → ∀ s ∈ X.self.all.sec (j • L), Γ (c + k • L + d • L) ≤ (⨆ i, (Γ (a + n • L)).map (A.y (X.self.fn (z i)))).comap (A.y (X.self.fn s)) := by
    induction k with
    | zero =>
      intro j e s m v k
      obtain ⟨b, p, rfl⟩ := sum s (by rwa [← e, zero_add])
      simp only [Submodule.mem_comap, map_sum, map_mul, LinearMap.sum_apply]
      exact Submodule.sum_mem_iSup fun i => ⟨_, same (by rw [eq]; module) (h.maps (p i) k), rfl⟩
    | succ k ih =>
      intro j e s m
      obtain ⟨x, mem, le⟩ := h.spans (isConvex_add₂ (isConvex_add₂ room (isConvex_nsmul cL n)) (isConvex_nsmul cL k)) cL
      refine (same (by rw [eq]; module)).trans (le.trans (Finset.sup_le fun i _ => map_le_iff_le_comap.2 fun v k => ?_))
      have := ih (j + 1) (by omega) (s * x i) (succ_nsmul L j ▸ X.self.all.mul m (mem i)) k
      rwa [show A.y (X.self.fn (s * x i)) = _ from (A.y.comp X.self.fn).map_mul s (x i)] at this
  exact fun v m => by simpa using key (e + 1) 0 rfl 1 (X.self.all.one (zero_smul ℕ L).ge) (same (by rw [eq]; module) m)

end FormsAsCovers.Summit.Far.Boxes
