import Gln.GaussianModel.AllRanks.Theta.GeneralPoints
import Mathlib.Analysis.Convex.Cone.Extension
namespace Grand.Mean
open Filter
variable {P : Type*} (M : Mean P)

variable (P) in
def bounded : Submodule ℝ (P → ℝ) where
  carrier := {f | ∃ c, ∀ y, |f y| ≤ c}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨c, h⟩ ⟨d, k⟩ => ⟨c + d, fun y => (abs_add_le ..).trans (add_le_add (h y) (k y))⟩
  smul_mem' := fun a _ ⟨c, h⟩ => ⟨|a| * c, fun y => (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (h y) (abs_nonneg a))⟩

theorem exists_linear : ∃ m : (P → ℝ) →ₗ[ℝ] ℝ, ∀ f ∈ bounded P, ∀ s, M.Le f s → m f ≤ s := by
  have ne (f : bounded P) : {s | M.Le f s}.Nonempty := f.2.imp fun c h => (M.le_const c).mono (.of_forall fun y => le_of_abs_le (h y))
  have bdd (f : bounded P) : BddBelow {s | M.Le f s} :=
    f.2.elim fun c h => ⟨-c, fun _ k => M.le_of_const (Le.mono k (.of_forall fun y => neg_le_of_abs_le (h y)))⟩
  obtain ⟨N, le, least⟩ : ∃ N : bounded P → ℝ, (∀ f : bounded P, M.Le f (N f)) ∧ ∀ (f : bounded P) {s}, M.Le f s → N f ≤ s :=
    ⟨fun f => sInf {s | M.Le f s}, fun f => M.le_closed fun ε p =>
      have ⟨_, h, l⟩ := exists_lt_of_csInf_lt (ne f) (lt_add_of_pos_right _ p); Le.trans h l.le, fun f _ => csInf_le (bdd f)⟩
  have smul {c : ℝ} (p : 0 < c) (f) : N (c • f) ≤ c * N f := least (c • f) ((le f).mul p.le)
  obtain ⟨g, -, h⟩ := exists_extension_of_le_sublinear ⟨⊥, 0⟩ N
    (fun c p f => (smul p f).antisymm ((le_inv_mul_iff₀ p).1 (by simpa [p.ne'] using smul (inv_pos.2 p) (c • f))))
    (fun f g => least (f + g) ((le f).add (le g))) fun ⟨f, z⟩ => by
      obtain rfl := (Submodule.mem_bot ℝ).1 z; exact M.le_of_const (c := 0) (le 0)
  obtain ⟨m, rfl⟩ := LinearMap.exists_extend g
  exact ⟨m, fun f b s k => (h ⟨f, b⟩).trans (least ⟨f, b⟩ k)⟩

end Grand.Mean
