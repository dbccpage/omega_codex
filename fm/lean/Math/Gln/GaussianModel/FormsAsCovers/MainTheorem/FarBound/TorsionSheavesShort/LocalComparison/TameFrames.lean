import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.TorusMonomials

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Far.Line.PrimeToPointPath
open Grand.Limit (Divisors)
open Wild.Base

variable {P P₀ E K Ψ : Type} [Divisors P] [Graph.Meets 1 P₀] [AddCommGroup E] [Module ℚ E] {X₀ : Summit.Model P₀ 2} {Y : X₀.Over} {b : Far.Scales.Band P} {Ω : Submodule ℚ E}
  {ord : E →+ P → ℝ} {val : E →+ P₀ → ℝ} {x : Bool → Far.Scales.Point b} (r : PrimeToPointPath Y Ω ord val x) [GaussianFoundations.Laurent.OpField K] [GaussianFoundations.Laurent.OpField Ψ] [Grand.Variety.Consts K Ψ]

abbrev pencils : Pencils Y := .of r.vol r.monomial (r.framed 0).2.fast <| r.meet.trans_eq <| by
  rw [(r.framed 0).1.poles, (r.framed 0).2.poles, mul_comm, mul_comm _ (Graph.cl r.g)]; exact congr($((r.shares 0).same) r.slow⁺)

theorem isTame_image {B : Degrees K Ψ} {ι L} (h : Receives Y B ι) (tame : B.IsTame L) (j) : (r.X j).degrees.IsTame (ι '' L) := fun e p => by
  obtain ⟨c, le⟩ := r.pencils.isTame_image h tame e p
  have poles : r.pencils.A ≤ 2 • (r.X j).A := (add_le_add (r.framed j).2.slow ((r.framed j).2.poles.trans_le (r.X j).fast.2.2.2)).trans (two_smul ..).ge
  exact ⟨c * 2, fun _ _ _ _ _ G φ Z => (le G φ Z).trans (mul_le_mul_right (G.mono_left (times_mono
    (fun _ m => sec_mono (Y := Y) ((nsmul_le_nsmul_right poles c).trans (mul_smul ..).ge) m) le_rfl)) e)⟩

end FormsAsCovers.Summit.Far.Line.PrimeToPointPath
