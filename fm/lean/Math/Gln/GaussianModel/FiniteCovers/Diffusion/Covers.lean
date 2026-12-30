import Gln.GaussianModel.FiniteCovers.Statement.NoDiffusion
import Gln.GaussianModel.FiniteCovers.Diffusion.Main

namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Integers

theorem covers_have_vanishing_quadratic_part : Statement.NoCoverHasDiffusion where
  out R :=
    have ⟨S, H⟩ := (Crossings.arith (Motives.GaloisCurveConstruction.arithmetic R)).solved
    ⟨H.crosses, ⟨S, H.gives, H.integral⟩, fun g => (Diffusion.steep H).explicit H.crosses g⟩
  every N lie := by
    obtain ⟨Z', l, f, i⟩ := exists_linear_of_lie lie
    obtain ⟨M, r⟩ := Motives.GaloisCurveConstruction.exists_quotient N (.ofHom f)
    refine ⟨Z', l, M, le_antisymm ?_ ?_, CoversAreCurves.out M⟩ <;> intro ι _ X m
    · exact (r.mem.1 m).1
    refine r.mem.2 ⟨m, fun u e => ?_⟩
    obtain rfl : u = 1 := i (e.trans (map_one f).symm)
    simp [m]

end FiniteCoverTheory
