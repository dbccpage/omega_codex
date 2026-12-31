import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.DiagonalPair
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.PrincipalDivisorDegree
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace GenusExistsTwo

theorem genEx : NonHyperellipticDiagonalPair.GenEx := fun _ _ _ _ _ _ hF => exists_nat_isGenus hF

theorem genusTwoDegreeTwoPencil_holds : NonHyperellipticDiagonalPair.GenusTwoDegreeTwoPencil := by
  intro k F _ _ _ _ hF hg
  have hg' : B.IsGenus k F ((2 : ℕ) : ℤ) := by exact_mod_cast hg
  obtain ⟨Kc, hdeg, hRR⟩ := RiemannRochInterpolation.canon hF hg'
  obtain ⟨-, -, -, hL0, -, -, -⟩ := V.CBaseT_base k F hF
  have h := hRR Kc
  rw [sub_self, hL0] at h
  refine ⟨Kc, by rw [hdeg]; norm_num, ?_⟩
  rw [hdeg] at h
  push_cast at h
  omega

end GenusExistsTwo

end PadicSections.G.Mv
