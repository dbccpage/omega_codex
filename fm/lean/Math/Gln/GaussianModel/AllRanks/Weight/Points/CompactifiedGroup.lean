import Gln.GaussianModel.AllRanks.Weight.Points.Line
import Gln.GaussianModel.AllRanks.Laplacian.CompactifiedGroup

namespace Grand.FunField

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms

variable {E : Type} [VField E] {G : Maass.HaarGroup} [NoncompactSpace G] [Divisible G] (F : FunField (lin E) G) [F.Line] [F.Closed]

@[reducible] noncomputable def space : Laplace.Space where
  A := F.Rat
  X := F.Space
  shift := F.shift
  shift_zero x := by ext; simp
  shift_add a b x := by simp [affine_affine, add_comm]
  zero := F.zero
  inf := F.inf
  zero_ne := F.point_ne_inf 0
  shift_inf := F.affine_inf 1
  dense := by simpa using Closed.dense (F := F)
  scale := F.scale
  scale_shift k a x := by simp [affine_affine]
  scale_zero k := by simp
  scale_inf k := F.affine_inf k 0
  near x := by simpa using tendsto_shift_zero x
  away n := by simpa using tendsto_shift_inf n

end Grand.FunField
