import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Profile.Copies

open Discrete Discrete.PartitionProfile
open scoped NNReal

namespace Gaussian

noncomputable def frame (g : LocalPerm) (a : (Site →₀ ℝ) × ℝ) : PartitionProfile × ℝ :=
  (g • ofCoeffs a.1, a.2)

theorem exists_frame (p : PartitionProfile × ℝ) : ∃ g a, frame g a = p :=
  p.1.exists_eq.imp fun _ ⟨ξ, eq⟩ => ⟨(ξ, p.2), Prod.ext eq rfl⟩

@[simp] noncomputable def frames {ι : Type} (g : ι → LocalPerm) (a : ι → (Site →₀ ℝ) × ℝ) (i : ι) :
    PartitionProfile × ℝ := frame (g i) (a i)

theorem exists_frames {ι : Type} (p : ι → PartitionProfile × ℝ) : ∃ g a, frames g a = p := by
  simpa only [funext_iff, Classical.skolem] using! (exists_frame <| p ·)

theorem frame_smul (g) (c : ℝ≥0) (a) : frame g (c • a) = c • frame g a := by
  simp [frame, ofCoeffs_smul, localPerm_nnreal_smul_comm]

theorem frames_smul {ι : Type} (g) (c : ℝ≥0) (a : ι → _) : frames g (c • a) = c • frames g a :=
  funext fun _ => frame_smul ..

@[simp] theorem frame_zero (g) (β : ℝ) : frame g (0, β) = (0, β) := by
  simp [frame, ofCoeffs_zero, PartitionProfile.smul_zero]

@[simp] theorem frame_origin (g) : frame g 0 = 0 := frame_zero g 0

@[simp] theorem frames_zero {ι : Type} (g : ι → _) : frames g 0 = 0 :=
  funext fun _ => frame_origin _

theorem exists_map_rotate_frame (g) : ∃ k, ∀ c a,
    (frame g a).map (rotate c) id = frame k ((rotateCoeffs c).prodMap .id a) :=
  (exists_smul_rotate g).imp fun _ hk _ _ => by simp [frame, ← hk, rotate_ofCoeffs]

noncomputable def laplace (a : (Site →₀ ℝ) × ℝ) : ℝ := Real.exp (a.2 + siteVariance a.1 / 2)

@[simp] theorem laplace_zero (β : ℝ) : laplace (0, β) = Real.exp β := by
    simp [laplace, siteVariance]

end Gaussian
