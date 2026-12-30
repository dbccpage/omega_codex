import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.Statements

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Matrix

variable {k : Type} [Field k] {G : Type} [Group G] {m : ℕ}

theorem toLin_rep_apply_toLin_rep_eq_mul (U : G →* Matrix.GeneralLinearGroup (Fin m) k) (x y : G) (w : Fin m → k) :
    Matrix.toLin' ((U x).1 : Matrix (Fin m) (Fin m) k) (Matrix.toLin' ((U y).1 : Matrix (Fin m) (Fin m) k) w) =
      Matrix.toLin' ((U (x * y)).1 : Matrix (Fin m) (Fin m) k) w := by
  simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, map_mul, Units.val_mul]

theorem rep_toLin_one_apply (U : G →* Matrix.GeneralLinearGroup (Fin m) k) (w : Fin m → k) :
    Matrix.toLin' ((U 1).1 : Matrix (Fin m) (Fin m) k) w = w := by
  simp

theorem repSubspaceImage_one (U : G →* Matrix.GeneralLinearGroup (Fin m) k) (W : Submodule k (Fin m → k)) :
    RepSubspaceImage U W 1 = W := by
  simp [RepSubspaceImage]

theorem repSubspaceImage_mul (U : G →* Matrix.GeneralLinearGroup (Fin m) k) (W : Submodule k (Fin m → k))
    (g h : G) : RepSubspaceImage U W (g * h) = (RepSubspaceImage U W h).map (Matrix.toLin' ((U g).1 : Matrix (Fin m) (Fin m) k)) := by
  simp only [RepSubspaceImage, map_mul, Units.val_mul, Matrix.toLin'_mul, Submodule.map_comp]

noncomputable def JointEigenspace (U : G →* Matrix.GeneralLinearGroup (Fin m) k) (A : Subgroup G) (χ : G → k) :
    Submodule k (Fin m → k) :=
  ⨅ a : A, Module.End.eigenspace (Matrix.toLin' ((U a).1 : Matrix (Fin m) (Fin m) k)) (χ a)

theorem mem_jointEigenspace_iff (U : G →* Matrix.GeneralLinearGroup (Fin m) k) (A : Subgroup G) (χ : G → k)
    (v : Fin m → k) : v ∈ JointEigenspace U A χ ↔
      ∀ a : A, Matrix.toLin' ((U a).1 : Matrix (Fin m) (Fin m) k) v = χ a • v := by
  simp [JointEigenspace, Submodule.mem_iInf]

theorem img_E (U : G →* Matrix.GeneralLinearGroup (Fin m) k) (A : Subgroup G) (hA : A.Normal)
    (χ : G → k) (g : G) :
    RepSubspaceImage U (JointEigenspace U A χ) g = JointEigenspace U A (fun a => χ (g⁻¹ * a * g)) := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_jointEigenspace_iff]
    intro a
    have hc : g⁻¹ * (a : G) * g ∈ A := by
      have := hA.conj_mem (a : G) a.2 g⁻¹
      simpa using this
    have h1 := (mem_jointEigenspace_iff U A χ w).1 hw ⟨_, hc⟩
    simp only at h1
    rw [toLin_rep_apply_toLin_rep_eq_mul, show (a : G) * g = g * (g⁻¹ * a * g) by group, ← toLin_rep_apply_toLin_rep_eq_mul, h1, map_smul]
  · intro hv
    rw [mem_jointEigenspace_iff] at hv
    refine ⟨Matrix.toLin' ((U g⁻¹).1 : Matrix (Fin m) (Fin m) k) v, ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_jointEigenspace_iff]
      intro a
      have hc : g * (a : G) * g⁻¹ ∈ A := hA.conj_mem (a : G) a.2 g
      have h1 := hv ⟨_, hc⟩
      simp only at h1
      rw [toLin_rep_apply_toLin_rep_eq_mul, show (a : G) * g⁻¹ = g⁻¹ * (g * a * g⁻¹) by group, ← toLin_rep_apply_toLin_rep_eq_mul, h1,
        map_smul, show g⁻¹ * (g * (a : G) * g⁻¹) * g = a by group]
    · rw [toLin_rep_apply_toLin_rep_eq_mul, mul_inv_cancel, rep_toLin_one_apply]

end GreenBrauerCharacters
end G
end PadicSections
