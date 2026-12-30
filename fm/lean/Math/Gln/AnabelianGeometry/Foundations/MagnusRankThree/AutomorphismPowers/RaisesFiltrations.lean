import Gln.AnabelianGeometry.Foundations.MagnusRankThree.AutomorphismPowers.AdditiveMapPowers
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.AutomorphismPowers.LengthFiltration
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.FiltrationProperties

namespace PadicSections
namespace MagnusRankThree
open PadicSections.MagnusFiltration PadicSections.MagnusFiltration.SurfaceWeightFiltration PadicSections.MagnusFiltration.SurfaceWordRingMaps PadicSections.MagnusFiltration.SurfaceMagnusMaps PadicSections.MagnusFiltration.LetterRaisingWeights PadicSections.MagnusFiltration.CharacteristicSteps

section
variable (p : ℕ) [Fact p.Prime] {g w : ℕ} (hw : 1 ≤ w) {F : Type} [Group F]
  [TopologicalSpace F] (x : SL g → F) (hF : IsPresented p F x {surfaceWord g}) (n : ℕ)
  (ρ : F →* (SurfaceWordRing p g w n)ˣ) (hρ : Good p g w x n ρ) (φ : MulAut F)

noncomputable def InducedAddEnd : AddMonoid.End (SurfaceWordRing p g w n) :=
  (theta p hw x hF n ρ hρ φ).toAddMonoidHom

theorem inducedAddEnd_apply (z : SurfaceWordRing p g w n) :
    InducedAddEnd p hw x hF n ρ hρ φ z = theta p hw x hF n ρ hρ φ z := rfl

theorem map_pow_apply_eq_inducedAddEnd_pow (hφ : Continuous φ) (k : ℕ) (f : F) :
    ((ρ ((φ ^ k) f) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) =
      (InducedAddEnd p hw x hF n ρ hρ φ ^ k) ((ρ f : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', MulAut.mul_apply, AddMonoid.End.coe_mul, Function.comp_apply, ← ih,
      inducedAddEnd_apply, theta_comp p hw x hF n ρ hρ φ hφ]

theorem inducedAddEnd_pow_apply_one (k : ℕ) : (InducedAddEnd p hw x hF n ρ hρ φ ^ k) 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', AddMonoid.End.coe_mul, Function.comp_apply, ih, inducedAddEnd_apply, map_one]

include hw hF hρ in
theorem sub_one_mem_weightIdeal_of_mem_surfaceMagnusStep (m : ℕ) (f : F) (hf : f ∈ SurfaceMagnusStep p g w x m) :
    ((ρ f : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 ∈ J p g w n m := by
  rcases le_or_gt m n with h | h
  · exact mem_J p hw x hF h ρ hρ f hf
  · have hf' : f ∈ SurfaceMagnusStep p g w x n := SurfaceStepProperties.anti_step p hw x hF h.le hf
    rw [step_eq p x hF n ρ hρ, MonoidHom.mem_ker] at hf'
    rw [hf', Units.val_one, sub_self]; exact zero_mem _

include hw hF hρ in
theorem mem_step_of_sub_one_mem (m : ℕ) (hm : m ≤ n) (f : F)
    (hf : ((ρ f : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 ∈ J p g w n m) : f ∈ SurfaceMagnusStep p g w x m := by
  have := hF.prop.grp
  rw [step_eq p x hF m _ (down_good p hw hm x ρ hρ), MonoidHom.mem_ker]
  apply Units.ext
  rw [down_val, Units.val_one]
  have h1 : proj p g hw hm (((ρ f : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1) ∈ J p g w m m := by
    obtain ⟨P, hP, hPe⟩ := hf
    exact ⟨P, hP, by rw [← hPe, proj_mk]⟩
  have h0 := eq_zero le_rfl h1
  rw [map_sub, map_one, sub_eq_zero] at h0
  exact h0

end

end MagnusRankThree
end PadicSections
