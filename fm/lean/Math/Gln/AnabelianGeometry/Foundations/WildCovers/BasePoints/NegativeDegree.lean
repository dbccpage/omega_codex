import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.RiemannRochSpace

universe u

namespace PadicSections
namespace Y

open PadicSections.B

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem divisor_deg_zsmul (c : ℤ) (D : HDiv k F) : HDiv.deg (c • D) = c * HDiv.deg D := by
  have := map_zsmul (degHom k F) c D
  change HDiv.deg (c • D) = c • HDiv.deg D at this
  rw [this, smul_eq_mul]

theorem divisor_deg_neg (D : HDiv k F) : HDiv.deg (-D) = - HDiv.deg D :=
  map_neg (degHom k F) D

theorem divisor_deg_sub (D E : HDiv k F) : HDiv.deg (D - E) = HDiv.deg D - HDiv.deg E :=
  map_sub (degHom k F) D E

theorem finrank_riemannRochSpace_le_add {E : HDiv k F} {f : F} (hf0 : f ≠ 0) (hf : InL E f) (A : HDiv k F)
    (hfin : FiniteDimensional k (LSp (A + E))) :
    Module.finrank k (LSp A) ≤ Module.finrank k (LSp (A + E)) := by
  let m : F →ₗ[k] F := LinearMap.mulLeft k f
  have hm : Function.Injective m := fun x y hxy => mul_left_cancel₀ hf0 hxy
  have hle : (LSp A).map m ≤ LSp (A + E) := by
    rintro _ ⟨h, hh, rfl⟩
    apply Submodule.subset_span
    have := inL_add_mul₄ (Loc_inL hh) hf
    simp only [Set.mem_ofPred_eq, m, LinearMap.mulLeft_apply]
    rw [mul_comm]; exact this
  calc Module.finrank k (LSp A) = Module.finrank k ((LSp A).map m) :=
        LinearEquiv.finrank_eq (Submodule.equivMapOfInjective m hm (LSp A))
    _ ≤ _ := Submodule.finrank_mono hle

theorem not_mem_riemannRochSpace_of_deg_neg {g : ℤ} (hG : IsGenus k F g) {E : HDiv k F} (hE : E.deg ≤ -1)
    {f : F} (hf0 : f ≠ 0) (hf : InL E f) : False := by
  have hstep : ∀ n : ℕ, Module.finrank k (LSp (-((n : ℤ) • E))) ≤
      Module.finrank k (LSp (0 : HDiv k F)) := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero, zero_smul, neg_zero]
    | succ n ih =>
      have h1 := finrank_riemannRochSpace_le_add hf0 hf (-(((n : ℤ) + 1) • E))
        (hG.1 (-(((n : ℤ) + 1) • E) + E)).1
      have e : -(((n : ℤ) + 1) • E) + E = -((n : ℤ) • E) := by rw [add_smul, one_smul]; abel
      rw [e] at h1
      push_cast
      omega
  set N := Module.finrank k (LSp (0 : HDiv k F))
  have h2 := (hG.1 (-(((N + g.toNat : ℕ) : ℤ) • E))).2
  have h3 := hstep (N + g.toNat)
  rw [divisor_deg_neg, divisor_deg_zsmul] at h2
  have h4 : (((N + g.toNat : ℕ) : ℤ)) ≤ -((((N + g.toNat : ℕ) : ℤ)) * E.deg) := by
    have : (0 : ℤ) ≤ ((N + g.toNat : ℕ) : ℤ) := by positivity
    nlinarith
  push_cast at h2 h3 h4
  omega

end Y
end PadicSections
