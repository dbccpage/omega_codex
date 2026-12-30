import Mathlib
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.DecompositionGroupAction

noncomputable section

namespace PadicSections
namespace V

open B

section
variable {k : Type} [Field k] {F : Type} [Group F] (α : AbsGaloisGroup k →* MulAut F)
  (c : ℕ → AbsGaloisGroup k → F) {Y : Type} (pt : ℕ → Y)

def TowResG_Unr {q : ℕ} [Fact q.Prime] (j : AlgebraicClosure k →+* PadicAlgCl q) : Prop :=
  ∀ g ∈ PlaceDecompositionGroup₃ j, ActsAsResiduePower 1 j g → α g = 1 ∧ ∀ i, c i g = 1

def TowResG_Con {q : ℕ} [Fact q.Prime] (j : AlgebraicClosure k →+* PadicAlgCl q) : Prop :=
  ∃ (R : Type) (_ : Finite R) (red : Y → R), ∀ i i', red (pt i) = red (pt i') →
    ∃ a : F, ∀ σ ∈ PlaceDecompositionGroup₃ j, c i' σ = a⁻¹ * c i σ * α σ a

end

def TowResG_rho (F R : Type) [Group F] : F →* Equiv.Perm (F × Option R) where
  toFun f := (Equiv.mulLeft f).prodCongr (Equiv.refl _)
  map_one' := by
    refine Equiv.ext fun x => ?_
    simp
  map_mul' f g := by
    refine Equiv.ext fun x => ?_
    show (f * g * x.1, x.2) = (f * (g * x.1), x.2)
    rw [mul_assoc]

def TowResG_th {F R : Type} [Group F] (t : Option R → F) (a : MulAut F) :
    Equiv.Perm (F × Option R) where
  toFun x := (a x.1 * t x.2, x.2)
  invFun x := (a.symm (x.1 * (t x.2)⁻¹), x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem TowResG_th_apply {F R : Type} [Group F] (t : Option R → F) (a : MulAut F)
    (x : F × Option R) : TowResG_th t a x = (a x.1 * t x.2, x.2) := rfl

theorem TowResG_rho_apply {F R : Type} [Group F] (f : F) (x : F × Option R) :
    TowResG_rho F R f x = (f * x.1, x.2) := rfl

variable {k : Type} [Field k] {F : Type} [Group F] {α : AbsGaloisGroup k →* MulAut F}
  {c : ℕ → AbsGaloisGroup k → F} {Y : Type} {pt : ℕ → Y}

theorem TowResG_resAt {q : ℕ} [Fact q.Prime] (j : AlgebraicClosure k →+* PadicAlgCl q)
    (hU : TowResG_Unr α c j) (hC : TowResG_Con α c pt j) : J.HasResidueActionAt k F α c Y pt j := by
  classical
  obtain ⟨R, hR, red, hred⟩ := hC
  let rep : R → ℕ := fun r => if h : ∃ i, red (pt i) = r then h.choose else 0
  have hrep : ∀ i, red (pt (rep (red (pt i)))) = red (pt i) := by
    intro i
    have h : ∃ i', red (pt i') = red (pt i) := ⟨i, rfl⟩
    simp only [rep, dif_pos h]
    exact h.choose_spec
  choose a ha using fun i => hred i (rep (red (pt i))) (hrep i).symm
  let t : AbsGaloisGroup k → Option R → F := fun g o => o.elim 1 (fun r => (c (rep r) g)⁻¹)
  refine ⟨F × Option R, TowResG_rho F R, fun g => TowResG_th (t g) (α g), (1, none),
    fun i => (a i, some (red (pt i))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f z h
    have h1 := congrArg Prod.fst h
    rw [TowResG_rho_apply] at h1
    simpa using h1
  · intro g _ f
    refine Equiv.ext fun x => ?_
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, TowResG_rho_apply, TowResG_th_apply,
      TowResG_th_apply, TowResG_rho_apply, map_mul, mul_assoc]
  · intro g _
    rw [TowResG_th_apply]
    simp [t]
  · intro i g hg
    rw [TowResG_th_apply, TowResG_rho_apply]
    simp only [t, Option.elim_some]
    rw [ha i g hg]
    congr 1
    group
  · intro g hg hpw
    obtain ⟨h1, h2⟩ := hU g hg hpw
    refine ⟨1, Equiv.ext fun x => ?_⟩
    rw [TowResG_th_apply, map_one, Equiv.Perm.one_apply, h1, MulAut.one_apply]
    rcases x with ⟨z, _ | r⟩
    · simp [t]
    · simp [t, h2]
  · refine ⟨R, hR, red, fun i i' e => ⟨a i' * (a i)⁻¹, ?_⟩⟩
    rw [TowResG_rho_apply]
    simp only [inv_mul_cancel_right, e]

theorem TowResG_res {S : Finset ℕ}
    (h : ∀ (q : ℕ) (_ : Fact q.Prime) (j : AlgebraicClosure k →+* PadicAlgCl q), q ∉ S →
      TowResG_Unr α c j ∧ TowResG_Con α c pt j) : J.HasResidueActionOutside k S F α c Y pt := by
  intro q hq j hqS
  obtain ⟨h1, h2⟩ := h q hq j hqS
  exact TowResG_resAt j h1 h2

end V
end PadicSections
