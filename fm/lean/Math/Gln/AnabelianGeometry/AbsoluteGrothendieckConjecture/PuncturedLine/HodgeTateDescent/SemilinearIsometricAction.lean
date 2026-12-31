import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.GroupAction.Quotient

namespace AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent
noncomputable section

structure semilinearIsometricAction (𝕜 X K : Type) [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Group K]
    [TopologicalSpace K] where
  g : K → 𝕜 → 𝕜
  a : K → X → X
  g_mul : ∀ σ τ c, g (σ * τ) c = g σ (g τ c)
  a_mul : ∀ σ τ x, a (σ * τ) x = a σ (a τ x)
  g_norm : ∀ σ c, ‖g σ c‖ = ‖c‖
  a_add : ∀ σ x y, a σ (x + y) = a σ x + a σ y
  a_smul : ∀ σ (c : 𝕜) x, a σ (c • x) = g σ c • a σ x
  a_norm : ∀ σ x, ‖a σ x‖ = ‖x‖
  cont : ∀ x, Continuous fun σ => a σ x

def hasTraceOneAveragingElements {𝕜 X K : Type} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Group K]
    [TopologicalSpace K] (A : semilinearIsometricAction 𝕜 X K) (I : Subgroup K) : Prop :=
  ∀ B : Set K, IsOpen B → (I : Set K) ⊆ B → ∃ (N' : Subgroup K) (_ : Fintype (K ⧸ N')) (e : 𝕜),
    (N' : Set K) ⊆ B ∧ ‖e‖ ≤ 1 ∧ (∀ n ∈ N', A.g n e = e) ∧ (∀ i ∈ I, A.g i e = e) ∧
      ∑ q : K ⧸ N', A.g q.out e = 1

section shift
variable {K : Type} [Group K]

theorem quotient_out_inv_mul_mem (N' : Subgroup K) (x : K) : ((x : K ⧸ N').out)⁻¹ * x ∈ N' :=
  QuotientGroup.eq.mp (QuotientGroup.out_eq' (x : K ⧸ N'))

theorem sum_quotient_out_mul_left₃ {M : Type} [AddCommMonoid M] (N' : Subgroup K) [Fintype (K ⧸ N')] (f : K → M)
    (hf : ∀ s n, n ∈ N' → f (s * n) = f s) (σ : K) :
    ∑ q : K ⧸ N', f (σ * q.out) = ∑ q : K ⧸ N', f q.out := by
  have h1 : ∀ q : K ⧸ N', f (σ * q.out) = f (σ • q).out := by
    intro q
    have e1 : ((σ * q.out : K) : K ⧸ N') = σ • q := by
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      rfl
    have h2 := quotient_out_inv_mul_mem N' (σ * q.out)
    rw [e1] at h2
    calc f (σ * q.out) = f ((σ • q).out * (((σ • q).out)⁻¹ * (σ * q.out))) := by group
      _ = f (σ • q).out := hf _ _ h2
  simp_rw [h1]
  exact Equiv.sum_comp (MulAction.toPerm σ : Equiv.Perm (K ⧸ N')) (fun q => f q.out)

end shift

section act
variable {𝕜 X K : Type} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Group K]
  [TopologicalSpace K] (A : semilinearIsometricAction 𝕜 X K)

def semilinearActionAddMonoidHom (σ : K) : X →+ X := AddMonoidHom.mk' (A.a σ) (A.a_add σ)

theorem semilinearIsometricAction_map_sub (σ : K) (x y : X) : A.a σ (x - y) = A.a σ x - A.a σ y := (semilinearActionAddMonoidHom A σ).map_sub x y

theorem semilinearIsometricAction_map_sum {ι : Type} (s : Finset ι) (σ : K) (f : ι → X) :
    A.a σ (∑ i ∈ s, f i) = ∑ i ∈ s, A.a σ (f i) := map_sum (semilinearActionAddMonoidHom A σ) f s

theorem semilinearIsometricAction_one (x : X) : A.a 1 x = x := by
  have h := A.a_norm 1 (A.a 1 x - x)
  rw [semilinearIsometricAction_map_sub, ← A.a_mul, one_mul, sub_self, norm_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp h.symm)

theorem isometry_semilinearIsometricAction (σ : K) : Isometry (A.a σ) := Isometry.of_dist_eq fun x y => by
  rw [dist_eq_norm, dist_eq_norm, ← semilinearIsometricAction_map_sub, A.a_norm]

end act
end
end AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent
