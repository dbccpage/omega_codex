import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.CuspFormCompleteness

namespace GeneralLinearForms.Proofs₂.SchurLemmaEigenvalue
open Module
open scoped ComplexConjugate

variable {U : Type} [AddCommGroup U] [Module ℂ U] (s : U →ₗ[ℂ] U →ₗ⋆[ℂ] ℂ)

theorem eig (hd : ∀ x, s x x = 0 → x = 0) (E : Submodule ℂ U) [FiniteDimensional ℂ E] (hE : E ≠ ⊥) (Q : U →ₗ[ℂ] U) :
    ∃ a ∈ E, a ≠ 0 ∧ ∃ l : ℂ, ∀ e ∈ E, s (Q a - l • a) e = 0 := by
  classical
  let b := Module.finBasis ℂ E
  have hsp : ∀ x : U, (∀ k, s x (b k : U) = 0) → ∀ e ∈ E, s x e = 0 := by
    intro x hx e he
    have h1 := b.sum_repr ⟨e, he⟩
    have h2 : e = ∑ k, (b.repr ⟨e, he⟩ k) • (b k : U) := by
      calc e = ((∑ k, b.repr ⟨e, he⟩ k • b k : E) : U) := by rw [h1]
        _ = _ := by rw [Submodule.coe_sum]; rfl
    rw [h2, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smulₛₗ, hx k, smul_zero]
  let L₂ : E →ₗ[ℂ] (Fin (finrank ℂ E) → ℂ) := LinearMap.pi fun k => (s.flip (b k : U)) ∘ₗ E.subtype
  let L₁ : E →ₗ[ℂ] (Fin (finrank ℂ E) → ℂ) := LinearMap.pi fun k => (s.flip (b k : U)) ∘ₗ Q ∘ₗ E.subtype
  have hinj : Function.Injective L₂ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have h1 : ∀ k, s (a : U) (b k : U) = 0 := fun k => congrFun ha k
    exact Subtype.ext (hd _ (hsp _ h1 _ a.2))
  let e := LinearMap.linearEquivOfInjective L₂ hinj (by simp)
  have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.2 hE
  obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue ((e.symm : _ →ₗ[ℂ] E) ∘ₗ L₁)
  obtain ⟨v, hv⟩ := hl.exists_hasEigenvector
  have h1 : e.symm (L₁ v) = l • v := hv.apply_eq_smul
  have h2 : L₁ v = l • L₂ v := by
    have := congrArg e h1
    rw [LinearEquiv.apply_symm_apply, map_smul] at this
    exact this
  refine ⟨v, v.2, fun h => hv.2 (Subtype.ext h), l, hsp _ fun k => ?_⟩
  have h3 : s (Q v) (b k : U) = l * s (v : U) (b k : U) := congrFun h2 k
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, h3, smul_eq_mul, sub_self]

variable {H : Type} [Group H] (P : H → U →ₗ[ℂ] U)

def OrbitOrthogonal (ψ : U) : Set U := {w | ∀ x, s (P x ψ) w = 0}
def OrbitDoubleOrthogonal (ψ : U) : Submodule ℂ U where
  carrier := {v | ∀ w ∈ OrbitOrthogonal s P ψ, s v w = 0}
  add_mem' := by intro a b ha hb w hw; simp [ha w hw, hb w hw]
  zero_mem' := by intro w _; simp
  smul_mem' := by intro c a ha w hw; simp [ha w hw]

variable {ι : Type} (Tj : ι → U →ₗ[ℂ] U) (c : ι → ℂ)
def JointEigenspace₄ : Submodule ℂ U where
  carrier := {v | ∀ j, Tj j v = c j • v}
  add_mem' := by intro a b ha hb j; simp [ha j, hb j]
  zero_mem' := by intro j; simp
  smul_mem' := by intro z a ha j; rw [map_smul, ha j, smul_comm]

structure Hy (i : ι) (T : U →ₗ[ℂ] U) (c' : ℂ) : Prop where
  cs : ∀ a b, s b a = conj (s a b)
  df : ∀ x, s x x = 0 → x = 0
  p1 : ∀ a, P 1 a = a
  pm : ∀ x z a, P x (P z a) = P (x * z) a
  pu : ∀ x a b, s (P x a) b = s a (P x⁻¹ b)
  ts : ∀ j a b, s (Tj j a) b = s a (Tj j b)
  tp : ∀ j, j ≠ i → ∀ x a, Tj j (P x a) = P x (Tj j a)
  bn : ∀ a w, (∀ x, s (P x a) w = 0) → s a (Tj i w) = 0
  hT : ∀ v, (∀ j, j ≠ i → Tj j v = c j • v) → (∀ j, j ≠ i → Tj j (Tj i v) = c j • Tj i v) → T v = c' • Tj i v
  c0 : c' ≠ 0
  ci : c i ≠ 0
  rz : ∀ ψ, (∀ b ∈ OrbitDoubleOrthogonal s P ψ, T b ∈ OrbitDoubleOrthogonal s P ψ) → ∀ u, ∃ p ∈ OrbitDoubleOrthogonal s P ψ, ∀ b ∈ OrbitDoubleOrthogonal s P ψ, s (T b) u = s b p

variable {s P Tj c} {i : ι} {T : U →ₗ[ℂ] U} {c' : ℂ} (h : Hy s P Tj c i T c')
include h

theorem orb_mem (ψ : U) (x : H) : P x ψ ∈ OrbitDoubleOrthogonal s P ψ := fun _ hw => hw x
theorem self_mem (ψ : U) : ψ ∈ OrbitDoubleOrthogonal s P ψ := by have := orb_mem h ψ 1; rwa [h.p1] at this
theorem nn_P {ψ w : U} (hw : w ∈ OrbitOrthogonal s P ψ) (z : H) : P z w ∈ OrbitOrthogonal s P ψ := by
  intro x
  have := h.pu z⁻¹ (P x ψ) w
  rw [inv_inv] at this
  rw [← this, h.pm]; exact hw _
theorem V_P {ψ v : U} (hv : v ∈ OrbitDoubleOrthogonal s P ψ) (z : H) : P z v ∈ OrbitDoubleOrthogonal s P ψ := by
  intro w hw; rw [h.pu]; exact hv _ (nn_P h hw _)
theorem V_mono {ψ a : U} (ha : a ∈ OrbitDoubleOrthogonal s P ψ) : OrbitDoubleOrthogonal s P a ≤ OrbitDoubleOrthogonal s P ψ :=
  fun _ hv w hw => hv w fun x => V_P h ha x w hw
theorem V_B {ψ v : U} (hv : v ∈ OrbitDoubleOrthogonal s P ψ) : Tj i v ∈ OrbitDoubleOrthogonal s P ψ := by
  intro w hw; rw [h.ts]; apply hv; intro x; apply h.bn; intro z; rw [h.pm]; exact hw _
theorem aux (j : ι) (a d : U) : s a (Tj j d - conj (c j) • d) = s (Tj j a - c j • a) d := by
  simp [map_sub, h.ts]
theorem V_T {j : ι} (hj : j ≠ i) {ψ v : U} (hψ : Tj j ψ = c j • ψ) (hv : v ∈ OrbitDoubleOrthogonal s P ψ) : Tj j v = c j • v := by
  apply sub_eq_zero.1; apply h.df
  rw [← aux h]
  apply hv; intro x
  rw [aux h, h.tp j hj, hψ, map_smul, sub_self]; simp

end GeneralLinearForms.Proofs₂.SchurLemmaEigenvalue
