import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.RecursiveContinuation

open Complex

namespace GeneralLinearForms.Proofs₂.MellinHolomorphicExtension
open GeneralLinearForms.ArchimedeanModels
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def Phi (δ : ℝ) (J : ℕ) (k : ℤ) (D : ℕ → V →ₗ[ℂ] V) (u : ℤ → ℂ → ℂ) (F : ℤ → V →ₗ[ℂ] (ℂ → ℂ)) (i : ℤ) : V →ₗ[ℂ] (ℂ → ℂ) where
  toFun v s := ∑ j ∈ Finset.range (J + 1), u i s ^ j * F (i + k) (D j v) (s + δ)
  map_add' v w := by
    funext s
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    funext s
    simp [Finset.mul_sum, mul_left_comm]

def IteratedExtension (δ : ℝ) (J : ℕ) (k : ℤ) (D : ℕ → V →ₗ[ℂ] V) (u : ℤ → ℂ → ℂ) (h₀ : ℤ → V →ₗ[ℂ] (ℂ → ℂ)) : ℕ → ℤ → V →ₗ[ℂ] (ℂ → ℂ)
  | 0 => h₀
  | K + 1 => Phi δ J k D u (IteratedExtension δ J k D u h₀ K)

lemma HK_succ_eq_sum (δ : ℝ) (J : ℕ) (k : ℤ) (D : ℕ → V →ₗ[ℂ] V) (u : ℤ → ℂ → ℂ) (h₀ : ℤ → V →ₗ[ℂ] (ℂ → ℂ)) (K : ℕ) (i : ℤ) (v : V) (s : ℂ) :
    IteratedExtension δ J k D u h₀ (K + 1) i v s = ∑ j ∈ Finset.range (J + 1), u i s ^ j * IteratedExtension δ J k D u h₀ K (i + k) (D j v) (s + δ) := rfl

theorem main : St_ext := by
  intro V _ _ δ σ₀ J k D h₀ u hδ hu hd hr
  set G := IteratedExtension δ J k D u h₀ with hG
  have hS : ∀ K i v s, G (K + 1) i v s = ∑ j ∈ Finset.range (J + 1), u i s ^ j * G K (i + k) (D j v) (s + δ) :=
    HK_succ_eq_sum δ J k D u h₀
  have ag : ∀ (K : ℕ) i v (s : ℂ), σ₀ - K * δ < s.re → G (K + 1) i v s = G K i v s := by
    intro K
    induction K with
    | zero =>
      intro i v s hs
      rw [hS]
      exact (hr i v s (by simpa using hs)).symm
    | succ K ih =>
      intro i v s hs
      rw [hS, hS K]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ih]
      push_cast at hs
      simp only [add_re, ofReal_re]
      linarith
  have ag2 : ∀ (m K : ℕ) i v (s : ℂ), σ₀ - K * δ < s.re → G (K + m) i v s = G K i v s := by
    intro m
    induction m with
    | zero => intros; rfl
    | succ m ih =>
      intro K i v s hs
      rw [← add_assoc, ag, ih K i v s hs]
      push_cast
      have : 0 ≤ (m : ℝ) * δ := by positivity
      linarith
  have ag3 : ∀ (K K' : ℕ) i v (s : ℂ), σ₀ - K * δ < s.re → σ₀ - K' * δ < s.re → G K i v s = G K' i v s := by
    intro K K' i v s h h'
    rcases le_total K K' with hl | hl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
      exact (ag2 m K i v s h).symm
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
      exact ag2 m K' i v s h'
  have df : ∀ (K : ℕ) i v (s : ℂ), σ₀ - K * δ < s.re → DifferentiableAt ℂ (G K i v) s := by
    intro K
    induction K with
    | zero =>
      intro i v s hs
      have ho : IsOpen {s : ℂ | σ₀ < s.re} := isOpen_lt continuous_const Complex.continuous_re
      exact (hd i v).differentiableAt (ho.mem_nhds (by simpa using hs))
    | succ K ih =>
      intro i v s hs
      have e : G (K + 1) i v = fun s => ∑ j ∈ Finset.range (J + 1), u i s ^ j * G K (i + k) (D j v) (s + δ) := by
        funext z; exact hS K i v z
      rw [e]
      apply DifferentiableAt.fun_sum
      intro j _
      refine ((hu i s).pow j).mul ?_
      have h1 : DifferentiableAt ℂ (G K (i + k) (D j v)) (s + δ) := by
        apply ih
        push_cast at hs
        simp only [add_re, ofReal_re]
        linarith
      exact DifferentiableAt.comp s (f := fun z : ℂ => z + δ) h1 (by fun_prop)
  let Nn : ℂ → ℕ := fun s => ⌈(σ₀ - s.re) / δ⌉₊ + 1
  have hN : ∀ s : ℂ, σ₀ - Nn s * δ < s.re := by
    intro s
    have := Nat.le_ceil ((σ₀ - s.re) / δ)
    rw [div_le_iff₀ hδ] at this
    simp only [Nn]
    push_cast
    linarith
  let H : ℤ → V →ₗ[ℂ] (ℂ → ℂ) := fun i =>
    { toFun := fun v s => G (Nn s) i v s
      map_add' := fun v w => by funext s; simp
      map_smul' := fun a v => by funext s; simp }
  have hH : ∀ i v (s : ℂ) (K : ℕ), σ₀ - K * δ < s.re → H i v s = G K i v s := fun i v s K hK =>
    ag3 _ _ i v s (hN s) hK
  refine ⟨H, ?_, ?_, ?_⟩
  · intro i v s0
    have ho : IsOpen {s : ℂ | σ₀ - Nn s0 * δ < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have he : H i v =ᶠ[nhds s0] G (Nn s0) i v := by
      filter_upwards [ho.mem_nhds (hN s0)] with s hs using hH i v s _ hs
    exact (df _ i v s0 (hN s0)).congr_of_eventuallyEq he
  · intro i v s hs
    exact hH i v s 0 (by simpa using hs)
  · intro i v s
    have h1 : σ₀ - ((Nn s + 1 : ℕ) : ℝ) * δ < s.re := by
      have := hN s
      push_cast
      linarith
    rw [hH i v s (Nn s + 1) h1, hS]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hH (i + k) (D j v) (s + δ) (Nn s)]
    have := hN s
    simp only [add_re, ofReal_re]
    linarith

end GeneralLinearForms.Proofs₂.MellinHolomorphicExtension
