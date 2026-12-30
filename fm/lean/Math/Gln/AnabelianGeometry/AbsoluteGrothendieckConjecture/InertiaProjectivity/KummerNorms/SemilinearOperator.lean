import Mathlib

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.KummerNormSymmetry
open Polynomial
noncomputable section

section Ops
variable (F : Type*) [Field F] {V : Type*} [Field V] [Algebra F V]

def twistedMulOperator (σ : V →ₐ[F] V) (γ : V) : Module.End F V :=
  LinearMap.mulLeft F γ ∘ₗ σ.toLinearMap

theorem twistedMulOperator_apply (σ : V →ₐ[F] V) (γ v : V) : twistedMulOperator F σ γ v = γ * σ v := rfl

theorem twistedMulOperator_pow (σ : V →ₐ[F] V) (γ : V) (n : ℕ) (v : V) :
    (twistedMulOperator F σ γ ^ n) v = (∏ j ∈ Finset.range n, (σ ^ j) γ) * (σ ^ n) v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, twistedMulOperator_apply, map_mul, map_prod,
      Finset.prod_range_succ']
    simp only [pow_succ', AlgHom.mul_apply, pow_zero, AlgHom.one_apply]
    ring

theorem mul_aeval_eq_aeval_mul_of_semiconjBy {R Y Y' : Module.End F V} (h : SemiconjBy R Y Y') (f : F[X]) :
    R * aeval Y f = aeval Y' f * R := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, mul_add, add_mul, hf, hg]
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, ← mul_assoc, ← Algebra.commutes, mul_assoc,
      (h.pow_right n).eq, mul_assoc]

theorem dvd_of_irreducible_of_aeval_apply_eq_zero (Y : Module.End F V) {v : V} (hv : v ≠ 0) {q : F[X]} (hq : Irreducible q)
    (hqY : aeval Y q v = 0) {f : F[X]} (hf : aeval Y f v = 0) : q ∣ f := by
  let I : Ideal F[X] :=
    { carrier := {f | aeval Y f v = 0}
      add_mem' := by
        intro f g hf hg
        simp only [Set.mem_ofPred_eq] at hf hg ⊢
        rw [map_add, LinearMap.add_apply, hf, hg, add_zero]
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, map_zero, LinearMap.zero_apply]
      smul_mem' := by
        intro c f hf
        simp only [Set.mem_ofPred_eq] at hf ⊢
        rw [smul_eq_mul, map_mul, Module.End.mul_apply, hf, map_zero] }
  have hmax := PrincipalIdealRing.isMaximal_of_irreducible hq
  have hle : Ideal.span {q} ≤ I := (Ideal.span_singleton_le_iff_mem _).2 hqY
  have hne : I ≠ ⊤ := by
    intro h
    have h1 : (1 : F[X]) ∈ I := h ▸ Submodule.mem_top
    apply hv
    simpa [I] using h1
  have heq := hmax.eq_of_le hne hle
  have hmem : f ∈ (F[X] ∙ q) := by
    rw [heq]
    exact hf
  exact Ideal.mem_span_singleton.1 hmem

theorem exists_aeval_apply_eq_of_finrank_eq_degree [FiniteDimensional F V] (Y : Module.End F V) {v : V} (hv : v ≠ 0) {q : F[X]}
    (hq : Irreducible q) (hqY : aeval Y q v = 0) {n : ℕ} (hdeg : q.degree = n)
    (hdim : Module.finrank F V = n) (x : V) : ∃ h : F[X], aeval Y h v = x := by
  let Φ : degreeLT F n →ₗ[F] V :=
    { toFun := fun f => aeval Y (f : F[X]) v
      map_add' := by
        intro f g
        simp only [Submodule.coe_add, map_add, LinearMap.add_apply]
      map_smul' := by
        intro c f
        simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have hd : q ∣ (f : F[X]) := dvd_of_irreducible_of_aeval_apply_eq_zero F Y hv hq hqY hf
    have hlt : (f : F[X]).degree < q.degree := by
      rw [hdeg]
      exact mem_degreeLT.1 f.2
    exact Subtype.ext (eq_zero_of_dvd_of_degree_lt hd hlt)
  have : FiniteDimensional F (degreeLT F n) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv F n).symm
  have hfr : Module.finrank F (degreeLT F n) = Module.finrank F V := by
    rw [(degreeLTEquiv F n).finrank_eq, Module.finrank_fin_fun, hdim]
  obtain ⟨f, hf⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hinj x
  exact ⟨f, hf⟩

end Ops

section Reindex
variable {E : Type*} [Field E]

theorem prod_range_inv_pow_eq_prod_range_pow {p : ℕ} {ξ : E} (hξ : ξ ^ p = 1) (φ : E → E) :
    ∏ j ∈ Finset.range p, φ (ξ⁻¹ ^ j) = ∏ j ∈ Finset.range p, φ (ξ ^ j) := by
  have hinv : ∀ j ∈ Finset.range p, (p - (p - j) % p) % p = j := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      simp
    · rw [Nat.mod_eq_of_lt (by omega : p - j < p), Nat.mod_eq_of_lt (by omega : p - (p - j) < p)]
      omega
  refine Finset.prod_nbij' (fun j => (p - j) % p) (fun j => (p - j) % p) ?_ ?_ hinv hinv ?_
  · intro j hj
    exact Finset.mem_range.2 (Nat.mod_lt _ (by have := Finset.mem_range.1 hj; omega))
  · intro j hj
    exact Finset.mem_range.2 (Nat.mod_lt _ (by have := Finset.mem_range.1 hj; omega))
  · intro j hj
    have hj' := Finset.mem_range.1 hj
    congr 1
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      simp
    · rw [Nat.mod_eq_of_lt (by omega : p - j < p), inv_pow]
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      rw [← pow_add, Nat.sub_add_cancel hj'.le, hξ]

end Reindex

end
end AbsoluteGrothendieck.InertiaProjectiveLifting.KummerNormSymmetry
