import Mathlib
noncomputable section
open Classical
set_option linter.style.haveILetI false
namespace PadicSections.G.AdjoinRootFinrank

def psi {K V : Type} [Field K] [AddCommGroup V] [Module K V] (q : Polynomial K) (a : Module.End K V)
    (h : Polynomial.aeval a q = 0) : AdjoinRoot q →ₐ[K] Module.End K V :=
  Ideal.Quotient.liftₐ (Ideal.span {q}) (Polynomial.aeval a) (fun x hx => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    simp [h])

theorem psi_mk {K V : Type} [Field K] [AddCommGroup V] [Module K V] (q : Polynomial K) (a : Module.End K V)
    (h : Polynomial.aeval a q = 0) (c : Polynomial K) : psi q a h (AdjoinRoot.mk q c) = Polynomial.aeval a c := rfl

theorem dvd_finrank {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (q : Polynomial K) (hq : Irreducible q) (a : Module.End K V) (h : Polynomial.aeval a q = 0) :
    q.natDegree ∣ Module.finrank K V := by
  haveI : Fact (Irreducible q) := ⟨hq⟩
  letI : Module (AdjoinRoot q) V := Module.compHom V (psi q a h).toRingHom
  haveI : IsScalarTower K (AdjoinRoot q) V := ⟨fun c x v => by
    show psi q a h (c • x) v = c • psi q a h x v
    rw [map_smul]; rfl⟩
  haveI : Module.Finite (AdjoinRoot q) V := Module.Finite.of_restrictScalars_finite K _ V
  have h1 := Module.finrank_mul_finrank K (AdjoinRoot q) V
  have h2 : Module.finrank K (AdjoinRoot q) = q.natDegree := (AdjoinRoot.powerBasis hq.ne_zero).finrank.trans (by simp)
  rw [← h1, h2]
  exact dvd_mul_right _ _


theorem comm_aeval {K V : Type} [Field K] [AddCommGroup V] [Module K V] (a x : Module.End K V) (hx : Commute x a)
    (c : Polynomial K) : Commute x (Polynomial.aeval a c) := by
  have h1 : Polynomial.aeval a c ∈ Algebra.adjoin K {a} := Polynomial.aeval_mem_adjoin_singleton K a
  have h2 : Algebra.adjoin K {a} ≤ Subalgebra.centralizer K {x} := by
    rw [Algebra.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact hx.eq
  have h3 := h2 h1
  rw [Subalgebra.mem_centralizer_iff] at h3
  exact h3 x rfl

theorem comm_psi {K V : Type} [Field K] [AddCommGroup V] [Module K V] (q : Polynomial K) (a : Module.End K V)
    (h : Polynomial.aeval a q = 0) (x : Module.End K V) (hx : Commute x a) (c : AdjoinRoot q) :
    Commute x (psi q a h c) := by
  induction c using AdjoinRoot.induction_on with
  | ih p => rw [psi_mk]; exact comm_aeval a x hx p

theorem psi_root {K V : Type} [Field K] [AddCommGroup V] [Module K V] (q : Polynomial K) (a : Module.End K V)
    (h : Polynomial.aeval a q = 0) : psi q a h (AdjoinRoot.root q) = a := by
  rw [← AdjoinRoot.mk_X, psi_mk, Polynomial.aeval_X]

end PadicSections.G.AdjoinRootFinrank
