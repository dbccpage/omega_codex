import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.MultivariateHensel.NewtonIteration

noncomputable section

namespace PadicSections
namespace G

open MvPolynomial

theorem sub_mem_span_pow_of_succ_sub_mem₂ {R : Type} [CommRing R] {n : ℕ} (π : R) (c : ℕ → Fin n → R)
    (h : ∀ k i, c (k + 1) i - c k i ∈ Ideal.span {π ^ (k + 1)}) :
    ∀ k m i, k ≤ m → c m i - c k i ∈ Ideal.span {π ^ (k + 1)} := by
  intro k m i hkm
  induction m, hkm using Nat.le_induction with
  | base => simp
  | succ m hkm ih =>
    have h1 := mem_span_pow_of_le₂ π (by omega : k + 1 ≤ m + 1) _ (h m i)
    have := Ideal.add_mem _ h1 ih
    simpa using this

theorem jacobian_det_sub_mem_span {R : Type} [CommRing R] {n : ℕ} (π : R)
    (P : Fin n → MvPolynomial (Fin n) R) (a c : Fin n → R)
    (hc : ∀ i, c i - a i ∈ Ideal.span {π}) :
    (MvPolynomialJacobian P c).det - (MvPolynomialJacobian P a).det ∈ Ideal.span {π} := by
  set q := Ideal.Quotient.mk (Ideal.span {π})
  have hm : q.mapMatrix (MvPolynomialJacobian P c) = q.mapMatrix (MvPolynomialJacobian P a) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
    apply Ideal.Quotient.eq.mpr
    have h1 := eval_add_sub_eval_mem (Ideal.span {π}) a (c - a) (fun l => by simpa using hc l)
      (pderiv j (P i))
    have e : a + (c - a) = c := by ext l; simp
    rw [e] at h1
    exact h1
  apply Ideal.Quotient.eq.mp
  rw [RingHom.map_det, RingHom.map_det, hm]

theorem exists_newton_seq_jacobian_det {E : Type} [Field E] (O : ValuationSubring E) {n : ℕ}
    (P : Fin n → MvPolynomial (Fin n) O) (a : Fin n → O)
    (hres : ∀ i, IsLocalRing.residue O (eval a (P i)) = 0)
    (hunit : IsUnit (IsLocalRing.residue O (MvPolynomialJacobian P a).det)) :
    IsUnit (MvPolynomialJacobian P a).det ∧ ((∀ i, eval a (P i) = 0) ∨
    ∃ π : O, π ≠ 0 ∧ π ∈ IsLocalRing.maximalIdeal O ∧ ∃ c : ℕ → Fin n → O,
      (∀ k i, c k i - a i ∈ Ideal.span {π}) ∧
      (∀ k i, eval (c k) (P i) ∈ Ideal.span {π ^ (k + 1)}) ∧
      (∀ k m i, k ≤ m → c m i - c k i ∈ Ideal.span {π ^ (k + 1)}) ∧
      (∀ k, (MvPolynomialJacobian P (c k)).det - (MvPolynomialJacobian P a).det ∈ Ideal.span {π})) := by
  have hdet : IsUnit (MvPolynomialJacobian P a).det :=
    (isUnit_map_iff (IsLocalRing.residue O) _).mp hunit
  refine ⟨hdet, ?_⟩
  set I : Ideal O := Ideal.span (Set.range fun i => eval a (P i))
  have hfg : I.FG := Submodule.fg_span (Set.finite_range _)
  have hpr : Submodule.IsPrincipal I := IsBezout.isPrincipal_of_FG I hfg
  set π := Submodule.IsPrincipal.generator I
  have hI : Ideal.span {π} = I := Ideal.span_singleton_generator I
  have hmem : ∀ i, eval a (P i) ∈ Ideal.span {π} := by
    intro i; rw [hI]; exact Ideal.subset_span ⟨i, rfl⟩
  by_cases hπ0 : π = 0
  · left
    intro i
    have := hmem i
    rw [hπ0, Ideal.mem_span_singleton, zero_dvd_iff] at this
    exact this
  right
  have hIm : I ≤ IsLocalRing.maximalIdeal O := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact (IsLocalRing.residue_eq_zero_iff _).mp (hres i)
  have hπm : π ∈ IsLocalRing.maximalIdeal O :=
    hIm (Submodule.IsPrincipal.generator_mem I)
  obtain ⟨c, hc0, hca, hcP, hcs⟩ := exists_newton_seq π P a hmem hdet
  exact ⟨π, hπ0, hπm, c, hca, hcP, sub_mem_span_pow_of_succ_sub_mem₂ π c hcs,
    fun k => jacobian_det_sub_mem_span π P a (c k) (hca k)⟩

end G
end PadicSections
