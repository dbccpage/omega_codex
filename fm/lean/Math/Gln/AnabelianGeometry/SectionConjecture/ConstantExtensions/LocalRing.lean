import Gln.AnabelianGeometry.SectionConjecture.ConstantExtensions.TensorProduct

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.ConstantExtensionPlaces
open scoped IntermediateField Polynomial TensorProduct
open Module

variable {k L k' : Type} [Field k] [CharZero k] [Field L] [Field k'] [Algebra k L] [Algebra k k']

def ev (φ : L →ₐ[k] k') : k' ⊗[k] L →ₐ[k'] k' := Algebra.TensorProduct.lift (AlgHom.id k' k') φ fun _ _ => .all _ _

@[simp] theorem ev_tmul (φ : L →ₐ[k] k') (c : k') (a : L) : ev φ (c ⊗ₜ a) = c * φ a := rfl

def sat (φ : L →ₐ[k] k') (π : k' ⊗[k] L) : Ideal (k' ⊗[k] L) where
  carrier := {x | ∃ s y, ev φ s ≠ 0 ∧ s * x = π * y}
  zero_mem' := ⟨1, 0, by simp, by simp⟩
  add_mem' := by
    rintro x x' ⟨s, y, hs, h⟩ ⟨s', y', hs', h'⟩
    exact ⟨s * s', s' * y + s * y', by simp [hs, hs'], by linear_combination s' * h + s * h'⟩
  smul_mem' := by
    rintro c x ⟨s, y, hs, h⟩
    exact ⟨s, c * y, hs, by rw [smul_eq_mul]; linear_combination c * h⟩

theorem mem_sat (h : Algebra.trdeg k L = 1) {t : L} (ht : Transcendental k t) (φ : L →ₐ[k] k') {x : k' ⊗[k] L}
    (hx : ev φ x = 0) : x ∈ sat φ (1 ⊗ₜ t - φ t ⊗ₜ 1) := by
  set J := sat φ (1 ⊗ₜ t - φ t ⊗ₜ 1)
  let α : L →ₐ[k] k' ⊗[k] L := Algebra.TensorProduct.includeRight
  let β : L →ₐ[k] k' ⊗[k] L := Algebra.TensorProduct.includeLeft.comp φ
  let m := Ideal.Quotient.mkₐ k J
  have h0 : (m.comp α).comp k⟮t⟯.val = (m.comp β).comp k⟮t⟯.val := by
    refine IntermediateField.adjoin_algHom_ext k ?_
    rintro _ rfl
    exact Ideal.Quotient.eq.2 ⟨1, 1, by simp, by simp [α, β]⟩
  have h1 (a : L) : β a - α a ∈ J := by
    have ha : IsIntegral k⟮t⟯ a := (alg_adjoin (k' := k) (T := L) h ht a).isIntegral
    haveI : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
    have hs : IsSeparable k⟮t⟯ a := (minpoly.irreducible ha).separable
    have hq : (minpolyDiv k⟮t⟯ a).eval a ≠ 0 := by
      rw [eval_minpolyDiv_self]
      exact hs.aeval_derivative_ne_zero (minpoly.aeval _ _)
    have h2 : ((minpoly k⟮t⟯ a).map (algebraMap _ L)).eval₂ (α : L →+* _) (β a) ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, Polynomial.eval₂_map, Polynomial.hom_eval₂]
      have e : (Ideal.Quotient.mk J).comp ((α : L →+* _).comp (algebraMap k⟮t⟯ L)) =
          ((m.comp β : L →ₐ[k] _) : L →+* _).comp (algebraMap k⟮t⟯ L) := congrArg AlgHom.toRingHom h0
      rw [e]
      refine (Polynomial.hom_eval₂ _ _ (m.comp β).toRingHom a).symm.trans ?_
      rw [← Polynomial.aeval_def, minpoly.aeval, map_zero]
    rw [← minpolyDiv_spec, Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C] at h2
    obtain ⟨s, y, hs, e⟩ := h2
    refine ⟨_, y, ?_, (mul_assoc ..).trans e⟩
    rw [map_mul]
    refine mul_ne_zero hs ?_
    have e1 := Polynomial.hom_eval₂ (minpolyDiv k⟮t⟯ a) (α : L →+* k' ⊗[k] L) (ev φ : k' ⊗[k] L →+* k') (β a)
    have e2 : (ev φ : k' ⊗[k] L →+* k').comp (α : L →+* k' ⊗[k] L) = (φ : L →+* k') := by
      ext c
      simp [α]
    have e3 : (ev φ : k' ⊗[k] L →+* k') (β a) = (φ : L →+* k') a := by simp [β]
    rw [e2, e3, Polynomial.eval₂_at_apply] at e1
    exact e1.trans_ne ((map_ne_zero _).2 hq)
  have h3 (x : k' ⊗[k] L) : ev φ x ⊗ₜ 1 - x ∈ J := by
    induction x with
    | tmul c a => simpa [α, β, mul_sub] using J.mul_mem_left (c ⊗ₜ 1) (h1 a)
    | add x y hx hy =>
      convert J.add_mem hx hy using 1
      rw [map_add, TensorProduct.add_tmul]
      ring
  simpa [hx] using h3 x

theorem exists_pow [IsDomain (k' ⊗[k] L)] (h : Algebra.trdeg k L = 1) {t : L} (ht : Transcendental k t) (φ : L →ₐ[k] k')
    (hπ : (1 ⊗ₜ t - φ t ⊗ₜ 1 : k' ⊗[k] L) ≠ 0) {x : k' ⊗[k] L} (hx : x ≠ 0) :
    ∃ (n : ℕ) (s y : k' ⊗[k] L), ev φ s ≠ 0 ∧ ev φ y ≠ 0 ∧ s * x = (1 ⊗ₜ t - φ t ⊗ₜ 1) ^ n * y := by
  set π : k' ⊗[k] L := 1 ⊗ₜ t - φ t ⊗ₜ 1 with hπd
  by_contra! H
  have h1 (n : ℕ) : ∃ s y, ev φ s ≠ 0 ∧ s * x = π ^ n * y := by
    induction n with
    | zero => exact ⟨1, x, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨s, y, hs, e⟩ := ih
      obtain ⟨s', y', hs', e'⟩ := mem_sat h ht φ (x := y) (by_contra fun hy => H n s y hs hy e)
      exact ⟨s * s', y', by simp [hs, hs'], by linear_combination s' * e + π ^ n * e'⟩
  letI := (Polynomial.aeval (R := k) t).toAlgebra
  letI := (Polynomial.aeval (R := k') (1 ⊗ₜ t : k' ⊗[k] L)).toAlgebra
  have h2 (x : k' ⊗[k] L) : IsAlgebraic k'[X] x := by
    induction x with
    | tmul c a =>
      have h3 : IsAlgebraic k'[X] (1 ⊗ₜ a : k' ⊗[k] L) :=
        ((alg_of_trdeg h ht).isAlgebraic a).ringHom_of_comp_eq (Polynomial.mapRingHom (algebraMap k k'))
          (Algebra.TensorProduct.includeRight (R := k) (A := k')).toRingHom
          (Polynomial.map_injective _ (algebraMap k _).injective) (RingHom.ext fun p =>
            (Polynomial.aeval_map_algebraMap k' _ p).trans
              (Polynomial.aeval_algHom_apply (Algebra.TensorProduct.includeRight (R := k) (A := k')) t p))
      convert (isAlgebraic_algebraMap (Polynomial.C c)).mul h3 using 1
      change _ = Polynomial.aeval _ _ * _
      simp
    | add x y hx hy => exact hx.add hy
  obtain ⟨q, hq, g, hg⟩ := (h2 x).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hx)
  obtain ⟨u, hu, hu'⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq (φ t)
  obtain ⟨s, y, hs, e⟩ := h1 (q.rootMultiplicity (φ t) + 1)
  generalize q.rootMultiplicity (φ t) = n at hu e
  have e1 : π ^ n * Polynomial.aeval (1 ⊗ₜ t : k' ⊗[k] L) u = x * g := by
    rw [← hg, hu]
    change _ = Polynomial.aeval _ _
    simp [hπd]
  have e2 : s * Polynomial.aeval (1 ⊗ₜ t : k' ⊗[k] L) u = π * (y * g) :=
    mul_left_cancel₀ (pow_ne_zero n hπ) (by linear_combination s * e1 + g * e)
  have e3 := congrArg (ev φ) e2
  rw [map_mul, map_mul, ← Polynomial.aeval_algHom_apply] at e3
  rw [Polynomial.dvd_iff_isRoot] at hu'
  apply hu'
  simpa [hπd, hs] using e3

end SectionsAndComplements.FunctionField₂.ConstantExtensionPlaces
