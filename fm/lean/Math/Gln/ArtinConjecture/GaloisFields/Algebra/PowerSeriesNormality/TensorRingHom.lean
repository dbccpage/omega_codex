import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.TensorReducedPrincipalKernel
open scoped TensorProduct
open Polynomial

theorem ev {R S : Type} [CommRing R] [CommRing S] (χ : PowerSeries R →+* S) (p : R[X]) :
    χ (p : PowerSeries R) = p.eval₂ (χ.comp PowerSeries.C) (χ PowerSeries.X) := by
  have : χ.comp (Polynomial.coeToPowerSeries.ringHom) =
      Polynomial.eval₂RingHom (χ.comp PowerSeries.C) (χ PowerSeries.X) := by
    ext a <;> simp
  exact congrArg (fun F : R[X] →+* S => F p) this

theorem surj {R : Type} [CommRing R] {P : R[X]} {I : Ideal R} (hP : P.IsDistinguishedAt I)
    [IsAdicComplete I R] (y : PowerSeries R) :
    ∃ q : R[X], y - (q : PowerSeries R) ∈ Ideal.span {(P : PowerSeries R)} := by
  obtain ⟨z, hz⟩ := hP.algEquivQuotient.surjective (Ideal.Quotient.mk _ y)
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨q, ?_⟩
  rw [Polynomial.IsDistinguishedAt.algEquivQuotient_apply] at hz
  have := Ideal.Quotient.eq.1 hz
  rw [← neg_sub]; exact (Ideal.neg_mem_iff _).2 (by simpa using this)

theorem symm_mk {R : Type} [CommRing R] {P : R[X]} {I : Ideal R} (hP : P.IsDistinguishedAt I)
    [IsAdicComplete I R] (q : R[X]) :
    hP.algEquivQuotient.symm (Ideal.Quotient.mk _ (q : PowerSeries R)) = Ideal.Quotient.mk _ q := by
  rw [AlgEquiv.symm_apply_eq, Polynomial.IsDistinguishedAt.algEquivQuotient_apply]
  rfl

def liftRH {A T B C : Type} [CommRing A] [CommRing T] [CommRing B] [CommRing C] [Algebra A T] [Algebra A B]
    (u : T →+* C) (v : B →+* C) (h : ∀ a, v (algebraMap A B a) = u (algebraMap A T a)) : T ⊗[A] B →+* C :=
  letI : Algebra A C := (u.comp (algebraMap A T)).toAlgebra
  (Algebra.TensorProduct.lift (⟨u, fun _ => rfl⟩ : T →ₐ[A] C) (⟨v, h⟩ : B →ₐ[A] C)
    (fun _ _ => Commute.all _ _)).toRingHom

theorem liftRH_tmul {A T B C : Type} [CommRing A] [CommRing T] [CommRing B] [CommRing C] [Algebra A T]
    [Algebra A B] (u : T →+* C) (v : B →+* C) (h : ∀ a, v (algebraMap A B a) = u (algebraMap A T a))
    (t : T) (b : B) : liftRH u v h (t ⊗ₜ b) = u t * v b := by
  simp [liftRH]

section
variable {A₀ B₀ R R' T : Type} [CommRing A₀] [CommRing B₀] [CommRing R] [CommRing R'] [CommRing T]
  [Algebra A₀ B₀] [Algebra A₀ T]
  (φ : R →+* R') (α : A₀ ≃+* PowerSeries R) (β : B₀ ≃+* PowerSeries R')
  (hc : ∀ a, β (algebraMap A₀ B₀ a) = PowerSeries.map φ (α a))
  (P : R[X]) {I : Ideal R} {I' : Ideal R'} (hP : P.IsDistinguishedAt I) (hP' : (P.map φ).IsDistinguishedAt I')
  [IsAdicComplete I R] [IsAdicComplete I' R']
  (hT : algebraMap A₀ T (α.symm (P : PowerSeries R)) = 0)
include hc hP hP' hT

theorem inj_exists :
    letI : Algebra R T := ((algebraMap A₀ T).comp (α.symm.toRingHom.comp PowerSeries.C)).toAlgebra
    letI : Algebra R R' := φ.toAlgebra
    ∃ F : T ⊗[A₀] B₀ →+* T ⊗[R] R', Function.Injective F := by
  let _ : Algebra R T := ((algebraMap A₀ T).comp (α.symm.toRingHom.comp PowerSeries.C)).toAlgebra
  let _ : Algebra R R' := φ.toAlgebra
  let χT : PowerSeries R →+* T := (algebraMap A₀ T).comp α.symm.toRingHom
  have hχC : χT.comp PowerSeries.C = algebraMap R T := rfl
  let x : T := χT PowerSeries.X
  let incL : T →+* T ⊗[R] R' := Algebra.TensorProduct.includeLeftRingHom
  let incR : R' →+* T ⊗[R] R' := (Algebra.TensorProduct.includeRight (R := R) (A := T) (B := R')).toRingHom
  have hRL : incR.comp φ = incL.comp (algebraMap R T) := by
    ext r
    change (Algebra.TensorProduct.includeRight (R := R) (A := T) (B := R')) (algebraMap R R' r) = _
    rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]; rfl
  have hpoly : ∀ q : R[X], (q.map φ).eval₂ incR (incL x) = incL (χT q) := by
    intro q
    rw [eval₂_map, hRL, ← Polynomial.hom_eval₂, ev χT q, hχC]
  have hPT : (P.map φ).eval₂ incR (incL x) = 0 := by
    rw [hpoly]; simp only [χT, RingHom.coe_comp, Function.comp_apply]
    change incL (algebraMap A₀ T (α.symm (P : PowerSeries R))) = 0
    rw [hT, map_zero]
  let θ : R'[X] ⧸ Ideal.span {P.map φ} →+* T ⊗[R] R' :=
    Ideal.Quotient.lift _ (Polynomial.eval₂RingHom incR (incL x)) (fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      simp [hPT])
  let ψB : B₀ →+* T ⊗[R] R' :=
    θ.comp (hP'.algEquivQuotient.symm.toRingEquiv.toRingHom.comp ((Ideal.Quotient.mk _).comp β.toRingHom))
  have hK : ∀ (b : B₀) (q : R'[X]), β b - (q : PowerSeries R') ∈ Ideal.span {((P.map φ : R'[X]) : PowerSeries R')} →
      ψB b = (q.eval₂ incR (incL x)) := by
    intro b q hq
    have e1 : Ideal.Quotient.mk (Ideal.span {((P.map φ : R'[X]) : PowerSeries R')}) (β b) =
        Ideal.Quotient.mk _ (q : PowerSeries R') := Ideal.Quotient.eq.2 hq
    simp only [ψB, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [e1]
    erw [symm_mk hP' q]
    simp [θ]
  have hcompat : ∀ a : A₀, ψB (algebraMap A₀ B₀ a) = incL (algebraMap A₀ T a) := by
    intro a
    obtain ⟨q, hq⟩ := surj hP (α a)
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 hq
    rw [hK (algebraMap A₀ B₀ a) (q.map φ), hpoly]
    · congr 1
      have : a = α.symm ((q : PowerSeries R) + s * (P : PowerSeries R)) := by
        rw [hs, add_sub_cancel, RingEquiv.symm_apply_apply]
      conv_rhs => rw [this]
      simp only [χT, RingHom.coe_comp, Function.comp_apply, map_add, map_mul]
      rw [hT, mul_zero, add_zero]; rfl
    · rw [hc, Polynomial.polynomial_map_coe, Polynomial.polynomial_map_coe, ← map_sub, ← hs, map_mul]
      exact Ideal.mem_span_singleton'.2 ⟨_, rfl⟩
  let Ψ : T ⊗[A₀] B₀ →+* T ⊗[R] R' := liftRH incL ψB hcompat
  have h1a : ∀ a : A₀, (1 : T) ⊗ₜ[A₀] algebraMap A₀ B₀ a = algebraMap A₀ T a ⊗ₜ[A₀] (1 : B₀) := by
    intro a
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  let χB : PowerSeries R' →+* T ⊗[A₀] B₀ :=
    (Algebra.TensorProduct.includeRight (R := A₀) (A := T) (B := B₀)).toRingHom.comp β.symm.toRingHom
  have hB : ∀ a : A₀, χB (PowerSeries.map φ (α a)) = algebraMap A₀ T a ⊗ₜ[A₀] (1 : B₀) := by
    intro a
    rw [← hc]
    simp [χB]

  let jR : R' →+* T ⊗[A₀] B₀ := χB.comp PowerSeries.C
  have hjR : ∀ r : R, jR (φ r) = algebraMap R T r ⊗ₜ[A₀] (1 : B₀) := by
    intro r
    have := hB (α.symm (PowerSeries.C r))
    rw [RingEquiv.apply_symm_apply, PowerSeries.map_C] at this
    exact this
  let Φ : T ⊗[R] R' →+* T ⊗[A₀] B₀ := liftRH Algebra.TensorProduct.includeLeftRingHom jR hjR
  have hΦR : Φ.comp incR = jR := by
    ext c
    change Φ ((1 : T) ⊗ₜ c) = jR c
    refine (liftRH_tmul _ _ _ _ _).trans ?_
    simp [← Algebra.TensorProduct.one_def]
  have hΦx : Φ (incL x) = χB PowerSeries.X := by
    have := hB (α.symm PowerSeries.X)
    rw [RingEquiv.apply_symm_apply, PowerSeries.map_X] at this
    rw [this]
    change Φ (x ⊗ₜ 1) = _
    refine (liftRH_tmul _ _ _ _ _).trans ?_
    simp [x, χT]
  have hΦψ : ∀ b : B₀, Φ (ψB b) = (1 : T) ⊗ₜ[A₀] b := by
    intro b
    obtain ⟨q, hq⟩ := surj hP' (β b)
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 hq
    rw [hK b q hq]
    have e2 : Φ (q.eval₂ incR (incL x)) = χB q := by
      rw [Polynomial.hom_eval₂, hΦR, hΦx, ev χB q]
    rw [e2]
    have e3 : (1 : T) ⊗ₜ[A₀] b = χB (β b) := by simp [χB]
    rw [e3, show β b = q + s * ((P.map φ : R'[X]) : PowerSeries R') by rw [hs]; ring, map_add, map_mul]
    have e4 : χB ((P.map φ : R'[X]) : PowerSeries R') = 0 := by
      rw [Polynomial.polynomial_map_coe, ← RingEquiv.apply_symm_apply α (P : PowerSeries R), hB, hT,
        TensorProduct.zero_tmul]
    rw [e4, mul_zero, add_zero]
  have key : ∀ y, Φ (Ψ y) = y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul t b =>
      simp only [Ψ, liftRH_tmul, map_mul]
      rw [hΦψ]
      have e5 : Φ (incL t) = t ⊗ₜ[A₀] (1 : B₀) := by
        change Φ (t ⊗ₜ 1) = _
        refine (liftRH_tmul _ _ _ _ _).trans ?_
        simp [← Algebra.TensorProduct.one_def]
      rw [e5, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add y z hy hz => rw [map_add, map_add, hy, hz]
  refine ⟨Ψ, fun y z h => ?_⟩
  rw [← key y, ← key z]; exact congrArg Φ h
end

end ArtinGaloisProofs.TensorReducedPrincipalKernel
