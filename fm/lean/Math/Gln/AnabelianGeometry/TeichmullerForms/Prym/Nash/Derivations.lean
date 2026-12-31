import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Prym.Nash
open Polynomial

section etale
variable {σ k A B S : Type} [CommRing k] [CommRing A] [CommRing B] [CommRing S] [Algebra k A] {z : σ → A}

variable (B) in
theorem exists_derivation_extension [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.FormallyEtale A B] (δ : Derivation k A A) :
    ∃ D : Derivation k B B, ∀ a, D (algebraMap A B a) = algebraMap A B (δ a) := by
  have h := KaehlerDifferential.isBaseChange_of_formallyEtale k A B
  let l := Algebra.linearMap A B ∘ₗ δ.liftKaehlerDifferential
  exact ⟨(h.lift l).compDer (KaehlerDifferential.D k B),
    fun a => by simpa [l] using h.lift_eq l (KaehlerDifferential.D k A a)⟩

theorem exists_basis (hz : (MvPolynomial.aeval (R := k) z).toRingHom.Etale) :
    ∃ b : Module.Basis σ A Ω[A⁄k], ∀ i, b i = KaehlerDifferential.D k A (z i) := by
  algebraize [(MvPolynomial.aeval (R := k) z).toRingHom]
  exact ⟨((KaehlerDifferential.mvPolynomialBasis k σ).baseChange A).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k _ A), by simp [RingHom.algebraMap_toAlgebra]⟩

theorem smooth_of_coordinates [Finite σ] (hz : (MvPolynomial.aeval (R := k) z).toRingHom.Etale) :
    Algebra.Smooth k A := by
  algebraize [(MvPolynomial.aeval (R := k) z).toRingHom]
  have : Algebra.Smooth k (MvPolynomial σ k) := {}
  exact .comp k (MvPolynomial σ k) A

theorem derivation_eq (hz : (MvPolynomial.aeval (R := k) z).toRingHom.Etale) (φ : A →+* S)
    [Algebra k B] (i : A →ₐ[k] B) (ψ : B →+* S) (hψ : ∀ a, ψ (i a) = φ a) (D : Derivation k B B) (δ : A → S)
    (add : ∀ a b, δ (a + b) = δ a + δ b) (mul : ∀ a b, δ (a * b) = φ a * δ b + φ b * δ a)
    (const : ∀ c, δ (algebraMap k A c) = 0) (h : ∀ j, δ (z j) = ψ (D (i (z j)))) (a : A) :
    δ a = ψ (D (i a)) := by
  obtain ⟨b, hb⟩ := exists_basis hz
  algebraize [φ, φ.comp (algebraMap k A)]
  have leibniz (a b) : δ (a * b) - ψ (D (i (a * b))) =
      φ a * (δ b - ψ (D (i b))) + φ b * (δ a - ψ (D (i a))) := by
    simp [mul, hψ]; ring
  let E : Derivation k A S := .mk' ⟨⟨fun a => δ a - ψ (D (i a)), fun a b => by simp [add]; ring⟩,
    fun c a => by simp only [Algebra.smul_def, leibniz]; simp [const, RingHom.algebraMap_toAlgebra]⟩ leibniz
  have : E.liftKaehlerDifferential = 0 := b.ext fun j => by
    rw [hb, E.liftKaehlerDifferential_comp_D]
    exact sub_eq_zero.2 (h j)
  exact sub_eq_zero.1 ((E.liftKaehlerDifferential_comp_D a).symm.trans congr($this _))

end etale

variable {k l A K S L : Type} [CommRing k] [CommRing l] [CommRing A] [Field K] [CommRing S] [Field L]
  [Algebra k K] [Algebra l S] [Algebra A K] [Algebra A S] [Algebra A L]

theorem exists_simple_root [IsDomain A] [CharZero A] [FaithfulSMul A K] {f : K} (hf : IsAlgebraic A f) :
    ∃ P : A[X], aeval f P = 0 ∧ aeval f (derivative P) ≠ 0 := by
  obtain ⟨P, h₀, hP⟩ := hf
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with | _ n ih
  by_cases h : aeval f (derivative P) = 0
  · have := (natDegree_pos_of_aeval_root h₀ hP (by simp)).ne'
    exact ih _ (hn ▸ natDegree_derivative_lt this) _ (by simpa using this) h rfl
  · exact ⟨P, hP, h⟩

theorem map_derivation [IsDomain A] [CharZero A] [FaithfulSMul A K] [Algebra.IsAlgebraic A K]
    (Φ : K →ₐ[A] L) {j : S →ₐ[A] L} (hj : Function.Injective j) (D : Derivation k K K) (E : Derivation l S S)
    (h : ∀ a, j (E (algebraMap A S a)) = Φ (D (algebraMap A K a))) {f : K} {s : S} (hf : j s = Φ f) :
    j (E s) = Φ (D f) := by
  have H (P : A[X]) : j (E (aeval s P)) - Φ (D (aeval f P)) =
      Φ (aeval f (derivative P)) * (j (E s) - Φ (D f)) := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => simp only [map_add]; linear_combination hP + hQ
    | monomial n a => simp [derivative_monomial, h, hf]; ring
  obtain ⟨P, h₀, h₁⟩ := exists_simple_root (Algebra.IsAlgebraic.isAlgebraic (R := A) f)
  have : aeval s P = 0 := hj (by rw [← aeval_algHom_apply, hf, aeval_algHom_apply, h₀, map_zero, map_zero])
  simpa [this, h₀, h₁, sub_eq_zero] using H P

end MainClauses.AnabelianReciprocity.Forms.Prym.Nash
