import Mathlib

namespace PadicSections.G.FiniteTypeTensorDomain


open MvPolynomial

theorem exists_point {κ B : Type} [Field κ] [IsAlgClosed κ] [CommRing B] [IsDomain B] [Algebra κ B]
    [Algebra.FiniteType κ B] (b : B) (hb : b ≠ 0) :
    ∃ φ : B →ₐ[κ] κ, φ b ≠ 0 := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹_›
  obtain ⟨p, rfl⟩ := hf b
  by_contra hall
  push Not at hall
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime (f : MvPolynomial (Fin n) κ →+* B)
  have hp : p ∈ vanishingIdeal κ (zeroLocus κ (RingHom.ker f)) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    have hle : RingHom.ker f ≤ RingHom.ker (aeval (R := κ) x) := fun q hq => by
      rw [RingHom.mem_ker]; exact hx q hq
    let e := Ideal.quotientKerAlgEquivOfSurjective hf
    let φ : B →ₐ[κ] κ := (Ideal.Quotient.liftₐ (RingHom.ker f) (aeval x) (fun q hq => hle hq)).comp
      e.symm.toAlgHom
    have h1 : φ (f p) = aeval x p := by
      have : e.symm (f p) = Ideal.Quotient.mk _ p := by
        rw [AlgEquiv.symm_apply_eq]; rfl
      simp only [φ, AlgHom.comp_apply]
      erw [this]
      rfl
    rw [← h1]; exact hall φ
  rw [IsPrime.vanishingIdeal_zeroLocus] at hp
  exact hb (RingHom.mem_ker.mp hp)


open TensorProduct

section Co
variable {κ A B C : Type} [Field κ] [CommRing A] [Algebra κ A] [CommRing B] [Algebra κ B]
  [CommRing C] [Algebra κ C] {ι : Type} [DecidableEq ι] (b : Module.Basis ι κ A)

theorem coord_map (ψ : B →ₐ[κ] C) (z : A ⊗[κ] B) (i : ι) :
    equivFinsuppOfBasisLeft b (Algebra.TensorProduct.map (AlgHom.id κ A) ψ z) i =
      ψ (equivFinsuppOfBasisLeft b z i) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a c => simp [Algebra.TensorProduct.map_tmul, map_smul]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

theorem coord_rid (ψ : B →ₐ[κ] κ) (z : A ⊗[κ] B) (i : ι) :
    b.repr (Algebra.TensorProduct.rid κ κ A (Algebra.TensorProduct.map (AlgHom.id κ A) ψ z)) i =
      ψ (equivFinsuppOfBasisLeft b z i) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a c =>
    simp [Algebra.TensorProduct.map_tmul, map_smul]
    ring
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

end Co

section Dom
variable {κ A B : Type} [Field κ] [IsAlgClosed κ] [CommRing A] [IsDomain A] [Algebra κ A]
  [CommRing B] [IsDomain B] [Algebra κ B]

theorem isDomain_fg [Algebra.FiniteType κ B] : IsDomain (A ⊗[κ] B) := by
  have : Nontrivial (A ⊗[κ] B) := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain
    κ A B (algebraMap κ A).injective (algebraMap κ B).injective
  have : NoZeroDivisors (A ⊗[κ] B) := by
    constructor
    intro x y hxy
    by_contra h
    push Not at h
    classical
    let b := Module.Free.chooseBasis κ A
    have hx : equivFinsuppOfBasisLeft b x ≠ 0 := by simpa using h.1
    have hy : equivFinsuppOfBasisLeft b y ≠ 0 := by simpa using h.2
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hx
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hy
    obtain ⟨φ, hφ⟩ := exists_point (κ := κ) _ (mul_ne_zero hi hj)
    rw [map_mul] at hφ
    let Φ : A ⊗[κ] B →ₐ[κ] A :=
      (Algebra.TensorProduct.rid κ κ A).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id κ A) φ)
    have hΦ : ∀ z k, b.repr (Φ z) k = φ (equivFinsuppOfBasisLeft b z k) := fun z k => coord_rid b φ z k
    have h1 : Φ x ≠ 0 := fun h0 => by
      have := hΦ x i; rw [h0] at this; simp at this; exact left_ne_zero_of_mul hφ this.symm
    have h2 : Φ y ≠ 0 := fun h0 => by
      have := hΦ y j; rw [h0] at this; simp at this; exact right_ne_zero_of_mul hφ this.symm
    have := mul_ne_zero h1 h2
    rw [← map_mul, hxy, map_zero] at this
    exact this rfl
  exact NoZeroDivisors.to_isDomain _

end Dom

end PadicSections.G.FiniteTypeTensorDomain
