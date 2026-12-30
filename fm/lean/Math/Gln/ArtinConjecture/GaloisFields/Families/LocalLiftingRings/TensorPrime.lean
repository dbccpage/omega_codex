import Gln.ArtinConjecture.GaloisFields.Families.LocalLiftingRings.PrimitiveElement
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.RingHom.Flat
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinGaloisProofs.PointRingEvaluation
open Polynomial TensorProduct

theorem indep {K : Type} [Field K] (f : K[X]) [Fact (Irreducible f)] (y : ℕ → K)
    (h : ∑ i ∈ Finset.range f.natDegree, AdjoinRoot.of f (y i) * AdjoinRoot.root f ^ i = 0) :
    ∀ i < f.natDegree, y i = 0 := by
  set Q : K[X] := ∑ i ∈ Finset.range f.natDegree, monomial i (y i) with hQdef
  have hQ : AdjoinRoot.mk f Q = 0 := by
    simp only [Q, map_sum, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    exact h
  have hf0 : f ≠ 0 := (Fact.out : Irreducible f).ne_zero
  have hdeg : Q.degree < f.degree := by
    have : Q = ∑ i : Fin f.natDegree, C (y i) * X ^ (i : ℕ) := by
      simp only [Q, ← C_mul_X_pow_eq_monomial]
      exact (Fin.sum_univ_eq_sum_range (fun i => C (y i) * X ^ i) _).symm
    rw [this, degree_eq_natDegree hf0]
    exact degree_sum_fin_lt _
  have hQ0 : Q = 0 := eq_zero_of_dvd_of_degree_lt (AdjoinRoot.mk_eq_zero.1 hQ) hdeg
  intro i hi
  have := congrArg (coeff · i) hQ0
  simp only [Q, finsetSum_coeff, coeff_monomial, coeff_zero, Finset.sum_ite_eq', Finset.mem_range, hi,
    if_true] at this
  exact this

section
variable {A D T : Type} [CommRing A] [CommRing D] [CommRing T] [Algebra A D] [Algebra A T]

theorem tors (π : T) (hflat : ((algebraMap T (Localization.Away π)).comp (algebraMap A T)).Flat) (s : A)
    (hs : Function.Injective (fun d : D => algebraMap A D s * d)) (z : T ⊗[A] D)
    (hz : ((1 : T) ⊗ₜ[A] algebraMap A D s) * z = 0) :
    ∃ m : ℕ, algebraMap T (T ⊗[A] D) (π ^ m) * z = 0 := by
  haveI : Module.Flat A (Localization.Away π) :=
    RingHom.flat_algebraMap_iff.1 (by rw [IsScalarTower.algebraMap_eq A T (Localization.Away π)]; exact hflat)
  set ℓ := AlgebraTensorModule.rTensor A D (Algebra.linearMap T (Localization.Away π)) with hℓ
  let μ : D →ₗ[A] D := LinearMap.mulLeft A (algebraMap A D s)
  have hl := Module.Flat.lTensor_preserves_injective_linearMap (M := Localization.Away π) μ hs
  have key : ∀ w : T ⊗[A] D, LinearMap.lTensor (Localization.Away π) μ (ℓ w) =
      ℓ (((1 : T) ⊗ₜ[A] algebraMap A D s) * w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul t d => simp [ℓ, μ, Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add, map_add]
  have h0 : ℓ z = 0 := hl (by rw [key, hz, map_zero, map_zero])
  obtain ⟨⟨_, m, rfl⟩, hc⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers π) (f := ℓ)
    (by rw [h0, map_zero] : ℓ z = ℓ 0)
  refine ⟨m, ?_⟩
  rw [← Algebra.smul_def]
  simpa [Submonoid.smul_def] using hc

theorem tens [IsDomain T] (π : T) (hflat : ((algebraMap T (Localization.Away π)).comp (algebraMap A T)).Flat)
    (hT : Function.Injective (algebraMap A T)) (θ : D) (Φ : A[X]) (s : A)
    (hs : Function.Injective (fun d : D => algebraMap A D s * d))
    (hsp : ∀ d : D, ∃ c : ℕ → A, algebraMap A D s * d =
      ∑ i ∈ Finset.range Φ.natDegree, algebraMap A D (c i) * θ ^ i)
    (hψ : ∀ (M : Type) [Field M] (κ : A →+* M), Function.Injective κ → ∀ r : M, Φ.eval₂ κ r = 0 →
      ∃ ψ : D →+* M, ψ.comp (algebraMap A D) = κ ∧ ψ θ = r)
    (hmon : Φ.Monic) (hirr : Irreducible (Φ.map ((algebraMap T (FractionRing T)).comp (algebraMap A T)))) :
    ∃ P : Ideal (T ⊗[A] D), P.IsPrime ∧ (∀ z ∈ P, ∃ m : ℕ, algebraMap T (T ⊗[A] D) (π ^ m) * z = 0) ∧
      Function.Injective ((Ideal.Quotient.mk P).comp (algebraMap T (T ⊗[A] D))) := by
  set f := Φ.map ((algebraMap T (FractionRing T)).comp (algebraMap A T)) with hf
  haveI : Fact (Irreducible f) := ⟨hirr⟩
  have hnat : f.natDegree = Φ.natDegree := hmon.natDegree_map _
  set g : T →+* AdjoinRoot f := (AdjoinRoot.of f).comp (algebraMap T (FractionRing T)) with hgdef
  have hg : Function.Injective g := (AdjoinRoot.of f).injective.comp (IsFractionRing.injective T _)
  set κ : A →+* AdjoinRoot f := g.comp (algebraMap A T) with hκdef
  have hκ : Function.Injective κ := hg.comp hT
  have hr : Φ.eval₂ κ (AdjoinRoot.root f) = 0 := by
    have := AdjoinRoot.eval₂_root f
    rw [hf, eval₂_map] at this
    exact this
  obtain ⟨ψ, hψA, hψθ⟩ := hψ (AdjoinRoot f) κ hκ _ hr
  letI : Algebra A (AdjoinRoot f) := κ.toAlgebra
  let gA : T →ₐ[A] AdjoinRoot f := { g with commutes' := fun a => rfl }
  let ψA : D →ₐ[A] AdjoinRoot f := { ψ with commutes' := fun a => RingHom.congr_fun hψA a }
  let Ψ := Algebra.TensorProduct.productMap gA ψA
  have hspan : ∀ z : T ⊗[A] D, ∃ b : ℕ → T, ((1 : T) ⊗ₜ[A] algebraMap A D s) * z =
      ∑ i ∈ Finset.range Φ.natDegree, b i ⊗ₜ[A] (θ ^ i) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by rw [mul_zero]; exact (Finset.sum_eq_zero fun i _ => by simp only [Pi.zero_apply, zero_tmul]).symm⟩
    | tmul t d =>
      obtain ⟨c, hc⟩ := hsp d
      refine ⟨fun i => algebraMap A T (c i) * t, ?_⟩
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hc, tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only
      rw [← Algebra.smul_def, ← Algebra.smul_def, smul_tmul]
    | add x y hx hy =>
      obtain ⟨b1, h1⟩ := hx
      obtain ⟨b2, h2⟩ := hy
      refine ⟨b1 + b2, ?_⟩
      rw [mul_add, h1, h2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, add_tmul]
  have hΨt : ∀ t : T, ∀ d : D, Ψ (t ⊗ₜ[A] d) = g t * ψ d := fun t d => by
    simp [Ψ, Algebra.TensorProduct.productMap_apply_tmul, gA, ψA]
  refine ⟨RingHom.ker Ψ, RingHom.ker_isPrime _, ?_, ?_⟩
  · intro z hz
    apply tors π hflat s hs z
    obtain ⟨b, hb⟩ := hspan z
    have hsum : ∑ i ∈ Finset.range f.natDegree,
        AdjoinRoot.of f (algebraMap T (FractionRing T) (b i)) * AdjoinRoot.root f ^ i = 0 := by
      have h1 : Ψ (((1 : T) ⊗ₜ[A] algebraMap A D s) * z) = 0 := by
        rw [map_mul, RingHom.mem_ker.1 hz, mul_zero]
      rw [hb, map_sum] at h1
      rw [hnat, ← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hΨt, map_pow, hψθ]
      rfl
    have hb0 := indep f _ hsum
    rw [hb]
    refine Finset.sum_eq_zero fun i hi => ?_
    have := hb0 i (by rw [hnat]; exact Finset.mem_range.1 hi)
    rw [(injective_iff_map_eq_zero _).1 (IsFractionRing.injective T (FractionRing T)) _ this, zero_tmul]
  · rw [injective_iff_map_eq_zero]
    intro t ht
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker] at ht
    apply hg
    rw [map_zero, ← ht]
    show g t = Ψ (t ⊗ₜ[A] 1)
    rw [hΨt, map_one, mul_one]

end
end ArtinGaloisProofs.PointRingEvaluation
