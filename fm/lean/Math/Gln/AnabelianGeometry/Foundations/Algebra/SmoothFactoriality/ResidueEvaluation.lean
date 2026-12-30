import Mathlib

noncomputable section
open Classical

namespace PadicSections.G.FunctionFieldLanglands.QuotientEvaluationMap

theorem quot_surj (k A : Type) [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (m : Ideal A) [m.IsMaximal] :
    ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ m := by
  intro a
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  haveI : Algebra.FiniteType k (A ⧸ m) := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  haveI : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  have hb := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := A ⧸ m)
  obtain ⟨c, hc⟩ := hb.2 (Ideal.Quotient.mk m a)
  refine ⟨c, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hc, Ideal.Quotient.mk_algebraMap, sub_self]

theorem exists_ev (k A : Type) [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (m : Ideal A) [m.IsMaximal] :
    ∃ ev : Localization.AtPrime m →ₐ[k] k, ∀ t, ev t ≠ 0 ↔ IsUnit t := by
  let T := Localization.AtPrime m
  let RT := IsLocalRing.ResidueField T
  have hsurj : Function.Surjective (algebraMap k RT) := by
    intro r
    obtain ⟨t, rfl⟩ := IsLocalRing.residue_surjective r
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq m.primeCompl t
    obtain ⟨ca, hca⟩ := quot_surj k A m a
    obtain ⟨cs, hcs⟩ := quot_surj k A m (s : A)
    have hmax : ∀ y : A, y ∈ m → algebraMap A T y ∈ IsLocalRing.maximalIdeal T := by
      intro y hy
      rw [← Ideal.mem_comap, ← Ideal.under_def,
        IsLocalization.AtPrime.under_maximalIdeal T m]
      exact hy
    have hres : ∀ y : A, ∀ c : k, y - algebraMap k A c ∈ m →
        IsLocalRing.residue T (algebraMap A T y) = algebraMap k RT c := by
      intro y c hy
      rw [← sub_eq_zero, IsScalarTower.algebraMap_apply k T RT,
        show (algebraMap T RT) = IsLocalRing.residue T from rfl, ← map_sub,
        IsScalarTower.algebraMap_apply k A T, ← map_sub, IsLocalRing.residue_eq_zero_iff]
      exact hmax _ hy
    have hs : cs ≠ 0 := by
      intro h0
      rw [h0, map_zero, sub_zero] at hcs
      exact s.2 hcs
    refine ⟨ca * cs⁻¹, ?_⟩
    have e1 : IsLocalization.mk' T a s * algebraMap A T s = algebraMap A T a :=
      IsLocalization.mk'_spec T a s
    have e2 := congrArg (IsLocalRing.residue T) e1
    rw [map_mul, hres a ca hca, hres (s : A) cs hcs] at e2
    rw [map_mul, map_inv₀, ← e2, mul_assoc, mul_inv_cancel₀ ((map_ne_zero (algebraMap k RT)).2 hs),
      mul_one]
  have hbij : Function.Bijective (algebraMap k RT) := ⟨(algebraMap k RT).injective, hsurj⟩
  let ψ : k ≃ₐ[k] RT := AlgEquiv.ofBijective (Algebra.ofId k RT) hbij
  let resA : T →ₐ[k] RT := IsScalarTower.toAlgHom k T RT
  refine ⟨ψ.symm.toAlgHom.comp resA, fun t => ?_⟩
  have : (ψ.symm.toAlgHom.comp resA) t = 0 ↔ IsLocalRing.residue T t = 0 := by
    simp only [AlgHom.comp_apply]
    constructor
    · intro h
      have h2 := congrArg ψ h
      rw [map_zero] at h2
      have h3 : ψ (ψ.symm (resA t)) = resA t := ψ.apply_symm_apply _
      rw [show (ψ.symm.toAlgHom (resA t) : k) = ψ.symm (resA t) from rfl] at h2
      rw [h3] at h2
      exact h2
    · intro h
      show ψ.symm (resA t) = 0
      rw [show resA t = IsLocalRing.residue T t from rfl, h, map_zero]
  rw [ne_eq, this, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    not_not]

end PadicSections.G.FunctionFieldLanglands.QuotientEvaluationMap
