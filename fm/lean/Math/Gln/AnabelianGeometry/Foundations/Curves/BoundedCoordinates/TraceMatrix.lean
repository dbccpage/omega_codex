import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.Idempotent

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Classical

variable {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]

theorem GrdNineCCutTDet_den (z : L) {n : ℕ} (c : Fin n → IntermediateField.adjoin k₁ {z}) :
    ∃ D : Polynomial k₁, Polynomial.aeval z D ≠ 0 ∧
      ∀ i, ∃ P : Polynomial k₁, Polynomial.aeval z D * (c i : L) = Polynomial.aeval z P := by
  have hrep : ∀ i, ∃ r s : Polynomial k₁, Polynomial.aeval z s ≠ 0 ∧
      (c i : L) * Polynomial.aeval z s = Polynomial.aeval z r := by
    intro i
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k₁ (c i : L)).1 (c i).2
    by_cases hs : Polynomial.aeval z s = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [hrs, hs, div_zero]; simp
    · exact ⟨r, s, hs, by rw [hrs, div_mul_cancel₀ _ hs]⟩
  choose r s hs hrs using hrep
  refine ⟨∏ i, s i, ?_, fun i => ⟨r i * ∏ j ∈ Finset.univ.erase i, s j, ?_⟩⟩
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => hs i
  · rw [map_prod, map_mul, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← hrs i]
    ring

theorem GrdNineCCutTDet_int (z x : L) (m : ℕ) (s : Fin m → Polynomial k₁)
    (h : x ^ m + ∑ i, Polynomial.aeval z (s i) * x ^ (i : ℕ) = 0) : x ∈ adjoinIntegralClosure (k₁ := k₁) z := by
  let R := Algebra.adjoin k₁ {z}
  have hsR : ∀ i, Polynomial.aeval z (s i) ∈ R := fun i => by
    have h2 : Polynomial.aeval z (s i) ∈ (Polynomial.aeval z : Polynomial k₁ →ₐ[k₁] L).range := ⟨s i, rfl⟩
    rw [← Algebra.adjoin_singleton_eq_range_aeval] at h2
    exact h2
  let f : Polynomial R := Polynomial.X ^ m + ∑ i : Fin m, Polynomial.C ⟨_, hsR i⟩ * Polynomial.X ^ (i : ℕ)
  have hf : f.Monic := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
  refine ⟨f, hf, ?_⟩
  simp only [f, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C]
  exact h

end G
end PadicSections

namespace PadicSections
namespace G

open PadicSections.B Classical

theorem GrdNineCCutTDet_main {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L] (z : L)
    [Algebra.IsSeparable (IntermediateField.adjoin k₁ {z}) L]
    [Module.Finite (IntermediateField.adjoin k₁ {z}) L] (d : ℕ) (e : Fin d → L)
    (hspan : ∀ x ∈ adjoinIntegralClosure (k₁ := k₁) z, ∃ P : Fin d → Polynomial k₁, x = ∑ j, Polynomial.aeval z (P j) * e j)
    (hind : ∀ P : Fin d → Polynomial k₁, ∑ j, Polynomial.aeval z (P j) * e j = 0 → ∀ j, P j = 0) :
    (Matrix.of fun j k => Algebra.trace (IntermediateField.adjoin k₁ {z}) L (e j * e k)).det ≠ 0 := by
  set K := IntermediateField.adjoin k₁ {z}
  have hli : LinearIndependent K e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    obtain ⟨D, hD, hP⟩ := GrdNineCCutTDet_den z g
    choose P hP using hP
    have h0 : ∑ j, Polynomial.aeval z (P j) * e j = 0 := by
      have e1 : ∑ j, Polynomial.aeval z (P j) * e j = Polynomial.aeval z D * ∑ j, g j • e j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hP j, Algebra.smul_def, mul_assoc]
        rfl
      rw [e1, hg, mul_zero]
    have h1 := hP i
    rw [hind P h0 i, map_zero] at h1
    have h2 : (g i : L) = 0 := (mul_eq_zero.1 h1).resolve_left hD
    exact Subtype.ext h2
  have hsp : ⊤ ≤ Submodule.span K (Set.range e) := by
    intro y _
    have hyi : IsIntegral K y := Algebra.IsIntegral.isIntegral y
    set f := minpoly K y with hfdef
    have hfm : f.Monic := minpoly.monic hyi
    set m := f.natDegree
    have hrel : y ^ m + ∑ i : Fin m, ((f.coeff i : K) : L) * y ^ (i : ℕ) = 0 := by
      have e0 := minpoly.aeval K y
      rw [← hfdef, hfm.as_sum] at e0
      rw [Fin.sum_univ_eq_sum_range (fun i => ((f.coeff i : K) : L) * y ^ i) m]
      simpa [Polynomial.aeval_def, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_X_pow] using e0
    obtain ⟨D, hD, hP⟩ := GrdNineCCutTDet_den z (fun i : Fin m => f.coeff i)
    choose P hP using hP
    set Dz := Polynomial.aeval z D
    have hDy : Dz * y ∈ adjoinIntegralClosure (k₁ := k₁) z := by
      apply GrdNineCCutTDet_int z (Dz * y) m (fun i => P i * D ^ (m - 1 - (i : ℕ)))
      have e1 : (Dz * y) ^ m + ∑ i : Fin m, Polynomial.aeval z (P i * D ^ (m - 1 - (i : ℕ))) *
          (Dz * y) ^ (i : ℕ) = Dz ^ m * (y ^ m + ∑ i : Fin m, ((f.coeff i : K) : L) * y ^ (i : ℕ)) := by
        have hterm : ∀ i : Fin m, Polynomial.aeval z (P i * D ^ (m - 1 - (i : ℕ))) * (Dz * y) ^ (i : ℕ) =
            Dz ^ m * (((f.coeff i : K) : L) * y ^ (i : ℕ)) := by
          intro i
          rw [map_mul, map_pow, ← hP i, mul_pow]
          have hi : (i : ℕ) < m := i.2
          have e2 : Dz ^ m = Dz * Dz ^ (m - 1 - (i : ℕ)) * Dz ^ (i : ℕ) := by
            rw [← pow_succ', ← pow_add]; congr 1; omega
          rw [e2]; ring
        rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum]
        ring
      rw [e1, hrel, mul_zero]
    obtain ⟨Q, hQ⟩ := hspan _ hDy
    have hy : y = ∑ j, (⟨Polynomial.aeval z (Q j) / Dz,
        (IntermediateField.mem_adjoin_simple_iff k₁ _).2 ⟨Q j, D, rfl⟩⟩ : K) • e j := by
      have e3 : y = Dz⁻¹ * (Dz * y) := by rw [← mul_assoc, inv_mul_cancel₀ hD, one_mul]
      rw [e3, hQ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def]
      show Dz⁻¹ * (Polynomial.aeval z (Q j) * e j) = (Polynomial.aeval z (Q j) / Dz) * e j
      ring
    rw [hy]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let b := Module.Basis.mk hli hsp
  have hdisc := Algebra.discr_not_zero_of_basis K b
  have hb : ⇑b = e := Module.Basis.coe_mk hli hsp
  rw [hb, Algebra.discr_def] at hdisc
  convert hdisc using 2
  ext i j
  simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply]

end G
end PadicSections
