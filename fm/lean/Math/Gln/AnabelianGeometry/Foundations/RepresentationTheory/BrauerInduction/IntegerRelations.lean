import Mathlib

namespace PadicSections
namespace G
namespace GreenBrauerCharacters
namespace DescInt

theorem rat_int (q : ℚ) (h : IsIntegral ℤ (q : ℂ)) : ∃ y : ℤ, (y : ℚ) = q := by
  have hinj : Function.Injective ((algebraMap ℚ ℂ).toIntAlgHom) := (algebraMap ℚ ℂ).injective
  have h' : IsIntegral ℤ q := (isIntegral_algHom_iff _ hinj).mp (by simpa using h)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h'
  exact ⟨y, by simpa using hy⟩

theorem split (n : ℕ) (a : Fin n → ℂ) (ha : ∀ i, IsIntegral ℤ (a i)) :
    ∃ c : Fin n → ℤ, ∀ (N : Fin n → ℤ) (m : ℤ), (m : ℂ) = ∑ i, (N i : ℂ) * a i →
      m = ∑ i, N i * c i := by
  classical
  set S : Set ℂ := insert 1 (Set.range a) with hS
  set Mx : Submodule ℤ ℂ := Submodule.span ℤ S with hMx
  have hfin : Module.Finite ℤ Mx :=
    Module.Finite.span_of_finite ℤ ((Set.finite_range a).insert 1)
  have hle : Mx ≤ Subalgebra.toSubmodule (integralClosure ℤ ℂ) := by
    rw [hMx, Submodule.span_le]
    intro x hx
    rcases hx with rfl | ⟨i, rfl⟩
    · exact (mem_integralClosure_iff ℤ ℂ).mpr isIntegral_one
    · exact (mem_integralClosure_iff ℤ ℂ).mpr (ha i)
  have hint : ∀ x ∈ Mx, IsIntegral ℤ x := fun x hx => (mem_integralClosure_iff ℤ ℂ).mp (hle hx)
  let o : Mx := ⟨1, Submodule.subset_span (Set.mem_insert 1 _)⟩
  let P : Submodule ℤ Mx := Submodule.span ℤ {o}
  have htf : Module.IsTorsionFree ℤ (Mx ⧸ P) := by
    refine Module.IsTorsionFree.of_smul_eq_zero ?_
    intro k q hkq
    induction q using Submodule.Quotient.induction_on with
    | H m =>
      by_cases hk : k = 0
      · exact Or.inl hk
      right
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hkq
      rw [Submodule.Quotient.mk_eq_zero]
      obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp hkq
      have hc : (z : ℂ) = (k : ℂ) * (m : ℂ) := by
        have := congrArg Subtype.val hz
        simpa [o, zsmul_eq_mul] using this
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hmq : (m : ℂ) = (((z : ℚ) / k : ℚ) : ℂ) := by
        push_cast
        rw [hc]
        field_simp
      obtain ⟨y, hy⟩ := rat_int _ (by rw [← hmq]; exact hint _ m.2)
      refine Submodule.mem_span_singleton.mpr ⟨y, ?_⟩
      apply Subtype.ext
      show ((y • o : Mx) : ℂ) = m
      rw [hmq, ← hy]
      simp [o]
  obtain ⟨s, hs⟩ := Module.projective_lifting_property P.mkQ (LinearMap.id) (Submodule.mkQ_surjective P)
  let h : Mx →ₗ[ℤ] Mx := LinearMap.id - s ∘ₗ P.mkQ
  have hsq : ∀ x, P.mkQ (s x) = x := fun x => by
    simpa using congrArg (fun f => f x) hs
  have hmem : ∀ m, h m ∈ P := by
    intro m
    rw [← Submodule.Quotient.mk_eq_zero]
    have := hsq (P.mkQ m)
    simp only [Submodule.mkQ_apply] at this
    simp [h, Submodule.Quotient.mk_sub, this]
  have ho : h o = o := by
    have h0 : P.mkQ o = 0 := by
      simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_span_singleton_self o
    simp [h, h0]
  let ai : Fin n → Mx := fun i => ⟨a i, Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩
  choose c hc using fun i => Submodule.mem_span_singleton.mp (hmem (ai i))
  refine ⟨c, fun N m hm => ?_⟩
  have hM : (m • o : Mx) = ∑ i, N i • ai i := by
    apply Subtype.ext
    simp [o, ai, hm, zsmul_eq_mul]
  have hM2 := congrArg h hM
  rw [map_zsmul, ho, map_sum] at hM2
  simp only [map_zsmul, ← hc, smul_smul] at hM2
  rw [← Finset.sum_smul] at hM2
  have := congrArg Subtype.val hM2
  simp [o, zsmul_eq_mul] at this
  exact_mod_cast this

end DescInt
end GreenBrauerCharacters
end G
end PadicSections
