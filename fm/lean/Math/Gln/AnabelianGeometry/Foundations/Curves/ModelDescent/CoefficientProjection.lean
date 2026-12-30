import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part18

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace LinearProjectionToBase

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]

theorem pj (C : Cv k Ω) (F₁ : Subfield C.F) (hF : IsFormOver₂ C (algebraMap K k).fieldRange F₁) {n : ℕ}
    (c : Fin n → k) (f : Fin n → C.F) (hf : ∀ i, f i ∈ F₁) (h0 : ∑ i, c i • f i = 0)
    (π : k →ₗ[K] K) : ∑ i, (algebraMap K k (π (c i))) • f i = 0 := by
  letI : Algebra K C.F := ((algebraMap k C.F).comp (algebraMap K k)).toAlgebra
  have hsm : ∀ (a : K) (x : C.F), a • x = (algebraMap K k a) • x := fun a x => by
    rw [Algebra.smul_def, Algebra.smul_def (R := k)]
    rfl
  have hK1 : ∀ a : K, algebraMap k C.F (algebraMap K k a) ∈ F₁ := fun a =>
    hF.1 ⟨algebraMap K k a, ⟨a, rfl⟩, rfl⟩
  let F₁K : Submodule K C.F :=
    { carrier := F₁
      add_mem' := fun ha hb => F₁.add_mem ha hb
      zero_mem' := F₁.zero_mem
      smul_mem' := fun a x hx => by
        show a • x ∈ F₁
        rw [hsm, Algebra.smul_def]
        exact F₁.mul_mem (hK1 a) hx }
  let S : Submodule K C.F := Submodule.span K (Set.range f)
  have hSF : S ≤ F₁K := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hf i)
  haveI : FiniteDimensional K S := FiniteDimensional.span_of_finite K (Set.finite_range f)
  let b := Module.finBasis K S
  let r := Module.finrank K S
  let e : Fin r → C.F := fun l => (b l : C.F)
  have heF : ∀ l, e l ∈ F₁ := fun l => hSF (b l).2
  have heK : LinearIndependent K e := b.linearIndependent.map' S.subtype (by simp)
  have heΩ : LinearIndependent Ω e := hF.2.2.1 r e heF fun d hd hsum l => by
    choose d' hd' using hd
    have : ∑ l, d' l • e l = 0 := by
      rw [← hsum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hsm, hd']
    have h2 := Fintype.linearIndependent_iff.1 heK d' this l
    rw [← hd' l, h2, map_zero]
  let fi : Fin n → S := fun i => ⟨f i, Submodule.subset_span ⟨i, rfl⟩⟩
  let a : Fin n → Fin r → K := fun i l => b.repr (fi i) l
  have hfa : ∀ i, f i = ∑ l, (algebraMap K k (a i l)) • e l := fun i => by
    have := congrArg Subtype.val (b.sum_repr (fi i))
    show (fi i : C.F) = _
    rw [← this]
    simp only [Submodule.coe_sum, Submodule.coe_smul, e, a]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hsm]
  have hexp : ∀ w : Fin n → k, ∑ i, w i • f i = ∑ l, (∑ i, w i * algebraMap K k (a i l)) • e l := by
    intro w
    simp_rw [hfa, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
  have hcoef : ∀ l, ∑ i, c i * algebraMap K k (a i l) = 0 := by
    intro l
    rw [hexp] at h0
    have h1 : ∑ l, (algebraMap k Ω (∑ i, c i * algebraMap K k (a i l))) • e l = 0 := by
      rw [← h0]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [algebraMap_smul]
    have := Fintype.linearIndependent_iff.1 heΩ _ h1 l
    exact (algebraMap k Ω).injective (by rw [this, map_zero])
  rw [hexp]
  refine Finset.sum_eq_zero fun l _ => ?_
  have h3 : ∑ i, algebraMap K k (π (c i)) * algebraMap K k (a i l) =
      algebraMap K k (π (∑ i, c i * algebraMap K k (a i l))) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hh : c i * algebraMap K k (a i l) = a i l • c i := by rw [Algebra.smul_def, mul_comm]
    rw [hh, π.map_smul, smul_eq_mul, map_mul, mul_comm]
  rw [h3, hcoef, map_zero, map_zero, zero_smul]

end LinearProjectionToBase

end PadicSections.G.Mv
