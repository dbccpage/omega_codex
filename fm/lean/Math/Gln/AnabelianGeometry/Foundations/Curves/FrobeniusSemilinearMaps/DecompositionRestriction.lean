import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.StableSpaceStatements
import Gln.AnabelianGeometry.Foundations.FieldTheory.MonogenicModel.Transcendence

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusDecompositionRestriction

open InverseFrobeniusLinearOrders

variable {k0 Kt : Type} [Field k0] [Field Kt] [Algebra k0 Kt] {y : Kt}

theorem y_mem (C : IntermediateField (RationalBaseField₂ k0 y) Kt) : y ∈ C := by
  have := C.algebraMap_mem (⟨y, IntermediateField.mem_adjoin_simple_self k0 y⟩ : RationalBaseField₂ k0 y)
  simpa using this

theorem mem_of_fix [FiniteDimensional (RationalBaseField₂ k0 y) Kt] [IsGalois (RationalBaseField₂ k0 y) Kt]
    (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (x : Kt)
    (hx : ∀ s : Kt ≃ₐ[RationalBaseField₂ k0 y] Kt, (∀ c ∈ C, s c = c) → s x = x) : x ∈ C := by
  rw [← IsGalois.fixedField_fixingSubgroup C]
  intro s
  exact hx s.1 (fun c hc => (IntermediateField.mem_fixingSubgroup_iff _ _).1 s.2 c hc)

variable {q : ℕ}

def siC (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (D : PsiSemilinearData.Dat Kt q) (hD : AddL.IsFrobeniusDecompositionBy D y) : C →+* C where
  toFun c := ⟨D.si (c : Kt), by rw [hD.1]; exact pow_mem c.2 q⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

theorem coe_restrictedFrobenius (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (D : PsiSemilinearData.Dat Kt q) (hD : AddL.IsFrobeniusDecompositionBy D y) (c : C) :
    ((siC C D hD c : C) : Kt) = D.si (c : Kt) := rfl

theorem dec_coe (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (D : PsiSemilinearData.Dat Kt q) (hD : AddL.IsFrobeniusDecompositionBy D y)
    (b : Fin q → C) :
    (((∑ i, siC C D hD (b i) * (⟨y, y_mem C⟩ : C) ^ (i : ℕ)) : C) : Kt) =
      ∑ i, D.si (b i : Kt) * D.y ^ (i : ℕ) := by
  rw [hD.2]
  push_cast
  rfl

theorem algEquiv_comm_frobenius (D : PsiSemilinearData.Dat Kt q) (hD : AddL.IsFrobeniusDecompositionBy D y) (s : Kt ≃ₐ[RationalBaseField₂ k0 y] Kt) (x : Kt) :
    s (D.si x) = D.si (s x) := by
  rw [hD.1, hD.1, map_pow]

theorem fix_y (s : Kt ≃ₐ[RationalBaseField₂ k0 y] Kt) : s y = y := by
  have := s.commutes (⟨y, IntermediateField.mem_adjoin_simple_self k0 y⟩ : RationalBaseField₂ k0 y)
  simpa using this


variable [NeZero q]

theorem exists_restricted_frobenius_decomposition [FiniteDimensional (RationalBaseField₂ k0 y) Kt] [IsGalois (RationalBaseField₂ k0 y) Kt]
    (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (D : PsiSemilinearData.Dat Kt q) (hD : AddL.IsFrobeniusDecompositionBy D y) :
    ∃ DC : PsiSemilinearData.Dat C q, AddL.IsFrobeniusDecompositionBy DC ⟨y, y_mem C⟩ ∧
      ∀ c : C, ((PsiSemilinearData.psi DC c : C) : Kt) = PsiSemilinearData.psi D (c : Kt) := by
  let f : (Fin q → C) → C := fun b => ∑ i, siC C D hD (b i) * (⟨y, y_mem C⟩ : C) ^ (i : ℕ)
  have hcoe : ∀ b : Fin q → C, ((f b : C) : Kt) = ∑ i, D.si (b i : Kt) * D.y ^ (i : ℕ) :=
    fun b => dec_coe C D hD b
  have hinj : Function.Injective f := by
    intro b1 b2 h
    have h2 : (fun i => (b1 i : Kt)) = (fun i => (b2 i : Kt)) := by
      apply D.dec.1
      show ∑ i, D.si (b1 i : Kt) * D.y ^ (i : ℕ) = ∑ i, D.si (b2 i : Kt) * D.y ^ (i : ℕ)
      rw [← hcoe, ← hcoe, h]
    funext i
    exact Subtype.ext (congrFun h2 i)
  have hsurj : Function.Surjective f := by
    intro c
    obtain ⟨b, hb⟩ := D.dec.2 (c : Kt)
    have hb' : ∑ i, D.si (b i) * D.y ^ (i : ℕ) = (c : Kt) := hb
    have hbC : ∀ i, b i ∈ C := by
      intro i
      apply mem_of_fix C
      intro s hs
      have h1 : (fun i => s (b i)) = b := by
        apply D.dec.1
        show ∑ i, D.si (s (b i)) * D.y ^ (i : ℕ) = ∑ i, D.si (b i) * D.y ^ (i : ℕ)
        have e1 := congrArg s hb'
        rw [hs _ c.2, map_sum] at e1
        simp only [map_mul, map_pow, algEquiv_comm_frobenius D hD s] at e1
        rw [hD.2, fix_y] at e1
        rw [hb', hD.2]
        exact e1
      exact congrFun h1 i
    refine ⟨fun i => ⟨b i, hbC i⟩, Subtype.ext ?_⟩
    rw [hcoe]
    exact hb'
  refine ⟨⟨siC C D hD, ⟨y, y_mem C⟩, ⟨hinj, hsurj⟩⟩, ⟨fun t => ?_, rfl⟩, fun c => ?_⟩
  · apply Subtype.ext
    show D.si (t : Kt) = ((t ^ q : C) : Kt)
    rw [hD.1]
    push_cast
    rfl
  · set bC := (Equiv.ofBijective f ⟨hinj, hsurj⟩).symm c with hbC
    have hfb : f bC = c := Equiv.ofBijective_apply_symm_apply _ _ c
    have hs : (Equiv.ofBijective _ D.dec).symm (c : Kt) = fun i => (bC i : Kt) := by
      rw [Equiv.symm_apply_eq, Equiv.ofBijective_apply, ← hfb]
      exact hcoe bC
    show ((bC ⟨0, Nat.pos_of_ne_zero (NeZero.ne q)⟩ : C) : Kt) =
      (Equiv.ofBijective _ D.dec).symm (c : Kt) ⟨0, Nat.pos_of_ne_zero (NeZero.ne q)⟩
    rw [hs]

end FrobeniusDecompositionRestriction
end G
end PadicSections
