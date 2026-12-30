import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.OrdinaryCharacters.OneModelReduction
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.Curves.Models.DivisorStatements

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem pow_mul_mem_differentials_sub_smul {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Δ : CoordinateDerivation₂ C)
    (p : ℕ) (F : C.F) (E Z : C.Dv) (hF : B.IsDivOf Ω C.F F E) (h : C.F) (hh : h ∈ Δ.FormsWithBoundedPoles Z) :
    F ^ p * h ∈ Δ.FormsWithBoundedPoles (Z - p • E) := by
  unfold CoordinateDerivation₂.FormsWithBoundedPoles at hh ⊢
  rw [PadicSections.G.RiemannRochSpaceTransport.mem_riemannRochSpace_iff_inL] at hh ⊢
  intro V t ht
  have h1 := hh V t ht
  have h0 := B.Voc_unif_ne_zero V ht
  rw [map_mul, map_pow, hF V t ht]
  have e1 : -((Δ.K₀ + (Z - p • E)) V) = (p : ℤ) * E V + -((Δ.K₀ + Z) V) := by
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul]
    ring
  rw [e1, zpow_add₀ h0, ← zpow_natCast, ← zpow_mul, mul_comm (E V : ℤ) (p : ℤ)]
  gcongr

theorem cartier_injOn_of_sub_nsmul {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Δ : CoordinateDerivation₂ C)
    (p : ℕ) (hmul : ∀ f h : C.F, Δ.CartierOperator p (f ^ p * h) = f * Δ.CartierOperator p h)
    (F : C.F) (hF0 : F ≠ 0) (E Z : C.Dv) (hF : B.IsDivOf Ω C.F F E)
    (hI : Set.InjOn (Δ.CartierOperator p) (Δ.FormsWithBoundedPoles (Z - p • E) : Set C.F)) : Set.InjOn (Δ.CartierOperator p) (Δ.FormsWithBoundedPoles Z : Set C.F) := by
  intro h₁ hh₁ h₂ hh₂ he
  have m1 := pow_mul_mem_differentials_sub_smul Δ p F E Z hF h₁ hh₁
  have m2 := pow_mul_mem_differentials_sub_smul Δ p F E Z hF h₂ hh₂
  have := hI m1 m2 (by rw [hmul, hmul, he])
  exact mul_left_cancel₀ (pow_ne_zero p hF0) this

end PadicSections.G.Mv

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem md_map_add₂ {k Ω Fk : Type} [Field k] [Field Ω] [Algebra k Ω] [Field Fk] [Algebra k Fk]
    (M : CurveModelData k Ω Fk) (D D' : B.HDiv k Fk) : M.md (D + D') = M.md D + M.md D' := by
  unfold CurveModelData.md; exact Finsupp.mapDomain_add

theorem cartier_injOn_of_class_eq (hB1 : B1) (p : ℕ) (hp : p.Prime) {k Ω Fk : Type} [Field k] [Field Ω] [Algebra k Ω]
    (hU : IsUniversalDomain p k k Ω) [Field Fk] [Algebra k Fk] (M : CurveModelData k Ω Fk) (hM : M.ok) (Δ : CoordinateDerivation₂ M.C)
    (hmul : ∀ f h : M.C.F, Δ.CartierOperator p (f ^ p * h) = f * Δ.CartierOperator p h) (D D' : B.HDiv k Fk)
    (hcl : (QuotientAddGroup.mk D : B.Pic k Fk) = QuotientAddGroup.mk D')
    (hI : Set.InjOn (Δ.CartierOperator p) (Δ.FormsWithBoundedPoles (p • M.md D) : Set M.C.F)) :
    Set.InjOn (Δ.CartierOperator p) (Δ.FormsWithBoundedPoles (p • M.md D') : Set M.C.F) := by
  obtain ⟨f, hf0, hf⟩ := QuotientAddGroup.eq.mp hcl
  have hF := (hB1 p k Ω hp hU Fk M hM f _ hf0).mp hf
  have hF0 : M.j f ≠ 0 := (map_ne_zero (M.j)).mpr hf0
  refine cartier_injOn_of_sub_nsmul Δ p hmul (M.j f) hF0 _ _ hF ?_
  have hE : M.md D + M.md (-D + D') = M.md D' := by rw [← md_map_add₂, add_neg_cancel_left]
  have e : p • M.md D' - p • M.md (-D + D') = p • M.md D := by
    rw [← hE, smul_add, add_sub_cancel_right]
  rw [e]; exact hI

end PadicSections.G.Mv
