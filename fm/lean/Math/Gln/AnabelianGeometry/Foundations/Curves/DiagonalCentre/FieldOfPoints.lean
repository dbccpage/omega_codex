import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalCentre.KummerFunctionNumerator

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem isSeparable_of_intermediateField_le (E F : IntermediateField K Ω) (h : F ≤ E) (a : Ω) (ha : IsSeparable F a) :
    IsSeparable E a := by
  have hq : Polynomial.aeval a ((minpoly F a).map (IntermediateField.inclusion h).toRingHom) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have : (algebraMap E Ω).comp (IntermediateField.inclusion h).toRingHom = algebraMap F Ω := by
      ext x; rfl
    rw [this, ← Polynomial.aeval_def, minpoly.aeval]
  exact Polynomial.Separable.of_dvd (Polynomial.Separable.map ha) (minpoly.dvd E a hq)

theorem sep_sup (E L S : IntermediateField K Ω) (hL : L ≤ E) (hS : ∀ a ∈ S, IsSeparable E a) :
    ∀ z ∈ L ⊔ S, IsSeparable E z := by
  have hle : L ⊔ S ≤ (separableClosure E Ω).restrictScalars K := by
    refine sup_le (fun c hc => ?_) (fun a ha => ?_)
    · rw [IntermediateField.mem_restrictScalars]
      exact (separableClosure E Ω).algebraMap_mem ⟨c, hL hc⟩
    · rw [IntermediateField.mem_restrictScalars]
      exact mem_separableClosure_iff.2 (hS a ha)
  intro z hz
  have := hle hz
  rw [IntermediateField.mem_restrictScalars] at this
  exact mem_separableClosure_iff.1 this

theorem pointField_sup_le_pointField_pointField (C : Cv K Ω) (L0 : IntermediateField K Ω) (P₁ P₂ : C.CurvePlace₂) :
    C.ptF L0 P₁ ⊔ C.ptF L0 P₂ ≤ C.ptF (C.ptF L0 P₂) P₁ := by
  have hL : L0 ≤ C.ptF L0 P₂ := fun c hc => IntermediateField.subset_adjoin K _ (Or.inl hc)
  refine sup_le ?_ (fun c hc => IntermediateField.subset_adjoin K _ (Or.inl hc))
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro a (ha | ⟨f, hf, hfP, rfl⟩)
  · exact IntermediateField.subset_adjoin K _ (Or.inl (hL ha))
  · exact IntermediateField.subset_adjoin K _ (Or.inr ⟨f, FL_le_FL_of_le C hL hf, hfP, rfl⟩)

theorem fl_add_le_of_mem_lattice {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (A y : T.M) (hy : y ∈ T.Λ) : T.fl (A + y) ≤ T.fl A := by
  have e : A + y = A - (-y) := by abel
  rw [e]
  refine (hT.o5d A (-y)).trans (sup_le le_rfl ?_)
  rw [hT.o5c _ (T.Λ.neg_mem hy)]; exact bot_le

theorem fl_add_le_sup {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (A B : T.M) : T.fl (A + B) ≤ T.fl A ⊔ T.fl B := by
  have e : A + B = A - (0 - B) := by abel
  rw [e]
  refine (hT.o5d A (0 - B)).trans (sup_le_sup le_rfl ?_)
  refine (hT.o5d 0 B).trans (sup_le ?_ le_rfl)
  rw [hT.o5c _ T.Λ.zero_mem]; exact bot_le

end PadicSections.G
