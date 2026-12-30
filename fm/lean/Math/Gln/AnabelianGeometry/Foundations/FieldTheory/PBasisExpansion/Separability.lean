import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.PBasisExpansion.Reduction
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.Separability

noncomputable section

open Classical

namespace PadicSections.G.FieldOfSumSeparable

open PadicSections.G.ThetaVarieties PadicSections.G.Mv IntermediateField

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem fieldOfDefinition_le_of_sub_mem {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {A B : T.M} (hAB : A - B ∈ T.Λ) :
    T.fl A ≤ T.fl B := by
  have e : A = B - (B - A) := by abel
  have hBA : B - A ∈ T.Λ := by
    have := T.Λ.neg_mem hAB
    rwa [neg_sub] at this
  rw [e]
  refine (hT.o5d _ _).trans ?_
  rw [hT.o5c _ hBA, sup_bot_eq]

theorem fieldOfDefinition_add_le_sup {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (X Y : T.M) :
    T.fl (X + Y) ≤ T.fl X ⊔ T.fl Y := by
  have e : X + Y = X - -Y := by abel
  have e' : -Y = 0 - Y := by abel
  rw [e]
  refine (hT.o5d _ _).trans (sup_le_sup_left ?_ _)
  rw [e']
  refine (hT.o5d _ _).trans ?_
  rw [hT.o5c _ T.Λ.zero_mem, bot_sup_eq]

theorem sep_holds : PadicSections.G.PBasisExpansionReduction.Sep := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm h T hT C₁ C₂ S hS x c hc
  obtain ⟨-, -, hM1, hM2, hm, -, -, -⟩ := hS
  set L := k0 K k Ω
  set y₁ : T.M := Quotient.out (S.π₁ S.P₁)
  set y₂ : T.M := Quotient.out (S.π₂ S.P₂)
  have e1 : S.π₁ S.P₁ = ZarhinThetaJacobians.cl T y₁ := (QuotientAddGroup.out_eq' _).symm
  have e2 : S.π₂ S.P₂ = ZarhinThetaJacobians.cl T y₂ := (QuotientAddGroup.out_eq' _).symm
  have hf1 : T.fl y₁ ≤ C₁.ptF L S.P₁ := (hM1 S.P₁ y₁ e1).1
  have hf2 : T.fl y₂ ≤ C₂.ptF L S.P₂ := (hM2 S.P₂ y₂ e2).1
  have hmk : ZarhinThetaJacobians.cl T (y₁ + y₂) = ZarhinThetaJacobians.cl T (S.m • S.rep x) := by
    have hx : S.m • x.1 = ZarhinThetaJacobians.cl T y₁ + ZarhinThetaJacobians.cl T y₂ := x.2.trans (by rw [← e1, ← e2])
    show (QuotientAddGroup.mk (y₁ + y₂) : ZarhinThetaJacobians.ThetaQuotientGroup T) = QuotientAddGroup.mk (S.m • S.rep x)
    rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_nsmul]
    have hr : ZarhinThetaJacobians.cl T (S.rep x) = x.1 := QuotientAddGroup.out_eq' _
    show ZarhinThetaJacobians.cl T y₁ + ZarhinThetaJacobians.cl T y₂ = S.m • ZarhinThetaJacobians.cl T (S.rep x)
    rw [hr]
    exact hx.symm
  have hΛ : S.m • S.rep x - (y₁ + y₂) ∈ T.Λ := by
    have := (QuotientAddGroup.eq).mp hmk
    rwa [neg_add_eq_sub] at this
  have hflm : T.fl (S.m • S.rep x) ≤ S.E₀ L :=
    (fieldOfDefinition_le_of_sub_mem hT hΛ).trans ((fieldOfDefinition_add_le_sup hT _ _).trans (sup_le_sup hf1 hf2))
  have key : S.E L x ≤ (separableClosure (S.E₀ L) Ω).restrictScalars K := by
    show S.E₀ L ⊔ T.fl (S.rep x) ≤ _
    refine sup_le (fun y hy => ?_) (fun y hy => ?_)
    · rw [mem_restrictScalars]
      exact (separableClosure (S.E₀ L) Ω).algebraMap_mem ⟨y, hy⟩
    · rw [mem_restrictScalars, mem_separableClosure_iff]
      exact PadicSections.G.ThetaVarieties.ThetaProductSeparability.sep_mono hflm (hT.o12 S.m hm (S.rep x) y hy)
  have := key hc
  rw [mem_restrictScalars, mem_separableClosure_iff] at this
  exact this

end PadicSections.G.FieldOfSumSeparable
