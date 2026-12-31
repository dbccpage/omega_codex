import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushingCusps.TowerHypothesisStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.FrobeniusConjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.GaloisOverBase

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def InnerConjContinuousMulEquiv (g : G) : G ≃ₜ* G :=
  { MulAut.conj g with
    continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
    continuous_invFun := by
      show Continuous fun x => g⁻¹ * x * g
      exact (continuous_const.mul continuous_id).mul continuous_const }

theorem innerConjContinuousMulEquiv_apply (g x : G) : InnerConjContinuousMulEquiv g x = g * x * g⁻¹ := rfl

theorem innerConjContinuousMulEquiv_symm_apply (g x : G) : (InnerConjContinuousMulEquiv g).symm x = g⁻¹ * x * g := rfl
end

def TowerInclusionOfSubset {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    {S S' : Set (HPlace k L)} (h : S ⊆ S') (y : twT k L A l S) : twT k L A l S' :=
  IntermediateField.inclusion (proLTower_mono_places k L A l S S' h) y

@[simp] theorem towerInclusionOfSubset_val {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] {l : ℕ} {S S' : Set (HPlace k L)} (h : S ⊆ S') (y : twT k L A l S) :
    ((TowerInclusionOfSubset h y : twT k L A l S') : A) = (y : A) :=
  IntermediateField.coe_inclusion _ y

section
variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ} {S : Set (HPlace k L)}

def IsLiftToGenericTower (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S)) (si : A ≃+* A)
    (h : twT k L A l S ≃+* twT k L A l S)
    (τ : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S)) : Prop :=
  (∀ y, τ (io y) = io (h y)) ∧
    ∀ b : A, τ (algebraMap F _ (algebraMap A F b)) = algebraMap F _ (algebraMap A F (si b))

theorem isLiftToGenericTower_trans {io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S)}
    {si si' : A ≃+* A} {h h' : twT k L A l S ≃+* twT k L A l S}
    {τ τ' : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S)}
    (H : IsLiftToGenericTower io si h τ) (H' : IsLiftToGenericTower io si' h' τ') :
    IsLiftToGenericTower io (si'.trans si) (h'.trans h) (τ'.trans τ) :=
  ⟨fun y => by simp [H.1, H'.1], fun b => by simp [H.2, H'.2]⟩

theorem isLiftToGenericTower_symm {io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S)}
    {si : A ≃+* A} {h : twT k L A l S ≃+* twT k L A l S}
    {τ : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S)}
    (H : IsLiftToGenericTower io si h τ) : IsLiftToGenericTower io si.symm h.symm τ.symm := by
  refine ⟨fun y => ?_, fun b => ?_⟩
  · rw [RingEquiv.symm_apply_eq, H.1, RingEquiv.apply_symm_apply]
  · rw [RingEquiv.symm_apply_eq, H.2, RingEquiv.apply_symm_apply]

theorem isLiftToGenericTower_conj {io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S)}
    {si : A ≃+* A} {h : twT k L A l S ≃+* twT k L A l S}
    {τ : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S)}
    (H : IsLiftToGenericTower io si h τ) (γ γ' : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)) (hγ : twIsConj τ γ γ')
    (y y₂ : twT k L A l S) (hy : γ (io (h.symm y)) = io y₂) : γ' (io y) = io (h y₂) := by
  rw [hγ]
  have : τ.symm (io y) = io (h.symm y) := by
    rw [RingEquiv.symm_apply_eq, H.1, RingEquiv.apply_symm_apply]
  rw [this, hy, H.1]

end


section
variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ} {S : Set (HPlace k L)}

theorem reduction_apply_on_lower_tower {O : ValuationSubring A} [Algebra (IsLocalRing.ResidueField O) L]
    {G : GoodRed A O F L} {z : HPlace k L} {io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S)}
    (R : TowerReduction k L A F AA O G l S z (ConstantAndGenericPlaces k L A F S) io) (γ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))
    (y y₁ : twT k L A l S) (h : γ (io y) = io y₁) :
    R.red γ (TowerInclusionOfSubset (Set.subset_insert z S) y) =
      TowerInclusionOfSubset (Set.subset_insert z S) y₁ := by
  obtain ⟨hb, hr⟩ := R.reduction_towerEmbedding y
  obtain ⟨hb₁, hr₁⟩ := R.reduction_towerEmbedding y₁
  obtain ⟨h₂, e₂⟩ := R.red_r γ ⟨io y, hb⟩
  have e₃ : R.r ⟨io y, hb⟩ = TowerInclusionOfSubset (Set.subset_insert z S) y :=
    Subtype.ext (by rw [hr, towerInclusionOfSubset_val])
  have e₄ : R.r ⟨γ (io y), h₂⟩ = TowerInclusionOfSubset (Set.subset_insert z S) y₁ := by
    have : (⟨γ (io y), h₂⟩ : R.B) = ⟨io y₁, hb₁⟩ := Subtype.ext h
    rw [this]
    exact Subtype.ext (by rw [hr₁, towerInclusionOfSubset_val])
  rw [← e₃, ← e₂, e₄]

end

end G
end PadicSections
