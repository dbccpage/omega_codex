import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChangeOfConstants.Places

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

section
variable {k₀ k₁ F : Type} [Field k₀] [Field k₁] [Field F] [Algebra k₀ F] [Algebra k₁ F]

def placeEquivOfConstantsEquiv (e : k₀ ≃+* k₁) (he : ∀ x, algebraMap k₁ F (e x) = algebraMap k₀ F x) :
    HPlace k₀ F ≃ HPlace k₁ F :=
  ⟨placeMapOfConstantsEquiv e he, placeComapOfConstantsEquiv e he, fun _ => rfl, fun _ => rfl⟩

def divisorEquivOfConstantsEquiv (e : k₀ ≃+* k₁) (he : ∀ x, algebraMap k₁ F (e x) = algebraMap k₀ F x) :
    HDiv k₀ F ≃+ HDiv k₁ F :=
  Finsupp.domCongr (placeEquivOfConstantsEquiv e he)

theorem divisorEquivOfConstantsEquiv_apply (e : k₀ ≃+* k₁) (he : ∀ x, algebraMap k₁ F (e x) = algebraMap k₀ F x)
    (D : HDiv k₀ F) (W : HPlace k₁ F) :
    divisorEquivOfConstantsEquiv e he D W = D (placeComapOfConstantsEquiv e he W) := rfl

theorem constantsEquivPicTorsion_deg (e : k₀ ≃+* k₁) (he : ∀ x, algebraMap k₁ F (e x) = algebraMap k₀ F x)
    (D : HDiv k₀ F) : HDiv.deg (divisorEquivOfConstantsEquiv e he D) = HDiv.deg D := by
  unfold HDiv.deg
  rw [divisorEquivOfConstantsEquiv, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  apply Finsupp.sum_congr
  intro V _
  show _ * ((placeMapOfConstantsEquiv e he V).deg : ℤ) = _
  rw [constantsEquivPlaces_deg]

theorem divisorEquivOfConstantsEquiv_mem_prin_iff (e : k₀ ≃+* k₁) (he : ∀ x, algebraMap k₁ F (e x) = algebraMap k₀ F x)
    (D : HDiv k₀ F) : divisorEquivOfConstantsEquiv e he D ∈ Prin k₁ F ↔ D ∈ Prin k₀ F := by
  constructor
  · rintro ⟨f, hf, hD⟩
    refine ⟨f, hf, fun V t ht => ?_⟩
    have h := hD (placeMapOfConstantsEquiv e he V) t ht
    rw [divisorEquivOfConstantsEquiv_apply] at h
    exact h
  · rintro ⟨f, hf, hD⟩
    refine ⟨f, hf, fun W t ht => ?_⟩
    rw [divisorEquivOfConstantsEquiv_apply]
    exact hD (placeComapOfConstantsEquiv e he W) t ht


theorem constantsEquivPicTorsion_div0 (e : k₀ ≃+* k₁) (he : ∀ x, algebraMap k₁ F (e x) = algebraMap k₀ F x)
    (D : HDiv k₀ F) : divisorEquivOfConstantsEquiv e he D ∈ DegreeZeroDivisors k₁ F ↔ D ∈ DegreeZeroDivisors k₀ F := by
  show degHom k₁ F _ = 0 ↔ degHom k₀ F _ = 0
  show HDiv.deg _ = 0 ↔ HDiv.deg _ = 0
  rw [constantsEquivPicTorsion_deg]

def pic0EquivOfConstantsEquiv (e : k₀ ≃+* k₁) (he : ∀ x, algebraMap k₁ F (e x) = algebraMap k₀ F x) :
    PicardZero k₀ F ≃+ PicardZero k₁ F := by
  let d0 : DegreeZeroDivisors k₀ F ≃+ DegreeZeroDivisors k₁ F :=
    { toFun := fun D => ⟨divisorEquivOfConstantsEquiv e he D, (constantsEquivPicTorsion_div0 e he D).2 D.2⟩
      invFun := fun D => ⟨(divisorEquivOfConstantsEquiv e he).symm D, (constantsEquivPicTorsion_div0 e he _).1 (by
        rw [AddEquiv.apply_symm_apply]; exact D.2)⟩
      left_inv := fun D => Subtype.ext ((divisorEquivOfConstantsEquiv e he).symm_apply_apply D.1)
      right_inv := fun D => Subtype.ext ((divisorEquivOfConstantsEquiv e he).apply_symm_apply D.1)
      map_add' := fun D D' => Subtype.ext (map_add (divisorEquivOfConstantsEquiv e he) D.1 D'.1) }
  refine QuotientAddGroup.congr _ _ d0 ?_
  ext D
  constructor
  · rintro ⟨D0, hD0, rfl⟩
    rw [SetLike.mem_coe, AddSubgroup.mem_addSubgroupOf] at hD0
    rw [AddSubgroup.mem_addSubgroupOf]
    exact (divisorEquivOfConstantsEquiv_mem_prin_iff e he D0.1).2 hD0
  · intro hD
    refine ⟨d0.symm D, ?_, d0.apply_symm_apply D⟩
    rw [AddSubgroup.mem_addSubgroupOf] at hD
    rw [SetLike.mem_coe, AddSubgroup.mem_addSubgroupOf]
    apply (divisorEquivOfConstantsEquiv_mem_prin_iff e he _).1
    show divisorEquivOfConstantsEquiv e he ((divisorEquivOfConstantsEquiv e he).symm D.1) ∈ _
    rw [AddEquiv.apply_symm_apply]; exact hD

theorem constantsEquivPicTorsion_card (e : k₀ ≃+* k₁) (he : ∀ x, algebraMap k₁ F (e x) = algebraMap k₀ F x)
    (n : ℕ) : Nat.card (Pic0Tors k₀ F n) = Nat.card (Pic0Tors k₁ F n) := by
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (pic0EquivOfConstantsEquiv e he).toEquiv ?_
  intro x
  show n • x = 0 ↔ n • (pic0EquivOfConstantsEquiv e he x) = 0
  rw [← map_nsmul, AddEquivClass.map_eq_zero_iff]
end

theorem constantsEquivPicTorsion_holds : ConstantsEquivPicTorsion := by
  intro k₀ k₁ F _ _ _ _ _ e he n
  exact constantsEquivPicTorsion_card e he n

end G
end PadicSections

end
