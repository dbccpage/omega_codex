import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.Statement
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelPowers

namespace PadicSections
namespace G
open B
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

def restrictAutToLayer {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (σ : twT k L A l S ≃+* twT k L A l S) (hσ : ptStab H σ) : towerLayerField H ≃+* towerLayerField H where
  toFun x := ⟨σ (x : twT k L A l S), (hσ (x : twT k L A l S)).1 x.2⟩
  invFun x := ⟨σ.symm (x : twT k L A l S), (hσ (σ.symm (x : twT k L A l S))).2
    (by rw [RingEquiv.apply_symm_apply]; exact x.2)⟩
  left_inv x := Subtype.ext (RingEquiv.symm_apply_apply σ (x : twT k L A l S))
  right_inv x := Subtype.ext (RingEquiv.apply_symm_apply σ (x : twT k L A l S))
  map_mul' x y := Subtype.ext (map_mul σ (x : twT k L A l S) (y : twT k L A l S))
  map_add' x y := Subtype.ext (map_add σ (x : twT k L A l S) (y : twT k L A l S))

theorem restrictAutToLayer_apply {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (σ : twT k L A l S ≃+* twT k L A l S) (hσ : ptStab H σ) (x : towerLayerField H) :
    ((restrictAutToLayer H σ hσ x : towerLayerField H) : twT k L A l S) = σ x := rfl

def layerRestrictAut [IsAlgClosed k] {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (σ : twT k L A l S ≃+* twT k L A l S) (hσ : ptStab H σ) (Q' : ℕ) (hQ' : 0 < Q')
    (hc : ∀ c : k, σ (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c) ^ Q') :
    @ConstantPreservingAut₃ k (towerLayerField H) _ _ (layerConstantAlgebra H) :=
  letI := layerConstantAlgebra H
  { σ := restrictAutToLayer H σ hσ
    keep := fun c => ⟨c ^ Q', Subtype.ext (by
      show σ (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L (c ^ Q'))
      rw [hc, map_pow, map_pow])⟩
    keep_symm := fun c => by
      obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq c hQ'
      refine ⟨c', (RingEquiv.symm_apply_eq _).2 (Subtype.ext ?_)⟩
      show algebraMap L _ (algebraMap k L c) = σ (algebraMap L _ (algebraMap k L c'))
      rw [hc, ← map_pow, ← map_pow, hc'] }

theorem layerRestrictAut_apply [IsAlgClosed k] {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (σ : twT k L A l S ≃+* twT k L A l S) (hσ : ptStab H σ) (Q' : ℕ) (hQ' : 0 < Q')
    (hc : ∀ c : k, σ (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c) ^ Q')
    (x : towerLayerField H) : letI := layerConstantAlgebra H
    (((layerRestrictAut H σ hσ Q' hQ' hc).σ x : towerLayerField H) : twT k L A l S) = σ x := rfl

theorem layer_place_push_iff {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (σ : twT k L A l S ≃+* twT k L A l S) :
    letI := layerConstantAlgebra H
    ∀ τ : ConstantPreservingAut₃ k (towerLayerField H), (∀ x : towerLayerField H, ((τ.σ x : towerLayerField H) : twT k L A l S) = σ x) →
      ∀ V : HPlace k (towerLayerField H), HPlace.push τ V = V ↔ V ∈ towerLayerFixedPlaces H σ := by
  let _ := layerConstantAlgebra H
  intro τ hτ V
  constructor
  · intro h x y hxy
    have hy : y = τ.σ x := Subtype.ext (by rw [hτ]; exact hxy.symm)
    subst hy
    have h2 : (τ.σ x ∈ (HPlace.push τ V).1) = (τ.σ x ∈ V.1) := by rw [h]
    rw [← h2]
    show x ∈ V.1 ↔ τ.σ.symm (τ.σ x) ∈ V.1
    rw [RingEquiv.symm_apply_apply]
  · intro h
    apply Subtype.ext
    ext z
    show τ.σ.symm z ∈ V.1 ↔ z ∈ V.1
    exact h _ _ (by rw [← hτ, RingEquiv.apply_symm_apply])

theorem placePermOfAut_pow_apply {K F : Type} [Field K] [Field F] [Algebra K F] (s : ConstantPreservingAut₃ K F) (r : ℕ)
    (V : HPlace K F) : (PadicSections.K.PlacePermOfAut s ^ r) V = HPlace.push (PadicSections.O.ConstantPreservingAutPowers.pow s r) V := by
  induction r with
  | zero => exact (PadicSections.O.ConstantPreservingAutPowers.push_one V).symm
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    exact (PadicSections.O.ConstantPreservingAutPowers.push_mul s (PadicSections.O.ConstantPreservingAutPowers.pow s r) V).symm

end G
end PadicSections
