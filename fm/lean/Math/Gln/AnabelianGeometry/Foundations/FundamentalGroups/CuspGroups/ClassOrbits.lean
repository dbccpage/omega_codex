import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.ClassStabilizer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.PlaceExists
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Transitivity

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k L}

theorem placeComap_comap_algebraMap (σ : towerGaloisGroup₂ k L A l (Set.range S)) (W : towerPlace k L A l (Set.range S)) :
    (ConjugatePlaceStabilizer.placeComap σ W).1.comap (algebraMap L (twT k L A l (Set.range S))) =
      W.1.comap (algebraMap L (twT k L A l (Set.range S))) := by
  ext x
  change σ (algebraMap L _ x) ∈ W.1 ↔ algebraMap L _ x ∈ W.1
  rw [AlgEquiv.commutes]

def cuspIndex (W : CuspPlace k L A l (Set.range S)) : Fin n :=
  Classical.choose (show ∃ i, W.1.1.comap (algebraMap L (twT k L A l (Set.range S))) = (S i).1 by
    obtain ⟨V, ⟨i, rfl⟩, e⟩ := W.2
    exact ⟨i, e⟩)

theorem cuspIndex_spec (W : CuspPlace k L A l (Set.range S)) :
    W.1.1.comap (algebraMap L (twT k L A l (Set.range S))) = (S (cuspIndex W)).1 :=
  Classical.choose_spec (show ∃ i, W.1.1.comap (algebraMap L (twT k L A l (Set.range S))) = (S i).1 by
    obtain ⟨V, ⟨i, rfl⟩, e⟩ := W.2
    exact ⟨i, e⟩)

theorem cuspIndex_eq_of_comap_eq (hS : Function.Injective S) (W : CuspPlace k L A l (Set.range S))
    (i : Fin n) (h : W.1.1.comap (algebraMap L (twT k L A l (Set.range S))) = (S i).1) :
    cuspIndex W = i := by
  apply hS
  apply Subtype.ext
  rw [← cuspIndex_spec W, h]

theorem idx_mv (hS : Function.Injective S) (σ : towerGaloisGroup₂ k L A l (Set.range S))
    (W : CuspPlace k L A l (Set.range S)) : cuspIndex (cuspPlaceTranslate σ W) = cuspIndex W := by
  apply cuspIndex_eq_of_comap_eq hS
  change (ConjugatePlaceStabilizer.placeComap σ⁻¹ W.1).1.comap _ = _
  rw [placeComap_comap_algebraMap, cuspIndex_spec]

def cuspOfClass (hS : Function.Injective S) (H : Subgroup (towerGaloisGroup₂ k L A l (Set.range S))) :
    Quot (cuspPlaceConjugate H) → Fin n :=
  Quot.lift cuspIndex (fun W W' h => by
    obtain ⟨σ, -, e⟩ := h
    apply (cuspIndex_eq_of_comap_eq hS W' (cuspIndex W) _).symm
    rw [e, placeComap_comap_algebraMap, cuspIndex_spec])

theorem cuspOfClass_surjective (hS : Function.Injective S) (H : Subgroup (towerGaloisGroup₂ k L A l (Set.range S)))
    (i : Fin n) : ∃ q, cuspOfClass hS H q = i := by
  obtain ⟨W, hW⟩ := towerPlaceOverExists_holds k L A l (Set.range S) (S i)
  refine ⟨Quot.mk _ ⟨W, ⟨S i, ⟨i, rfl⟩, hW⟩⟩, ?_⟩
  exact cuspIndex_eq_of_comap_eq hS _ i hW

theorem cuspOfClass_fiber_orbit (hB : twBase k L A l) (hS : Function.Injective S) {Γ : Type} [Group Γ]
    (φ : Γ →* towerGaloisGroup₂ k L A l (Set.range S)) (hφ : Function.Surjective φ)
    {H : Subgroup (towerGaloisGroup₂ k L A l (Set.range S))} (hH : H.Normal) :
    letI := cuspClassMulAction φ hH
    ∀ q q₁ : Quot (cuspPlaceConjugate H), cuspOfClass hS H q = cuspOfClass hS H q₁ ↔ ∃ γ : Γ, γ • q = q₁ := by
  letI := cuspClassMulAction φ hH
  intro q q₁
  induction q using Quot.ind with
  | mk W =>
  induction q₁ using Quot.ind with
  | mk W' =>
    constructor
    · intro h
      change cuspIndex W = cuspIndex W' at h
      obtain ⟨g, hg⟩ := towerTransitiveOnPlaces_holds k L A l (Set.range S) hB W.1 W'.1 (by
        rw [cuspIndex_spec, cuspIndex_spec, h])
      obtain ⟨γ, hγ⟩ := hφ g
      refine ⟨γ, ?_⟩
      rw [cuspClass_smul_mk]
      congr 1
      apply Subtype.ext
      apply Subtype.ext
      ext a
      change (φ γ)⁻¹ a ∈ W.1.1 ↔ a ∈ W'.1.1
      rw [hγ, hg a]
      rfl
    · rintro ⟨γ, hγ⟩
      rw [← hγ, cuspClass_smul_mk]
      change cuspIndex W = cuspIndex (cuspPlaceTranslate (φ γ) W)
      rw [idx_mv hS]

end G
end PadicSections
