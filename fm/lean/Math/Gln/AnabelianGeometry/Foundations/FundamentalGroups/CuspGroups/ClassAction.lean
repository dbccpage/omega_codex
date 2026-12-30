import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.ClassDefs

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem placeComap_placeComap (a b : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) :
    ConjugatePlaceStabilizer.placeComap a (ConjugatePlaceStabilizer.placeComap b W) = ConjugatePlaceStabilizer.placeComap (b * a) W := rfl

theorem placeConj_one (W : towerPlace k L A l S) : ConjugatePlaceStabilizer.placeComap 1 W = W := rfl

theorem placeComap_eq_iff (a b : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) :
    ConjugatePlaceStabilizer.placeComap a W = ConjugatePlaceStabilizer.placeComap b W ↔ a * b⁻¹ ∈ twStab W := by
  constructor
  · intro h y
    have := congrArg (fun V : towerPlace k L A l S => b⁻¹ y ∈ V.1) h
    simp only [ConjugatePlaceStabilizer.placeComap_mem] at this
    simpa [AlgEquiv.mul_apply] using this
  · intro h
    apply Subtype.ext
    ext x
    change a x ∈ W.1 ↔ b x ∈ W.1
    have := h (b x)
    simpa [AlgEquiv.mul_apply] using this

def cuspPlaceTranslate (σ : towerGaloisGroup₂ k L A l S) (W : CuspPlace k L A l S) : CuspPlace k L A l S :=
  ⟨ConjugatePlaceStabilizer.placeComap σ⁻¹ W.1, ConjugatePlaceStabilizer.placeComap_over σ⁻¹ W.1 S W.2⟩

theorem cuspPlaceConjugate_equivalence (H : Subgroup (towerGaloisGroup₂ k L A l S)) : Equivalence (cuspPlaceConjugate H) where
  refl W := ⟨1, H.one_mem, rfl⟩
  symm := by
    rintro W W' ⟨h, hh, e⟩
    refine ⟨h⁻¹, H.inv_mem hh, ?_⟩
    rw [e, placeComap_placeComap, mul_inv_cancel, placeConj_one]
  trans := by
    rintro W W' W'' ⟨h, hh, e⟩ ⟨h', hh', e'⟩
    refine ⟨h * h', H.mul_mem hh hh', ?_⟩
    rw [e', e, placeComap_placeComap]

theorem quot_mk_eq_iff_cuspPlaceConjugate (H : Subgroup (towerGaloisGroup₂ k L A l S)) (W W' : CuspPlace k L A l S) :
    Quot.mk (cuspPlaceConjugate H) W = Quot.mk _ W' ↔ cuspPlaceConjugate H W W' := by
  constructor
  · intro h
    exact (cuspPlaceConjugate_equivalence H).eqvGen_iff.1 (Quot.eqvGen_exact h)
  · exact fun h => Quot.sound h

theorem rel_mv {Γ : Type} [Group Γ] (φ : Γ →* towerGaloisGroup₂ k L A l S)
    {H : Subgroup (towerGaloisGroup₂ k L A l S)} (hH : H.Normal) (γ : Γ) (W W' : CuspPlace k L A l S)
    (h : cuspPlaceConjugate H W W') : cuspPlaceConjugate H (cuspPlaceTranslate (φ γ) W) (cuspPlaceTranslate (φ γ) W') := by
  obtain ⟨h, hh, e⟩ := h
  refine ⟨φ γ * h * (φ γ)⁻¹, hH.conj_mem h hh (φ γ), ?_⟩
  change ConjugatePlaceStabilizer.placeComap (φ γ)⁻¹ W'.1 = ConjugatePlaceStabilizer.placeComap (φ γ * h * (φ γ)⁻¹) (ConjugatePlaceStabilizer.placeComap (φ γ)⁻¹ W.1)
  rw [e, placeComap_placeComap, placeComap_placeComap]
  congr 1
  group

def cuspClassMulAction {Γ : Type} [Group Γ] (φ : Γ →* towerGaloisGroup₂ k L A l S) {H : Subgroup (towerGaloisGroup₂ k L A l S)}
    (hH : H.Normal) : MulAction Γ (Quot (cuspPlaceConjugate H)) where
  smul γ := Quot.map (cuspPlaceTranslate (φ γ)) (fun W W' h => rel_mv φ hH γ W W' h)
  one_smul := by
    intro q
    induction q using Quot.ind with
    | mk W =>
      change Quot.mk _ (cuspPlaceTranslate (φ 1) W) = Quot.mk _ W
      congr 1
      apply Subtype.ext
      change ConjugatePlaceStabilizer.placeComap (φ 1)⁻¹ W.1 = W.1
      rw [map_one, inv_one, placeConj_one]
  mul_smul := by
    intro a b q
    induction q using Quot.ind with
    | mk W =>
      change Quot.mk _ (cuspPlaceTranslate (φ (a * b)) W) = Quot.mk _ (cuspPlaceTranslate (φ a) (cuspPlaceTranslate (φ b) W))
      congr 1
      apply Subtype.ext
      change ConjugatePlaceStabilizer.placeComap (φ (a * b))⁻¹ W.1 =
        ConjugatePlaceStabilizer.placeComap (φ a)⁻¹ (ConjugatePlaceStabilizer.placeComap (φ b)⁻¹ W.1)
      rw [placeComap_placeComap, map_mul, mul_inv_rev]

theorem cuspClass_smul_mk {Γ : Type} [Group Γ] (φ : Γ →* towerGaloisGroup₂ k L A l S)
    {H : Subgroup (towerGaloisGroup₂ k L A l S)} (hH : H.Normal) (γ : Γ) (W : CuspPlace k L A l S) :
    letI := cuspClassMulAction φ hH
    γ • Quot.mk (cuspPlaceConjugate H) W = Quot.mk _ (cuspPlaceTranslate (φ γ) W) := rfl

end G
end PadicSections
