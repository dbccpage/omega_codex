import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.AlgebraicDensity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.TwistedInvariants
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.GaloisRestriction.Restriction

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] {S : gaussFieldSetting p CC}

theorem exists_isRes₂ (A : GaussFieldArithmeticForm S) : ∃ res : isometricAutFixing A.H →* A.U, IsRes A res := by
  choose r hr using re_restr A (K := A.H) (fun z hz => re_H0_le A (re_fix_H0 A hz))
  refine ⟨MonoidHom.mk' r fun σ τ => re_restr_unique A (σ * τ).1 _ _ (hr _) fun z => ?_, hr⟩
  rw [isometricAutFixing_mul_apply, hr, hr]
  exact congrArg A.io (mul_smul ((r σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ((r τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) z).symm

theorem FF_le_of_isClosed (A : GaussFieldArithmeticForm S) (T : Subfield CC) (hT : IsClosed (T : Set CC))
    (h1 : ∀ c ∈ S.C', c ∈ T) (h2 : A.H ≤ T) : S.FF ≤ T := by
  rw [S.FF_eq, Subfield.closure_le]
  rintro _ (h | rfl)
  · exact FF0_le T hT h1 (fun j => h2 (re_H0_le A (re_y_H0 A j))) h
  · exact h2 (re_x_H A)

theorem res_st (A : GaussFieldArithmeticForm S) {res : isometricAutFixing A.H →* A.U} (hres : IsRes A res) (σ : isometricAutFixing A.H) :
    ∀ a ∈ S.FF, σ.1 a ∈ S.FF :=
  FF_le_of_isClosed A (S.FF.comap σ.1.toRingHom) ((isClosed_FF S).preimage (continuous_isometricAutFixing₃ σ))
    (fun c hc => by
      obtain ⟨z, rfl⟩ := (A.memIffMemRangeEmbedding c).1 hc
      change σ.1 (A.io z) ∈ S.FF
      rw [hres]
      exact coe_FF0_subset_FF S (C'_le_FF0 S ((A.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩)))
    (fun a ha => by
      change σ.1 a ∈ S.FF
      rw [σ.2.2 a ha]; exact A.H_le ha)

theorem isRes_eq_one_iff (A : GaussFieldArithmeticForm S) {res : isometricAutFixing A.H →* A.U} (hres : IsRes A res) (σ : isometricAutFixing A.H) :
    res σ = 1 ↔ ∀ a ∈ S.FF, σ.1 a = a := by
  have e1 : ∀ z : ℂ_[p], ((1 : A.U) : padicInertiaSubgroup p) • z = z := fun z => one_smul (padicAbsGaloisGroup p) z
  constructor
  · intro h
    exact FF_le_of_isClosed A (σ.1.toRingHom.eqLocusField (RingHom.id CC))
      (isClosed_eq (continuous_isometricAutFixing₃ σ) continuous_id)
      (fun c hc => by
        obtain ⟨z, rfl⟩ := (A.memIffMemRangeEmbedding c).1 hc
        change σ.1 (A.io z) = A.io z
        rw [hres, h, e1])
      (fun a ha => σ.2.2 a ha)
  · intro h
    refine re_restr_unique A σ.1 _ _ (hres σ) fun z => ?_
    rw [e1]
    exact h _ (coe_FF0_subset_FF S (C'_le_FF0 S ((A.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩)))

end AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

end
