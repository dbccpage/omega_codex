import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.ComplexConjugation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingTower.PlaceRepresentatives
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.WeightStep
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftExistence.ResidualRepresentation
set_option autoImplicit false
open scoped Matrix Classical Pointwise
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift

noncomputable section
namespace ArtinGaloisProofs.B3pre1

variable {p : ℕ} [Fact p.Prime]

theorem irr_of_iso {m : ℕ} {A : Type} [Field A] {H : Subgroup AbsGaloisRat} {r r' : AutomorphyLiftingStatement.Rep m A}
    (hi : AutomorphyLiftingStatement.Iso H r r') (h : AutomorphyLiftingStatement.Irr H r) : AutomorphyLiftingStatement.Irr H r' := by
  obtain ⟨X, hX⟩ := hi
  intro V hV
  let W : Submodule A (Fin m → A) := V.comap (Matrix.mulVecLin X.val)
  have hW : ∀ g ∈ H, ∀ w ∈ W, (r g).val *ᵥ w ∈ W := by
    intro g hg w hw
    show X.val *ᵥ ((r g).val *ᵥ w) ∈ V
    have e : X.val *ᵥ ((r g).val *ᵥ w) = (r' g).val *ᵥ (X.val *ᵥ w) := by
      rw [hX g hg, Units.val_mul, Units.val_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc (X.val * (r g).val), Units.inv_mul, Matrix.mul_one]
    rw [e]; exact hV g hg _ hw
  have back : ∀ v : Fin m → A, X.val *ᵥ ((X⁻¹).val *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  rcases h W hW with h0 | h1
  · left
    rw [eq_bot_iff]
    intro v hv
    have : (X⁻¹).val *ᵥ v ∈ W := by show X.val *ᵥ ((X⁻¹).val *ᵥ v) ∈ V; rw [back]; exact hv
    rw [h0, Submodule.mem_bot] at this
    rw [Submodule.mem_bot, ← back v, this, Matrix.mulVec_zero]
  · right
    rw [eq_top_iff]
    intro v _
    have : (X⁻¹).val *ᵥ v ∈ W := by rw [h1]; exact Submodule.mem_top
    have := this
    rw [← back v]; exact this

theorem isLift_mono {n : ℕ} {A : Type} [CommRing A] {δ s : Qb} {F F' : Fld} {ρ : AutomorphyLiftingStatement.Rep n A}
    (h : IsLift δ s F ρ) (hle : F ≤ F') : IsLift δ s F' ρ := by
  have hG : Gal F' ≤ Gal F := CharactersWithLocalConditions.Gal_anti hle
  refine ⟨fun a ha b hb => h.hom a (hG ha) b (hG hb), fun N => ?_, fun g hg => h.red g (hG hg)⟩
  obtain ⟨U, hU, hU'⟩ := h.cont N
  exact ⟨U, hU, fun g hg hgF => hU' g hg (hG hgF)⟩

theorem castRank_of_pred {n : ℕ} (h : p = n) (r : Rep p n) (Q : (m : ℕ) → Rep p m → Prop) (hq : Q n r) :
    Q p (ArtinGalois.BMid.castRepDimension h r) := by
  subst h; exact hq

theorem scalar_center {m : ℕ} {A : Type} [CommRing A] (u : GL (Fin m) A) (a : A) (hu : u.val = a • 1) :
    u ∈ Subgroup.center (GL (Fin m) A) := by
  rw [Subgroup.mem_center_iff]
  intro g
  ext1
  rw [Units.val_mul, Units.val_mul, hu, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

theorem finite_mod_scalars {m : ℕ} {H : Subgroup AbsGaloisRat} {r r' : AutomorphyLiftingStatement.Rep m (Ql p)} (hi : AutomorphyLiftingStatement.Iso H r r')
    (S : Finset (Matrix (Fin m) (Fin m) (Ql p))) (hS : ∀ g ∈ H, ∃ s ∈ S, ∃ c : Ql p, (r g).val = c • s) :
    ((fun g => (QuotientGroup.mk (r' g) : GL (Fin m) (Ql p) ⧸ Subgroup.center _)) '' H).Finite := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : Subsingleton (GL (Fin 0) (Ql p)) := ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩
    refine Set.Subsingleton.finite ?_
    rintro _ ⟨g, -, rfl⟩ _ ⟨g', -, rfl⟩
    show (QuotientGroup.mk (r' g) : GL (Fin 0) (Ql p) ⧸ Subgroup.center _) = QuotientGroup.mk (r' g')
    rw [Subsingleton.elim (r' g) (r' g')]
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨X, hX⟩ := hi
  let f : Matrix (Fin m) (Fin m) (Ql p) → GL (Fin m) (Ql p) ⧸ Subgroup.center _ := fun s =>
    if hh : ∃ g ∈ H, ∃ c : Ql p, (r g).val = c • s then QuotientGroup.mk (r' (Classical.choose hh)) else 1
  refine ((S.finite_toSet).image f).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨s, hs, c, hc⟩ := hS g hg
  have hh : ∃ g ∈ H, ∃ c : Ql p, (r g).val = c • s := ⟨g, hg, c, hc⟩
  refine ⟨s, hs, ?_⟩
  simp only [f, dif_pos hh]
  obtain ⟨hg0, c0, hc0⟩ := Classical.choose_spec hh
  set g0 := Classical.choose hh
  rw [QuotientGroup.eq]
  have hc0' : c0 ≠ 0 := by
    intro e
    have h1 : ((r g0)⁻¹ * r g0).val = 1 := by rw [inv_mul_cancel, Units.val_one]
    rw [Units.val_mul, hc0, e, zero_smul, Matrix.mul_zero] at h1
    exact zero_ne_one h1
  have key : ((r g0)⁻¹ * r g).val = (c / c0) • (1 : Matrix (Fin m) (Fin m) (Ql p)) := by
    have hs' : s = c0⁻¹ • (r g0).val := by rw [hc0, smul_smul, inv_mul_cancel₀ hc0', one_smul]
    rw [Units.val_mul, hc, hs', smul_smul, Matrix.mul_smul, Units.inv_mul, div_eq_mul_inv]
  rw [hX g0 hg0, hX g hg]
  have e : (X * r g0 * X⁻¹)⁻¹ * (X * r g * X⁻¹) = X * ((r g0)⁻¹ * r g) * X⁻¹ := by group
  rw [e]
  apply scalar_center _ (c / c0)
  rw [Units.val_mul, Units.val_mul, key, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Units.mul_inv]

end ArtinGaloisProofs.B3pre1
