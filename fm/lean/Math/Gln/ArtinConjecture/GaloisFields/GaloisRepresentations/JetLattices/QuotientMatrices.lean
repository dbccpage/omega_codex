import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.JetLattices.MatrixReindexing
set_option autoImplicit false
open scoped Classical NumberField
open Polynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8 ArtinGalois.JG ArtinGalois.InertiaProjectorUpToConjugation ArtinGalois.JetResidueLattice

namespace ArtinGaloisProofs.ContinuousLimitLiftTransfer

theorem fix_delta {δ : Qb} {F : Fld} {a : G} (ha : a ∈ Gal (kF δ F)) : a δ = δ :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).1 ha δ
    ((le_sup_right : IntermediateField.adjoin ℚ {δ} ≤ kF δ F) (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)))

theorem chi_fix {δ : Qb} {F : Fld} {a : G} (ha : a ∈ Gal (kF δ F)) : chi δ a = 1 := by
  unfold chi; rw [if_pos (fix_delta ha)]

theorem eventually_chiU_eq_chi (x : Qb) (g : ℕ → G) : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ultralimitQuadraticCharacter x g = chi x (g m) := by
  unfold ultralimitQuadraticCharacter chi
  by_cases h : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (g n) x = x
  · filter_upwards [h] with m hm
    rw [if_pos h, if_pos hm]
  · filter_upwards [Ultrafilter.eventually_not.2 h] with m hm
    rw [if_neg h, if_neg hm]

theorem map_sg_apply {n : ℕ} {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (u : ℤˣ) (i k : Fin n) :
    φ (sg n A u i k) = sg n B u i k := by
  unfold sg
  rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem max_le_jac (A : Type) [CommRing A] [IsLocalRing A] : IsLocalRing.maximalIdeal A ≤ Ring.jacobson A := by
  rw [Ring.jacobson_eq_sInf_isMaximal]
  exact le_sInf fun I hI => (IsLocalRing.eq_maximalIdeal hI).ge

theorem mk_jac {A : Type} [CommRing A] [IsLocalRing A] (J : Ideal A) {x : A} (hx : x ∈ IsLocalRing.maximalIdeal A) :
    Ideal.Quotient.mk J x ∈ Ring.jacobson (A ⧸ J) := by
  have : RingHomSurjective (Ideal.Quotient.mk J) := ⟨Ideal.Quotient.mk_surjective⟩
  exact Ring.le_comap_jacobson (Ideal.Quotient.mk J) (max_le_jac A hx)

theorem char_mem {p : ℕ} {v : ArtinSoluble.QPlace} (h : v.char = p) : (p : ArtinSoluble.AlgebraicIntegers₃) ∈ v.ideal := by
  have h1 : ((p : ℕ) : ArtinSoluble.AlgebraicIntegers₃ ⧸ v.ideal) = 0 := by
    rw [ringChar.spec]; unfold ArtinSoluble.QPlace.char at h; rw [h]
  rw [← map_natCast (Ideal.Quotient.mk v.ideal)] at h1
  exact Ideal.Quotient.eq_zero_iff_mem.1 h1

theorem one_mk {n : Type} [DecidableEq n] {R : Type} [CommRing R] (J : Ideal R) (a b : n) :
    (1 : Matrix n n (R ⧸ J)) a b = Ideal.Quotient.mk J ((1 : Matrix n n R) a b) := by
  rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

end ArtinGaloisProofs.ContinuousLimitLiftTransfer
