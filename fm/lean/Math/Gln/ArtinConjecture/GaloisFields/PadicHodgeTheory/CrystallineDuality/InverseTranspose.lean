import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineDuality.DualRepresentation
import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.CrystallineJets
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.LocalLiftsAboveP
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Projectors.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner

set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton
noncomputable section
namespace ArtinGaloisProofs.CrystallineDefinitionComparison
variable {p : ℕ} [Fact p.Prime]

theorem crysAAt_move {E : Cf p} {A : Type} [CommRing A] [Algebra E A] {n : ℕ} {k k' : Fld} {P : Ideal Zb} (s : G)
    [FiniteDimensional ℚ k'] {ρ ρ' : Rep n A}
    (hs : ∀ g ∈ loc k' (s • P), s⁻¹ * g * s ∈ loc k P)
    (e : ∀ g ∈ loc k' (s • P), ρ' g = ρ (s⁻¹ * g * s)) (h : CrysAAt E A k P ρ) : CrysAAt E A k' (s • P) ρ' := by
  intro j hj
  refine crystallineOver_restrict (LarsenPink.isOpen_localGaloisSubgroup hj k') (fun γ hγ => ?_) (fun γ hγ => ?_) (h _ (PadicHodge.Ind.smul hj))
  · have := hs _ hγ
    show PadicHodge.res (j.comp (s : Qb →+* Qb)) γ ∈ loc k P
    rw [PadicHodge.res_comp]
    exact this
  · show ρ' (PadicHodge.res j γ) = ρ (PadicHodge.res (j.comp (s : Qb →+* Qb)) γ)
    rw [e (PadicHodge.res j γ) hγ, PadicHodge.res_comp]

theorem crysAAt_conj {E : Cf p} {A : Type} [CommRing A] [Algebra E A] [FiniteDimensional E A] {n : ℕ} {k : Fld}
    {P : Ideal Zb} {ρ ρ' : Rep n A} (X : GL (Fin n) A) (e : ∀ g ∈ loc k P, ρ' g = X * ρ g * X⁻¹)
    (h : CrysAAt E A k P ρ) : CrysAAt E A k P ρ' := by
  intro j hj
  refine ArtinGaloisProofs.GermRepresentationCrystalline.crysA_of_conj_map le_rfl (RingHom.id A) (fun x => rfl) X (fun γ hγ => ?_) (h j hj)
  rw [e _ hγ, Units.val_mul, Units.val_mul]
  simp

theorem crysAAt_dual {E : Cf p} {A : Type} [CommRing A] [Algebra E A] [FiniteDimensional E A] {n : ℕ} {k : Fld}
    {P : Ideal Zb} {ρ : Rep n A} (h : CrysAAt E A k P ρ) : CrysAAt E A k P (fun g => inverseTranspose₆ (ρ g)) :=
  fun j hj => crystallineOver_dual (h j hj)

theorem gal_anti {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k := fun _ hg =>
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (h hx)

theorem ultralimitChi_const (δ : Qb) (c : G) : ultralimitQuadraticCharacter δ (fun _ => c) = chi δ c := by
  unfold ultralimitQuadraticCharacter chi
  by_cases h : c δ = δ
  · simp [h]
  · simp only [h, if_false]
    simp only [Filter.eventually_const, h, ↓reduceIte]

theorem invTranspose_mul₈ {n : ℕ} {R : Type} [CommRing R] (X Y : GL (Fin n) R) : inverseTranspose₆ (X * Y) = inverseTranspose₆ X * inverseTranspose₆ Y := by
  ext i j
  simp [inverseTranspose₆, Matrix.transpose_mul]

theorem map_invTranspose₂ {n : ℕ} {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (X : GL (Fin n) R) :
    Matrix.GeneralLinearGroup.map f (inverseTranspose₆ X) = inverseTranspose₆ (Matrix.GeneralLinearGroup.map f X) := by
  ext i j
  simp [inverseTranspose₆, Matrix.GeneralLinearGroup.map, ← map_inv]


end ArtinGaloisProofs.CrystallineDefinitionComparison
