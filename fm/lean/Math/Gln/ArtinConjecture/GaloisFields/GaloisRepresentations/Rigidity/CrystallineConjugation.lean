import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Rigidity.IntegralContinuity
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.LocalLiftsAboveP
import Gln.ArtinConjecture.GaloisFields.Families.GermRepresentation.CrystallineScalarChange
import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.OneStepLemma

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped Matrix
open IsLocalRing LocalLiftingRing CharactersWithLocalConditions AutomorphyLiftingStatement ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BNodes33
noncomputable section
namespace ArtinGaloisProofs.SquareZeroLineRigidity

section gal
variable {p : ℕ} [Fact p.Prime]

theorem seqChi_const (δ : Qb) (c : G) : ultralimitQuadraticCharacter δ (fun _ => c) = chi δ c := by
  unfold ultralimitQuadraticCharacter chi
  by_cases h : c δ = δ
  · simp [h]
  · simp only [h, if_false]
    simp only [Filter.eventually_const, h, ↓reduceIte]

theorem const_mem_galSequences {F : Fld} {c : G} (hc : c ∈ Gal F) : (fun _ : ℕ => c) ∈ EventuallyGaloisSequences F :=
  Filter.Eventually.of_forall fun _ => hc

theorem chi_mul' {δ : Qb} {d : ℚ} (hd : δ ^ 2 = -(d : Qb)) (a b : G) : chi δ (a * b) = chi δ a * chi δ b := by
  by_cases h0 : δ = -δ
  · have hg : ∀ g : G, g δ = δ := fun g => (ArtinGaloisProofs.LiftingIterationStep.sq_rat hd g).elim id fun h => h.trans h0.symm
    simp [chi, hg]
  · rcases ArtinGaloisProofs.LiftingIterationStep.sq_rat hd a with ha | ha <;> rcases ArtinGaloisProofs.LiftingIterationStep.sq_rat hd b with hb | hb <;>
      simp [chi, AlgEquiv.mul_apply, ha, hb, Ne.symm h0, map_neg, h0]

theorem invTranspose_involutive {n : ℕ} {R : Type} [CommRing R] (X : GL (Fin n) R) : inverseTranspose₆ (inverseTranspose₆ X) = X := by
  ext i j; simp [inverseTranspose₆]

theorem th_one {n : ℕ} {R : Type} [CommRing R] (X : GL (Fin n) R) : th 1 X = X := if_pos rfl

theorem th_th {n : ℕ} {R : Type} [CommRing R] (u v : ℤˣ) (X : GL (Fin n) R) : th u (th v X) = th (u * v) X := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
    simp [th, invTranspose_involutive]

theorem map_th {n : ℕ} {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (u : ℤˣ) (X : GL (Fin n) R) :
    Matrix.GeneralLinearGroup.map f (th u X) = th u (Matrix.GeneralLinearGroup.map f X) := by
  unfold th; split_ifs
  · rfl
  · ext i j
    simp [inverseTranspose₆, Matrix.GeneralLinearGroup.map, ← map_inv]

theorem th_mul' {n : ℕ} {R : Type} [CommRing R] (u : ℤˣ) (X Y : GL (Fin n) R) : th u (X * Y) = th u X * th u Y :=
  ArtinGaloisProofs.LiftingIterationStep.th_mul u X Y

theorem th_inv {n : ℕ} {R : Type} [CommRing R] (u : ℤˣ) (X : GL (Fin n) R) : th u X⁻¹ = (th u X)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← th_mul', inv_mul_cancel]
  unfold th; split_ifs
  · rfl
  · ext i j; simp [inverseTranspose₆]

end gal

section typ
variable {p : ℕ} [Fact p.Prime] {E : Cf p} {A : Type} [CommRing A] [IsLocalRing A] [Algebra E A]
  {δ s : Qb} {F : Fld} {ι : Type} {Q : ℕ → FrobeniusTameData ι} {r0 : Rep p (OE E)} {d : ι → A} {ρ : (ℕ → G) → GL (Fin p) A}

theorem tameTypeDeformation_const_mul (h : IsContinuousTameTypeDeformation E A δ s F Q r0 d ρ) {a b : G} (ha : a ∈ Gal F) (hb : b ∈ Gal F) :
    ρ (fun _ => a * b) = ρ (fun _ => a) * th (chi δ a) (ρ fun _ => b) := by
  obtain ⟨A₀, f, ρ₀, -, -, hlim, heq, -⟩ := h.model
  have e := hlim.hom _ (const_mem_galSequences ha) _ (const_mem_galSequences hb)
  have hab : (fun _ : ℕ => a * b) = (fun _ : ℕ => a) * (fun _ : ℕ => b) := rfl
  rw [heq _ (const_mem_galSequences (mul_mem ha hb)), hab, e, heq _ (const_mem_galSequences ha), heq _ (const_mem_galSequences hb), map_mul, map_th,
    seqChi_const]

theorem tameTypeDeformation_const_sub_mem_maximalIdeal (h : IsContinuousTameTypeDeformation E A δ s F Q r0 d ρ) {c : G} (hc : c ∈ Gal F) :
    ∀ a b, (ρ fun _ => c).val a b - algebraMap E A (toE E ((r0 c).val a b)) ∈ maximalIdeal A :=
  red_const (r := (r0 c).val) fun j => h.red _ (const_mem_galSequences hc) j

theorem tameTypeDeformation_const_one (h : IsContinuousTameTypeDeformation E A δ s F Q r0 d ρ) (hF : (1 : G) ∈ Gal F) : ρ (fun _ => 1) = 1 := by
  have e := tameTypeDeformation_const_mul h hF hF
  rw [mul_one] at e
  have : chi δ 1 = 1 := by simp [chi]
  rw [this, th_one] at e
  exact (mul_eq_left.1 e.symm)

theorem crys_conj [FiniteDimensional E A] {k : Fld} {P : Ideal Zb} {ρ₀ : Rep p A} (X : GL (Fin p) A)
    (hloc : ∀ x ∈ AutomorphyLiftingStatement.loc k P, x δ = δ) (h : CrysAAt E A k P ρ₀) :
    CrysAAt E A k P (fun g => X⁻¹ * ρ₀ g * th (chi δ g) X) := by
  intro j hj
  refine ArtinGaloisProofs.GermRepresentationCrystalline.crysA_of_conj_map le_rfl (RingHom.id A) (fun x => rfl) X⁻¹ (fun γ hγ => ?_) (h j hj)
  have : chi δ (DworkFamily.St.res j γ) = 1 := by simp [chi, hloc _ hγ]
  simp [this, th_one]

end typ
end ArtinGaloisProofs.SquareZeroLineRigidity
