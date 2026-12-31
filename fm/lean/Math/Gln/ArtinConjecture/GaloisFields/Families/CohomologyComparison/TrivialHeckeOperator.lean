import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.Basic
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeCohomologyComparison
open ArtinGalois.Fam
open DworkFamily.St (Ql)
open NumberField IsDedekindDomain

theorem orb_one {B : Base} (D : Datum B) (U : Subgroup (FiniteAdelicGL₁₁ D)) :
    MulAction.orbit U ((1 : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) = {((1 : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U)} := by
  ext q
  constructor
  · rintro ⟨u, rfl⟩
    rw [Set.mem_singleton_iff]
    change (u : FiniteAdelicGL₁₁ D) • ((1 : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) = _
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq]
    simp
  · rintro rfl
    exact MulAction.mem_orbit_self _

theorem hecke_one_acts_trivially {B : Base} (D : Datum B) {V : Type} [AddCommGroup V] [Module ℂ V] (U : Subgroup (FiniteAdelicGL₁₁ D))
    (σ : Representation ℂ (GL (Fin D.N) D.K) V) (φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ))
    (hφ : ArtinGalois.CohomologicalHeckeSystems.IsDoubleCosetHeckeOperator₃ D U σ 1 φ) (i : ℕ) (y : HcV D U σ i) : ArtinGalois.CohomologicalHeckeSystems.CohomologyEndomorphism₂ D U σ φ i y = y := by
  have key : ∀ f : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U, φ.hom f = f := by
    intro f
    apply Subtype.ext
    funext g
    rw [hφ f g, orb_one, finsum_mem_singleton]
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul U (1 : FiniteAdelicGL₁₁ D)
    rw [hh, one_mul]
    exact f.2 _ h.2 g
  have hid : φ = 𝟙 _ := by
    ext f x
    exact (congrArg (fun z : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U => (z : FiniteAdelicGL₁₁ D → V) x) (key f)).trans rfl
  subst hid
  simp only [ArtinGalois.CohomologicalHeckeSystems.CohomologyEndomorphism₂, CategoryTheory.Functor.map_id]
  rfl

end ArtinGaloisProofs.HeckeCohomologyComparison
