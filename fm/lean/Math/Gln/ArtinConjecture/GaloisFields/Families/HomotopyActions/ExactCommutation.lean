import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.HomotopyActions.LocalHeckeTransport
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.PositiveMonoid
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.GaloisOperatorsLargeLevel
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.ComparisonAndCount
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.AdelicExtension
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaloisHeckeCommutation
open ArtinGalois.Fam ArtinGaloisProofs.DoubleCosetLeftReps
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
variable {B : Base} {D : Datum B}

section abs
variable {R G : Type} [CommRing R] [Group G] {A : Rep R G} {f : G →* G}

def CommAt (φ : Rep.res f A ⟶ A) (ψ ψ' : A ⟶ A) : Prop :=
  ∀ v, φ.hom.toLinearMap (ψ.hom.toLinearMap v) = ψ'.hom.toLinearMap (φ.hom.toLinearMap v)

theorem comm_abs (φ : Rep.res f A ⟶ A) (ψ ψ' : A ⟶ A) (h : CommAt φ ψ ψ') :
    (groupCohomology.cochainsFunctor R G).map ψ ≫ groupCohomology.cochainsMap f φ =
      groupCohomology.cochainsMap f φ ≫ (groupCohomology.cochainsFunctor R G).map ψ' := by
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  ext x g
  exact h (x fun k => f (g k))

theorem zero_abs (ψ ψ' : A ⟶ A) : CommAt (0 : Rep.res f A ⟶ A) ψ ψ' := fun _ =>
  (map_zero ψ'.hom.toLinearMap).symm

end abs

theorem unif_map {w w' : RamanujanSelberg.Pl D.K} (φ : w.adicCompletion D.K ≃+* w'.adicCompletion D.K) {π : w.adicCompletion D.K}
    (h : IsUnif π) : IsUnif (φ π) := by
  unfold IsUnif at h ⊢
  refine le_antisymm ?_ ?_
  · simpa using ArtinGaloisProofs.LevelGaloisStability.map_le_exp φ (y := π) (c := 1) (by simpa using h.le)
  · by_contra hh
    rw [not_le] at hh
    have h2 : Valued.v (φ π) ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := by
      rcases eq_or_ne (Valued.v (φ π)) 0 with h0 | h0
      · rw [h0]; exact zero_le'
      · rw [← WithZero.exp_log h0, WithZero.exp_lt_exp] at hh
        rw [← WithZero.exp_log h0, WithZero.exp_le_exp]; push_cast; omega
    have h3 := ArtinGaloisProofs.LevelGaloisStability.map_le_exp φ.symm h2
    rw [RingEquiv.symm_apply_apply, h, WithZero.exp_le_exp] at h3
    omega

section gal
variable {c : Coef B} {W0 : BasicWeightData D} {n cc : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {γ : AbsGaloisRat} {hγ : GalK D γ} {hγ' : GalK D γ⁻¹}

def GalGood (hγ : GalK D γ)
    (φ : Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) :
    Prop :=
  (IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' φ ∧ ∃ (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K)
      (P : AmbientWeightTensorSpace (WFb W0) →ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0)) (_ : ∀ x ∈ DescendedBasicLattice c W0, P x ∈ DescendedBasicLattice c W0),
      (∀ x : D.K, a (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x)) ∧ Continuous a ∧ IsPermV D W0 γ hγ P) ∨
    φ = 0

theorem gal_ex (hS : GalStabIn) (hcc : 1 ≤ cc)
    (hN : ∀ γ (hγ : GalK D γ) (hγ' : GalK D γ⁻¹), (∀ u ∈ LevelSubgroup D n cc, ∀ a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K,
      (∀ x : D.K, a (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x)) → gA D a γ u ∈ LevelSubgroup D n cc) →
      ∃ φ, IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' φ)
    (γ : AbsGaloisRat) (hγ' : GalK D γ⁻¹) :
    ∃ φ : Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc),
      ∀ hγ : GalK D γ, IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' φ ∧ GalGood hγ φ := by
  by_cases hd : ∃ (hγ : GalK D γ) (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K)
      (P : AmbientWeightTensorSpace (WFb W0) →ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0)) (_ : ∀ x ∈ DescendedBasicLattice c W0, P x ∈ DescendedBasicLattice c W0),
      (∀ x : D.K, a (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x)) ∧ Continuous a ∧ IsPermV D W0 γ hγ P
  · obtain ⟨hγ, hd⟩ := hd
    obtain ⟨φ, hφ⟩ := hN γ hγ hγ' (hS B D n cc γ hγ hcc)
    exact ⟨φ, fun _ => ⟨hφ, Or.inl ⟨hφ, hd⟩⟩⟩
  · exact ⟨0, fun hγ => ⟨fun a P hP h1 h2 h3 => absurd ⟨hγ, a, P, hP, h1, h2, h3⟩ hd, Or.inr rfl⟩⟩

theorem mv_data (hγ : GalK D γ) {a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K}
    (ha : ∀ x : D.K, a (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x)) (w : RamanujanSelberg.Pl D.K) :
    ∃ φ : w.adicCompletion D.K ≃+* (mvF (D := D) γ w).adicCompletion D.K, ∀ g, a g (mvF (D := D) γ w) = φ (g w) := by
  obtain ⟨w', φ, hφ⟩ := place_to a w
  obtain rfl := mvF_eq (rel_place a φ hφ hγ ha)
  exact ⟨φ, hφ⟩

theorem mv_In (hγ : GalK D γ) (w : RamanujanSelberg.Pl D.K) (Z : Set (RamanujanSelberg.Pl D.F)) : D.LiesAbovePlaceSet₂ Z (mvF (D := D) γ w) ↔ D.LiesAbovePlaceSet₂ Z w := by
  obtain ⟨a, ha, -⟩ := (adUniqEx_holds B D γ hγ).1
  obtain ⟨w', φ, hφ⟩ := place_to a w
  have hr := rel_place a φ hφ hγ ha
  rw [mvF_eq hr]
  exact ArtinGaloisProofs.LevelGaloisStability.In_iff hr Z

theorem gal_comm {φ : Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
    (hG : GalGood hγ φ) {w : RamanujanSelberg.Pl D.K} {t0 : GL (Fin D.N) (w.adicCompletion D.K)}
    {ψ ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
    (h : IsLocalDoubleCosetOperator w t0 ψ)
    (h' : ∀ e : w.adicCompletion D.K ≃+* (mvF (D := D) γ w).adicCompletion D.K, IsLocalDoubleCosetOperator (mvF (D := D) γ w) (sig e γ t0) ψ') :
    CommAt φ ψ ψ' := by
  rcases hG with ⟨hφ, a, P, hP, ha, hac, hPV⟩ | rfl
  · intro v
    obtain ⟨e, he⟩ := mv_data hγ ha w
    have E := hφ a P hP ha hac hPV
    obtain ⟨R0, h0, -⟩ := exists_reps t0
    refine Subtype.ext (funext fun g => ?_)
    rw [← ArtinGaloisProofs.GaloisOperatorOnForms.gA_gA_symm_apply a γ g]
    generalize gA D a.symm γ g = g
    rw [E]
    change LinearMap.baseChange _ _ ((Rep.fn D ψ v).1 g) = (Rep.fn D ψ' (φ.hom.toLinearMap v)).1 (gA D a γ g)
    rw [h R0 h0 v g, h' e _ (sig_reps e h0) _ _, Finset.sum_image fun x _ y _ hxy => sig_inj e hxy, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← gA_loc_eq_loc_sig a e he, ← map_mul, E]
  · exact zero_abs ψ ψ'

theorem cochains_comm {φ : Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
    {ψ ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
    (h : CommAt φ ψ ψ') :
    cochainMapOfHom D ψ ≫ galMapI D c W0 n 𝔞 cc γ hγ' φ = galMapI D c W0 n 𝔞 cc γ hγ' φ ≫ cochainMapOfHom D ψ' := by
  unfold galMapI cochainMapOfHom
  exact comm_abs φ ψ ψ' h

end gal

end ArtinGaloisProofs.GaloisHeckeCommutation
