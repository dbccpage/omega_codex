import Gln.ArtinConjecture.GaloisFields.Statements.LocalModels.SummandComplex
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.LocalOperators
import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.HeckeOperators
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.AdelicExtension
import Gln.ArtinConjecture.GaloisFields.Families.FactorPermutation.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OperatorUniqueness
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
variable {B : Base} {D : Datum B} {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

theorem ext_fn {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} {ψ ψ' : FuR D U ρ ⟶ FuR D U ρ}
    (h : ∀ f g, (Rep.fn D ψ f).1 g = (Rep.fn D ψ' f).1 g) : ψ = ψ' := by
  refine Rep.hom_ext (DFunLike.ext _ _ fun x => ?_)
  apply Subtype.ext
  funext g
  exact h x g

theorem reps (n cc : ℕ) (t : FiniteAdelicGL₁₁ D) :
    ∃ Rs : Finset (FiniteAdelicGL₁₁ D), IsReps D (LevelSubgroup D n cc) t Rs ∧ ∀ x ∈ Rs, x * t⁻¹ ∈ LevelSubgroup D n cc := by
  obtain ⟨-, hopn, hcomp⟩ := ArtinGaloisProofs.LevelSubgroupCompactOpen.main D n cc
  exact repsEx_holds B D _ hopn hcomp t

theorem isDoubleCosetOperatorOnReps_unique {n cc : ℕ} {ρ : Representation R (LevelSubgroup D n cc) M} {t : FiniteAdelicGL₁₁ D} {A : M →ₗ[R] M}
    {ψ ψ' : FuR D (LevelSubgroup D n cc) ρ ⟶ FuR D (LevelSubgroup D n cc) ρ}
    (h : IsDoubleCosetOperatorOnReps D (LevelSubgroup D n cc) ρ t A ψ) (h' : IsDoubleCosetOperatorOnReps D (LevelSubgroup D n cc) ρ t A ψ') : ψ = ψ' := by
  obtain ⟨Rs, hR, hT⟩ := reps n cc t
  exact ext_fn fun f g => (h Rs hR hT f g).trans (h' Rs hR hT f g).symm

theorem isDoubleCosetOperator_unique {n cc : ℕ} {ρ : Representation R (LevelSubgroup D n cc) M} {t : FiniteAdelicGL₁₁ D} {m : FiniteAdelicGL₁₁ D → M →ₗ[R] M}
    {ψ ψ' : FuR D (LevelSubgroup D n cc) ρ ⟶ FuR D (LevelSubgroup D n cc) ρ}
    (h : IsDoubleCosetOperator D (LevelSubgroup D n cc) ρ t m ψ) (h' : IsDoubleCosetOperator D (LevelSubgroup D n cc) ρ t m ψ') : ψ = ψ' := by
  obtain ⟨Rs, hR, -⟩ := reps n cc t
  exact ext_fn fun f g => (h Rs hR f g).trans (h' Rs hR f g).symm

theorem pos_unique {n cc : ℕ} {ρ : Representation R (LevelSubgroup D n cc) M} {m : FiniteAdelicGL₁₁ D → M →ₗ[R] M}
    {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) (k : ℕ) {ψ ψ' : FuR D (LevelSubgroup D n cc) ρ ⟶ FuR D (LevelSubgroup D n cc) ρ}
    (h : IsPosK D (LevelSubgroup D n cc) ρ w k m ψ) (h' : IsPosK D (LevelSubgroup D n cc) ρ w k m ψ') : ψ = ψ' := by
  obtain ⟨i, hi⟩ := ArtinGaloisProofs.AuxiliaryPlaceOperator.rn_above hw
  obtain ⟨e, he⟩ := (eUnif_holds B D i n w hi).1
  obtain ⟨t, ht⟩ := ArtinGaloisProofs.GaloisPOperator.loc_diag w
    (fun j' : Fin D.N => if j'.val < k then (if Str D w then e (D.unif i n) else (e (D.unif i n))⁻¹) else 1)
    (fun j => by split_ifs <;> simp [ArtinGaloisProofs.AuxiliaryPlaceOperator.unif_ne e])
  exact isDoubleCosetOperator_unique (h n i hi e he t (by convert ht using 4)) (h' n i hi e he t (by convert ht using 4))

theorem top_unique {n cc : ℕ} {ρ : Representation R (LevelSubgroup D n cc) M} {w : RamanujanSelberg.Pl D.K} {i : ℕ}
    {ψ ψ' : FuR D (LevelSubgroup D n cc) ρ ⟶ FuR D (LevelSubgroup D n cc) ρ}
    (h : IsTop D (LevelSubgroup D n cc) ρ w i ψ) (h' : IsTop D (LevelSubgroup D n cc) ρ w i ψ') : ψ = ψ' := by
  obtain ⟨π, hπ⟩ := ArtinGaloisProofs.LevelGaloisStability.exists_unif w
  obtain ⟨t, ht⟩ := ArtinGaloisProofs.GaloisPOperator.loc_diag w (fun j : Fin D.N => if j.val < i then π else 1)
    (fun j => by split_ifs <;> simp [ArtinGaloisProofs.GaloisPOperator.unif_ne0 hπ])
  exact isDoubleCosetOperatorOnReps_unique (h π hπ t ht) (h' π hπ t ht)

theorem isInverseCentralHeckeOperator_unique {n cc : ℕ} {ρ : Representation R (LevelSubgroup D n cc) M} {w : RamanujanSelberg.Pl D.K}
    {ψ ψ' : FuR D (LevelSubgroup D n cc) ρ ⟶ FuR D (LevelSubgroup D n cc) ρ}
    (h : IsInverseCentralHeckeOperator D (LevelSubgroup D n cc) ρ w ψ) (h' : IsInverseCentralHeckeOperator D (LevelSubgroup D n cc) ρ w ψ') : ψ = ψ' := by
  obtain ⟨π, hπ⟩ := ArtinGaloisProofs.LevelGaloisStability.exists_unif w
  obtain ⟨t, ht⟩ := ArtinGaloisProofs.GaloisPOperator.loc_diag w (fun _ : Fin D.N => π⁻¹)
    (fun _ => inv_ne_zero (ArtinGaloisProofs.GaloisPOperator.unif_ne0 hπ))
  exact isDoubleCosetOperatorOnReps_unique (h π hπ t ht) (h' π hπ t ht)

theorem isUpOperator_unique {n cc : ℕ} {ρ : Representation R (LevelSubgroup D n cc) M} {w : RamanujanSelberg.Pl D.K} {π : w.adicCompletion D.K}
    {A : M →ₗ[R] M} {ψ ψ' : FuR D (LevelSubgroup D n cc) ρ ⟶ FuR D (LevelSubgroup D n cc) ρ}
    (h : IsUpOperator D (LevelSubgroup D n cc) ρ w π A ψ) (h' : IsUpOperator D (LevelSubgroup D n cc) ρ w π A ψ') : ψ = ψ' := by
  obtain ⟨t, ht⟩ := ArtinGaloisProofs.GaloisPOperator.loc_diag w (fun j => if j = lastIndex₂ D then 1 else if Str D w then π else π⁻¹)
    (fun j => by split_ifs <;> simp [ArtinGaloisProofs.GaloisPOperator.unif_ne0 h.1])
  exact isDoubleCosetOperatorOnReps_unique (h.2 t ht) (h'.2 t ht)

variable {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {cc : ℕ}

theorem isHeckeAlgebraOperator_unique {hh : RamifiedHeckeFunction D c W0}
    {ψ ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
    (h : IsHeckeAlgebraOperator D c W0 n 𝔞 cc hh ψ) (h' : IsHeckeAlgebraOperator D c W0 n 𝔞 cc hh ψ') : ψ = ψ' := by
  obtain ⟨Rs, h1, h2⟩ := ArtinGaloisProofs.CosetRepsScalarAction.reps_exists n cc hh
  exact ext_fn fun f g => (h Rs h1 h2 f g).trans (h' Rs h1 h2 f g).symm

theorem gal_unique {γ : AbsGaloisRat} {hγ : GalK D γ} {hγ' : GalK D γ⁻¹}
    {φ φ' : Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) ⟶
      FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
    (h : IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' φ) (h' : IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' φ') : φ = φ' := by
  obtain ⟨⟨a, ha⟩, -⟩ := adUniqEx_holds B D γ hγ
  obtain ⟨⟨P, hperm, hP⟩, -⟩ := permUniqEx_holds B D c W0 γ hγ
  refine Rep.hom_ext (DFunLike.ext _ _ fun x => ?_)
  apply Subtype.ext
  funext g
  obtain ⟨g0, rfl⟩ : ∃ g0, gA D a γ g0 = g := ⟨gA D a.symm γ g, ArtinGaloisProofs.GaloisOperatorOnForms.gA_gA_symm_apply a γ g⟩
  exact (h a P hP ha.1 ha.2 hperm x g0).trans (h' a P hP ha.1 ha.2 hperm x g0).symm

end ArtinGaloisProofs.OperatorUniqueness

theorem ArtinGalois.Fam.opPin_holds : ArtinGalois.Fam.OpPin := by
  unfold ArtinGalois.Fam.OpPin
  intro B D c W0 n 𝔞 cc _
  exact ⟨fun _ _ _ _ _ _ _ h h' => ArtinGaloisProofs.OperatorUniqueness.top_unique h h',
    fun _ _ _ _ h h' => ArtinGaloisProofs.OperatorUniqueness.isInverseCentralHeckeOperator_unique h h',
    fun _ _ _ h h' => ArtinGaloisProofs.OperatorUniqueness.isHeckeAlgebraOperator_unique h h',
    fun _ _ _ _ _ h h' => ArtinGaloisProofs.OperatorUniqueness.isUpOperator_unique h h',
    fun _ _ _ _ hw h h' => ArtinGaloisProofs.OperatorUniqueness.pos_unique hw _ h.2 h'.2,
    fun _ _ _ _ hw h h' => ArtinGaloisProofs.OperatorUniqueness.pos_unique hw _ h.2 h'.2,
    fun _ _ _ _ _ h h' => ArtinGaloisProofs.OperatorUniqueness.gal_unique h h'⟩
