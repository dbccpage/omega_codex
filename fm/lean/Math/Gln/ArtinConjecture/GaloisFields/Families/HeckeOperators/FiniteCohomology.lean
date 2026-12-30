import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.FiniteIndexDescent
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.TorsionFreeSubgroup
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.Part02
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FinitelyGenerated
set_option autoImplicit false
open CategoryTheory ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedOperatorsCommute

theorem finite_homology {K : Type} [Field K] {X Y : CochainComplex (ModuleCat.{0} K) ℕ}
    (e : HomotopyEquiv X Y) (i : ℕ) (hY : Module.Finite K (Y.X i)) : Module.Finite K (X.homology i) := by
  have h1 : Module.Finite K (Y.cycles i) :=
    Module.Finite.of_injective (Y.iCycles i).hom ((ModuleCat.mono_iff_injective _).1 inferInstance)
  have h2 : Module.Finite K (Y.homology i) :=
    Module.Finite.of_surjective (Y.homologyπ i).hom ((ModuleCat.epi_iff_surjective _).1 inferInstance)
  exact Module.Finite.equiv (e.toHomologyIso i).toLinearEquiv.symm

section gen
variable {B : Base} {D : Datum B} {K M : Type} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
variable (U : Subgroup (FiniteAdelicGL₁₁ D)) (V : Subgroup U) (ρ : Representation K U M)

def avg [Fintype (U ⧸ V)] : (U ⧸ V → M) →ₗ[K] M :=
  ((Fintype.card (U ⧸ V) : K)⁻¹) • ∑ x : U ⧸ V, LinearMap.proj x

omit [CharZero K] in
theorem avg_apply [Fintype (U ⧸ V)] (F : U ⧸ V → M) :
    avg (K := K) U V F = ((Fintype.card (U ⧸ V) : K)⁻¹) • ∑ x : U ⧸ V, F x := by
  simp [avg, LinearMap.sum_apply]

theorem avg_comm [Fintype (U ⧸ V)] (u : U) (F : U ⧸ V → M) :
    avg (K := K) U V (ArtinGaloisProofs.CohomologyFiniteIndex.wRep U V ρ u F) = ρ u (avg (K := K) U V F) := by
  rw [avg_apply, avg_apply, map_smul, map_sum]
  simp only [ArtinGaloisProofs.CohomologyFiniteIndex.wRep_apply]
  congr 1
  exact Fintype.sum_equiv (MulAction.toPerm u⁻¹) _ _ (fun x => rfl)

theorem avg_cst [Fintype (U ⧸ V)] (x : M) : avg (K := K) U V (ArtinGaloisProofs.CohomologyFiniteIndex.cst (R := K) U V x) = x := by
  have e : ∀ a : U ⧸ V, ArtinGaloisProofs.CohomologyFiniteIndex.cst (R := K) (M := M) U V x a = x := fun a => rfl
  rw [avg_apply]
  simp only [e, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

end gen

theorem finite_level {B : Base} (D : Datum B) (n cc : ℕ) (hcc : 1 ≤ cc) {K : Type} [Field K] [CharZero K]
    (i : ℕ) (M : Type) [AddCommGroup M] [Module K M] [Module.Finite K M] (ρ : Representation K (LevelSubgroup D n cc) M) :
    Module.Finite K (groupCohomology (Rep.of (EquivariantFunctionsRep D (LevelSubgroup D n cc) ρ)) i) := by
  obtain ⟨V, hV, hTF, hO, hC⟩ := ArtinGaloisProofs.CohomologyFiniteIndex.exists_sub D n cc hcc
  let : Fintype (LevelSubgroup D n cc ⧸ V) := Fintype.ofFinite _
  have hlvl : Module.Finite K
      (groupCohomology (Rep.of (EquivariantFunctionsRep D (ArtinGaloisProofs.CohomologyFiniteIndex.lvl (LevelSubgroup D n cc) V) (ArtinGaloisProofs.CohomologyFiniteIndex.rRep (LevelSubgroup D n cc) V ρ))) i) := by
    obtain ⟨Y, top, -, hY, ⟨e⟩⟩ := ArtinGalois.Fam.lem5A_holds B D (ArtinGaloisProofs.CohomologyFiniteIndex.lvl (LevelSubgroup D n cc) V)
      (ArtinGaloisProofs.CohomologyFiniteIndex.rRep (LevelSubgroup D n cc) V ρ) hTF hO hC
    refine finite_homology e i ?_
    obtain ⟨r, s, t, hts⟩ := hY i
    exact Module.Finite.of_injective s (Function.LeftInverse.injective (g := t) fun x => LinearMap.congr_fun hts x)
  let a := ArtinGaloisProofs.CohomologyFiniteIndex.functionRepHom (LevelSubgroup D n cc) ρ (ArtinGaloisProofs.CohomologyFiniteIndex.wRep (LevelSubgroup D n cc) V ρ) (ArtinGaloisProofs.CohomologyFiniteIndex.cst (R := K) (LevelSubgroup D n cc) V)
    (ArtinGaloisProofs.CohomologyFiniteIndex.cst_comm (LevelSubgroup D n cc) V ρ) ≫ (ArtinGaloisProofs.CohomologyFiniteIndex.shapiroIso (LevelSubgroup D n cc) V ρ).hom
  let b := (ArtinGaloisProofs.CohomologyFiniteIndex.shapiroIso (LevelSubgroup D n cc) V ρ).inv ≫
    ArtinGaloisProofs.CohomologyFiniteIndex.functionRepHom (LevelSubgroup D n cc) (ArtinGaloisProofs.CohomologyFiniteIndex.wRep (LevelSubgroup D n cc) V ρ) ρ (avg (K := K) (LevelSubgroup D n cc) V)
      (avg_comm (LevelSubgroup D n cc) V ρ)
  have hab : a ≫ b = 𝟙 _ := by
    simp only [a, b, Category.assoc, Iso.hom_inv_id_assoc]
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext g
    exact avg_cst (LevelSubgroup D n cc) V _
  let F := groupCohomology.functor K (GL (Fin D.N) D.K) i
  have hF : F.map a ≫ F.map b = 𝟙 _ := by rw [← F.map_comp, hab, F.map_id]
  have : Module.Finite K
      (F.obj (Rep.of (EquivariantFunctionsRep D (ArtinGaloisProofs.CohomologyFiniteIndex.lvl (LevelSubgroup D n cc) V) (ArtinGaloisProofs.CohomologyFiniteIndex.rRep (LevelSubgroup D n cc) V ρ)))) := hlvl
  exact Module.Finite.of_injective (F.map a).hom
    (Function.LeftInverse.injective (g := (F.map b).hom) fun x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hF) x)

end ArtinGaloisProofs.TwistedOperatorsCommute
