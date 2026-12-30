import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamDifferential.ChevalleyEilenbergEquivariance
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Matrix
namespace ArtinGaloisProofs.drd
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

section build
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {σ : Representation ℂ (GL (Fin D.N) D.K) V} {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V}
  (hE : IsArchimedeanExtension D j σ ρi) (U : Subgroup (FiniteAdelicGL₁₁ D))

theorem ext_dual {v w : V} (h : ∀ ℓ : Module.Dual ℂ V, ℓ v = ℓ w) : v = w :=
  (Module.evalEquiv ℂ V).injective (LinearMap.ext fun ℓ => h ℓ)

def cF {n : ℕ} (ω : Alt D V n) (hω : ω ∈ Om D j ρi U n) (X : Fin (n + 1) → ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) :
    Module.Dual ℂ (Module.Dual ℂ V) where
  toFun ℓ := diagonalChevalleyEilenbergValue D j ρi n ω X ℓ x
  map_add' ℓ ℓ' := chevalleyEilenbergValue_add_dual D j hE ω hω X ℓ ℓ' x
  map_smul' c ℓ := chevalleyEilenbergValue_smul_dual D j hE ω hω X c ℓ x

def dv {n : ℕ} (ω : Alt D V n) (hω : ω ∈ Om D j ρi U n) (X : Fin (n + 1) → ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) : V :=
  (Module.evalEquiv ℂ V).symm (cF D j hE U ω hω X x)

theorem dual_dv_eq_chevalleyEilenbergValue {n : ℕ} (ω : Alt D V n) (hω : ω ∈ Om D j ρi U n) (X : Fin (n + 1) → ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N)
    (ℓ : Module.Dual ℂ V) : ℓ (dv D j hE U ω hω X x) = diagonalChevalleyEilenbergValue D j ρi n ω X ℓ x := by
  have := LinearEquiv.apply_symm_apply (Module.evalEquiv ℂ V) (cF D j hE U ω hω X x)
  have h2 := congrArg (fun φ : Module.Dual ℂ (Module.Dual ℂ V) => φ ℓ) this
  exact h2

def dA {n : ℕ} (ω : Alt D V n) (hω : ω ∈ Om D j ρi U n) : Alt D V (n + 1) where
  toFun X := fun x => dv D j hE U ω hω X x
  map_update_add' X i a b := by
    funext x; refine ext_dual fun ℓ => ?_
    simp only [Pi.add_apply, map_add, dual_dv_eq_chevalleyEilenbergValue, ← cA_apply_eq_chevalleyEilenbergValue D j hE ω hω]
    rw [AlternatingMap.map_update_add]
  map_update_smul' X i c a := by
    funext x; refine ext_dual fun ℓ => ?_
    simp only [Pi.smul_apply, map_smul, dual_dv_eq_chevalleyEilenbergValue, ← cA_apply_eq_chevalleyEilenbergValue D j hE ω hω, smul_eq_mul]
    rw [AlternatingMap.map_update_smul, smul_eq_mul]
  map_eq_zero_of_eq' X i i' h hne := by
    funext x; refine ext_dual fun ℓ => ?_
    simp only [Pi.zero_apply, map_zero, dual_dv_eq_chevalleyEilenbergValue, ← cA_apply_eq_chevalleyEilenbergValue D j hE ω hω]
    exact AlternatingMap.map_eq_zero_of_eq _ X h hne

theorem dual_apply_dA_eq_ceR {n : ℕ} (ω : Alt D V n) (hω : ω ∈ Om D j ρi U n) (X : Fin (n + 1) → ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N)
    (ℓ : Module.Dual ℂ V) : ℓ (dA D j hE U ω hω X x) = diagonalChevalleyEilenbergValue D j ρi n ω X ℓ x := dual_dv_eq_chevalleyEilenbergValue D j hE U ω hω X x ℓ

theorem dA_mem_Om_succ {n : ℕ} (ω : Alt D V n) (hω : ω ∈ Om D j ρi U n) : dA D j hE U ω hω ∈ Om D j ρi U (n + 1) := by
  refine ⟨fun X hX => ?_, fun X ℓ => ?_, fun X u hu h x hh => ?_, fun κ hκ h hh X x => ?_⟩
  · funext x; refine ext_dual fun ℓ => ?_
    rw [dual_apply_dA_eq_ceR, Pi.zero_apply, map_zero]
    exact chevalleyEilenbergValue_eq_zero_of_compact_arg D j hE ω hω X hX ℓ x
  · have := smooth_ceR D j hE ω hω X ℓ
    simpa only [dual_apply_dA_eq_ceR] using this
  · refine ext_dual fun ℓ => ?_
    rw [dual_apply_dA_eq_ceR, dual_apply_dA_eq_ceR]
    exact chevalleyEilenbergValue_mul_finitePart D j ω hω X ℓ x u hu h hh
  · refine ext_dual fun ℓ => ?_
    rw [dual_apply_dA_eq_ceR, ← LinearMap.comp_apply, dual_apply_dA_eq_ceR]
    exact chevalleyEilenbergValue_adjoint_equivariant D j ω hω κ hκ h hh X ℓ x

def formDifferentialFun (n : ℕ) (ω : Om D j ρi U n) : Om D j ρi U (n + 1) :=
  ⟨dA D j hE U (ω : Alt D V n) ω.property, dA_mem_Om_succ D j hE U _ ω.property⟩

theorem dLf_val (n : ℕ) (ω : Om D j ρi U n) :
    ((formDifferentialFun D j hE U n ω : Om D j ρi U (n + 1)) : Alt D V (n + 1)) = dA D j hE U (ω : Alt D V n) ω.property := rfl

theorem dLf_spec (n : ℕ) (ω : Om D j ρi U n) (X : Fin (n + 1) → ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) (ℓ : Module.Dual ℂ V) :
    ℓ (((formDifferentialFun D j hE U n ω : Om D j ρi U (n + 1)) : Alt D V (n + 1)) X x) = diagonalChevalleyEilenbergValue D j ρi n (ω : Alt D V n) X ℓ x := by
  rw [dLf_val]
  exact dual_apply_dA_eq_ceR D j hE U _ ω.property X x ℓ

theorem dLf_add (n : ℕ) (ω ω' : Om D j ρi U n) :
    formDifferentialFun D j hE U n (ω + ω') = formDifferentialFun D j hE U n ω + formDifferentialFun D j hE U n ω' := by
    apply Subtype.ext
    rw [Submodule.coe_add, dLf_val, dLf_val, dLf_val]
    refine AlternatingMap.ext fun X => funext fun x => ext_dual fun ℓ => ?_
    rw [AlternatingMap.add_apply, Pi.add_apply, map_add, dual_apply_dA_eq_ceR, dual_apply_dA_eq_ceR, dual_apply_dA_eq_ceR]
    have hs : ∀ (X' : Fin n → ComplexLieAlgebraCoordinates D) y, ((ω + ω' : Om D j ρi U n) : Alt D V n) X' y =
        (ω : Alt D V n) X' y + (ω' : Alt D V n) X' y := fun X' y => by
      rw [Submodule.coe_add, AlternatingMap.add_apply, Pi.add_apply]
    have := chevalleyEilenbergValue_add_form D j hE (ω : Alt D V n) (ω' : Alt D V n) _ ω.2 ω'.2 hs X ℓ x
    convert this using 2

theorem dLf_smul (n : ℕ) (c : ℂ) (ω : Om D j ρi U n) :
    formDifferentialFun D j hE U n (c • ω) = c • formDifferentialFun D j hE U n ω := by
    apply Subtype.ext
    rw [Submodule.coe_smul, dLf_val, dLf_val]
    refine AlternatingMap.ext fun X => funext fun x => ext_dual fun ℓ => ?_
    rw [AlternatingMap.smul_apply, Pi.smul_apply, map_smul, dual_apply_dA_eq_ceR, dual_apply_dA_eq_ceR, smul_eq_mul]
    have hs : ∀ (X' : Fin n → ComplexLieAlgebraCoordinates D) y, ((c • ω : Om D j ρi U n) : Alt D V n) X' y = c • (ω : Alt D V n) X' y :=
      fun X' y => by rw [Submodule.coe_smul, AlternatingMap.smul_apply, Pi.smul_apply]
    have := chevalleyEilenbergValue_smul_form D j hE c (ω : Alt D V n) _ ω.2 hs X ℓ x
    convert this using 2

def dL (n : ℕ) : Om D j ρi U n →ₗ[ℂ] Om D j ρi U (n + 1) where
  toFun ω := formDifferentialFun D j hE U n ω
  map_add' ω ω' := dLf_add D j hE U n ω ω'
  map_smul' c ω := dLf_smul D j hE U n c ω

theorem dual_apply_dL_eq_ceR (n : ℕ) (ω : Om D j ρi U n) (X : Fin (n + 1) → ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) (ℓ : Module.Dual ℂ V) :
    ℓ (((dL D j hE U n ω : Om D j ρi U (n + 1)) : Alt D V (n + 1)) X x) = diagonalChevalleyEilenbergValue D j ρi n (ω : Alt D V n) X ℓ x := by
  rw [show dL D j hE U n ω = formDifferentialFun D j hE U n ω from rfl]
  exact dLf_spec D j hE U n ω X x ℓ

theorem dL_differentialFormsRep_comm (n : ℕ) (γ : GL (Fin D.N) D.K) (ω : Om D j ρi U n) :
    dL D j hE U n (DifferentialFormsRep D j ρi U n γ ω) = DifferentialFormsRep D j ρi U (n + 1) γ (dL D j hE U n ω) := by
  apply Subtype.ext; ext X x; refine ext_dual fun ℓ => ?_
  rw [dual_apply_dL_eq_ceR]
  show diagonalChevalleyEilenbergValue D j ρi n (ArtinGalois.HarmonicFormComparison.RationalLeftTranslation D (V := V) n γ ω) X ℓ x = ℓ ((dL D j hE U n ω : Alt D V (n + 1)) X ((rationalPointsToAdelic D γ)⁻¹ * x))
  rw [dual_apply_dL_eq_ceR, chevalleyEilenbergValue_leftTranslate]

end build

end ArtinGaloisProofs.drd
