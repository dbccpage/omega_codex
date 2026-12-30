import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.DifferentialSquareZero
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.DeRhamDifferentialSquare
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison

variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem diffAt {F : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsSmoothAtInfinity₂ D j F) (x : RamanujanSelberg.G D.K D.N) :
    DifferentiableAt ℝ (fun Y : RealLieAlgebraCoordinates D j => F (x * ex D j Y)) 0 :=
  ((hF x).differentiable (by simp)).differentiableAt

theorem realDeriv_add_of_smooth {F G : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsSmoothAtInfinity₂ D j F) (hG : IsSmoothAtInfinity₂ D j G) (Y : RealLieAlgebraCoordinates D j) (x : RamanujanSelberg.G D.K D.N) :
    rightDerivative₃ D j (F + G) Y x = rightDerivative₃ D j F Y x + rightDerivative₃ D j G Y x := by
  unfold rightDerivative₃
  have e : (fun Y' : RealLieAlgebraCoordinates D j => (F + G) (x * ex D j Y')) =
      (fun Y' => F (x * ex D j Y')) + (fun Y' => G (x * ex D j Y')) := rfl
  rw [e, fderiv_add (diffAt D j hF x) (diffAt D j hG x)]
  rfl

theorem dR_smul_fun {F : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsSmoothAtInfinity₂ D j F) (c : ℂ) (Y : RealLieAlgebraCoordinates D j) (x : RamanujanSelberg.G D.K D.N) :
    rightDerivative₃ D j (c • F) Y x = c * rightDerivative₃ D j F Y x := by
  unfold rightDerivative₃
  have e : (fun Y' : RealLieAlgebraCoordinates D j => (c • F) (x * ex D j Y')) = c • (fun Y' => F (x * ex D j Y')) := rfl
  rw [e, fderiv_const_smul (diffAt D j hF x) c]
  rfl

theorem complexDeriv_add_of_smooth {F G : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsSmoothAtInfinity₂ D j F) (hG : IsSmoothAtInfinity₂ D j G) (Z : ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) :
    dC D j (F + G) Z x = dC D j F Z x + dC D j G Z x := by
  unfold dC; rw [realDeriv_add_of_smooth D j hF hG, realDeriv_add_of_smooth D j hF hG]; ring

theorem complexDeriv_smul_of_smooth {F : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsSmoothAtInfinity₂ D j F) (c : ℂ) (Z : ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) :
    dC D j (c • F) Z x = c * dC D j F Z x := by
  unfold dC; rw [dR_smul_fun D j hF, dR_smul_fun D j hF]; ring

theorem smooth_pi_add {F G : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsSmoothAtInfinity₂ D j F) (hG : IsSmoothAtInfinity₂ D j G) : IsSmoothAtInfinity₂ D j (F + G) :=
  fun x => (hF x).add (hG x)

theorem smooth_smul_adelic {F : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsSmoothAtInfinity₂ D j F) (c : ℂ) : IsSmoothAtInfinity₂ D j (c • F) :=
  fun x => (hF x).const_smul c

theorem smooth_zero_adelic : IsSmoothAtInfinity₂ D j (0 : RamanujanSelberg.G D.K D.N → ℂ) := fun _ => contDiff_const

def LinearSmoothFunctions (V : Type) [AddCommGroup V] [Module ℂ V] :
    Submodule ℂ (Module.Dual ℂ V →ₗ[ℂ] (RamanujanSelberg.G D.K D.N → ℂ)) where
  carrier := {φ | ∀ ℓ, IsSmoothAtInfinity₂ D j (φ ℓ)}
  add_mem' ha hb ℓ := smooth_pi_add D j (ha ℓ) (hb ℓ)
  zero_mem' ℓ := smooth_zero_adelic D j
  smul_mem' c φ h ℓ := smooth_smul_adelic D j (h ℓ) c

def bracketBilinearMap : ComplexLieAlgebraCoordinates D →ₗ[ℂ] ComplexLieAlgebraCoordinates D →ₗ[ℂ] ComplexLieAlgebraCoordinates D :=
  LinearMap.mk₂ ℂ (complexLieBracket D)
    (fun X X' Y => by funext ι; simp [complexLieBracket, add_mul, mul_add]; abel)
    (fun c X Y => by funext ι; simp [complexLieBracket, smul_sub])
    (fun X Y Y' => by funext ι; simp [complexLieBracket, add_mul, mul_add]; abel)
    (fun c X Y => by funext ι; simp [complexLieBracket, smul_sub])

theorem bracketBilinearMap_apply (X Y : ComplexLieAlgebraCoordinates D) : bracketBilinearMap D X Y = complexLieBracket D X Y := rfl

theorem bracketBilinearMap_antisymm (X Y : ComplexLieAlgebraCoordinates D) : bracketBilinearMap D X Y = -bracketBilinearMap D Y X := by
  funext ι; simp [bracketBilinearMap_apply, complexLieBracket]

theorem bracketBilinearMap_jacobi (X Y Z : ComplexLieAlgebraCoordinates D) :
    bracketBilinearMap D (bracketBilinearMap D X Y) Z + bracketBilinearMap D (bracketBilinearMap D Y Z) X + bracketBilinearMap D (bracketBilinearMap D Z X) Y = 0 := by
  funext ι; simp only [bracketBilinearMap_apply, complexLieBracket, Pi.add_apply, Pi.zero_apply]; noncomm_ring

section act
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem sm (φ : LinearSmoothFunctions D j V) (ℓ : Module.Dual ℂ V) : IsSmoothAtInfinity₂ D j ((φ : Module.Dual ℂ V →ₗ[ℂ] _) ℓ) := φ.2 ℓ

variable (hAn : LieDerivativeLinearCommutator) (lz : ComplexLieAlgebraCoordinates D → Module.Dual ℂ V → Module.Dual ℂ V)
  (lzA : ∀ Z ℓ ℓ', lz Z (ℓ + ℓ') = lz Z ℓ + lz Z ℓ') (lzS : ∀ Z (c : ℂ) ℓ, lz Z (c • ℓ) = c • lz Z ℓ)

def lieActionLinearSmooth (Z : ComplexLieAlgebraCoordinates D) (φ : LinearSmoothFunctions D j V) : LinearSmoothFunctions D j V :=
  ⟨{ toFun := fun ℓ => dC D j ((φ : Module.Dual ℂ V →ₗ[ℂ] _) ℓ) Z + (φ : Module.Dual ℂ V →ₗ[ℂ] _) (lz Z ℓ)
     map_add' := fun ℓ ℓ' => by
       funext x
       simp only [map_add, Pi.add_apply, lzA]
       rw [complexDeriv_add_of_smooth D j (sm D j φ ℓ) (sm D j φ ℓ')]; ring
     map_smul' := fun c ℓ => by
       funext x
       simp only [map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, lzS]
       rw [complexDeriv_smul_of_smooth D j (sm D j φ ℓ)]; ring },
   fun ℓ => smooth_pi_add D j (hAn D j _ (sm D j φ ℓ) Z Z).1 (sm D j φ _)⟩

theorem lieActionLinearSmooth_apply (Z : ComplexLieAlgebraCoordinates D) (φ : LinearSmoothFunctions D j V) (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) :
    (lieActionLinearSmooth D j hAn lz lzA lzS Z φ).1 ℓ x = dC D j (φ.1 ℓ) Z x + φ.1 (lz Z ℓ) x := rfl

variable (lzAZ : ∀ Z Z' ℓ, lz (Z + Z') ℓ = lz Z ℓ + lz Z' ℓ) (lzSZ : ∀ (c : ℂ) Z ℓ, lz (c • Z) ℓ = c • lz Z ℓ)

def aL : ComplexLieAlgebraCoordinates D →ₗ[ℂ] LinearSmoothFunctions D j V →ₗ[ℂ] LinearSmoothFunctions D j V :=
  LinearMap.mk₂ ℂ (lieActionLinearSmooth D j hAn lz lzA lzS)
    (fun Z Z' φ => Subtype.ext (LinearMap.ext fun ℓ => funext fun x => by
      simp only [lieActionLinearSmooth_apply, Submodule.coe_add, LinearMap.add_apply, Pi.add_apply, lzAZ, map_add]
      rw [(hAn D j _ (sm D j φ ℓ) Z Z').2.1 x]; ring))
    (fun c Z φ => Subtype.ext (LinearMap.ext fun ℓ => funext fun x => by
      simp only [lieActionLinearSmooth_apply, Submodule.coe_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, lzSZ,
        map_smul]
      rw [(hAn D j _ (sm D j φ ℓ) Z Z).2.2.1 c x]; ring))
    (fun Z φ ψ => Subtype.ext (LinearMap.ext fun ℓ => funext fun x => by
      simp only [lieActionLinearSmooth_apply, Submodule.coe_add, LinearMap.add_apply, Pi.add_apply]
      rw [complexDeriv_add_of_smooth D j (sm D j φ ℓ) (sm D j ψ ℓ)]; ring))
    (fun c Z φ => Subtype.ext (LinearMap.ext fun ℓ => funext fun x => by
      simp only [lieActionLinearSmooth_apply, Submodule.coe_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
      rw [complexDeriv_smul_of_smooth D j (sm D j φ ℓ)]; ring))

theorem aL_apply_eq_complexDeriv_add (Z : ComplexLieAlgebraCoordinates D) (φ : LinearSmoothFunctions D j V) (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) :
    (aL D j hAn lz lzA lzS lzAZ lzSZ Z φ).1 ℓ x = dC D j (φ.1 ℓ) Z x + φ.1 (lz Z ℓ) x := rfl

theorem aL_commutator_eq_aL_brkL (lzB : ∀ X Y ℓ, lz Y (lz X ℓ) - lz X (lz Y ℓ) = lz (complexLieBracket D X Y) ℓ) (X Y : ComplexLieAlgebraCoordinates D) (φ : LinearSmoothFunctions D j V) :
    aL D j hAn lz lzA lzS lzAZ lzSZ X (aL D j hAn lz lzA lzS lzAZ lzSZ Y φ) -
      aL D j hAn lz lzA lzS lzAZ lzSZ Y (aL D j hAn lz lzA lzS lzAZ lzSZ X φ) =
      aL D j hAn lz lzA lzS lzAZ lzSZ (bracketBilinearMap D X Y) φ := by
  refine Subtype.ext (LinearMap.ext fun ℓ => funext fun x => ?_)
  simp only [Submodule.coe_sub, LinearMap.sub_apply, Pi.sub_apply, aL_apply_eq_complexDeriv_add, bracketBilinearMap_apply]
  have e : ∀ Z, (aL D j hAn lz lzA lzS lzAZ lzSZ Z φ).1 ℓ = dC D j (φ.1 ℓ) Z + φ.1 (lz Z ℓ) := fun _ => rfl
  rw [e, e, complexDeriv_add_of_smooth D j (hAn D j _ (sm D j φ ℓ) Y Y).1 (sm D j φ _),
    complexDeriv_add_of_smooth D j (hAn D j _ (sm D j φ ℓ) X X).1 (sm D j φ _)]
  have h1 := (hAn D j _ (sm D j φ ℓ) X Y).2.2.2 x
  have h2 : φ.1 (lz Y (lz X ℓ)) x - φ.1 (lz X (lz Y ℓ)) x = φ.1 (lz (complexLieBracket D X Y) ℓ) x := by
    rw [← lzB, map_sub]; rfl
  linear_combination h1 + h2

end act

end ArtinGaloisProofs.DeRhamDifferentialSquare
