import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamSquareZero.SmoothFunctionModule
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.DeRhamDifferentialSquare
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison

variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]

def Ψ0 : (RamanujanSelberg.G D.K D.N → V) →ₗ[ℂ] (Module.Dual ℂ V →ₗ[ℂ] (RamanujanSelberg.G D.K D.N → ℂ)) where
  toFun f :=
    { toFun := fun ℓ x => ℓ (f x)
      map_add' := fun ℓ ℓ' => by funext x; simp
      map_smul' := fun c ℓ => by funext x; simp }
  map_add' f g := by ext ℓ x; simp
  map_smul' c f := by ext ℓ x; simp

variable (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (U : Subgroup (FiniteAdelicGL₁₁ D))

def tw (k : ℕ) (ω : Om D j ρi U k) : ComplexLieAlgebraCoordinates D [⋀^Fin k]→ₗ[ℂ] LinearSmoothFunctions D j V :=
  ((Ψ0 D (V := V)).compAlternatingMap (ω : Alt D V k)).codRestrict (LinearSmoothFunctions D j V) (fun X ℓ => ω.2.2.1 X ℓ)

theorem tw_apply (k : ℕ) (ω : Om D j ρi U k) (X : Fin k → ComplexLieAlgebraCoordinates D) (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) :
    (tw D j ρi U k ω X).1 ℓ x = ℓ ((ω : Alt D V k) X x) := rfl

def ev (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) : LinearSmoothFunctions D j V →ₗ[ℂ] ℂ where
  toFun φ := φ.1 ℓ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tw_differential_eq_chevalleyEilenbergValue (hAn : LieDerivativeLinearCommutator) (lz : ComplexLieAlgebraCoordinates D → Module.Dual ℂ V → Module.Dual ℂ V)
    (lzA : ∀ Z ℓ ℓ', lz Z (ℓ + ℓ') = lz Z ℓ + lz Z ℓ') (lzS : ∀ Z (c : ℂ) ℓ, lz Z (c • ℓ) = c • lz Z ℓ)
    (lzAZ : ∀ Z Z' ℓ, lz (Z + Z') ℓ = lz Z ℓ + lz Z' ℓ) (lzSZ : ∀ (c : ℂ) Z ℓ, lz (c • Z) ℓ = c • lz Z ℓ)
    (hlz : ∀ Z ℓ v, dRho D ρi Z v ℓ = lz Z ℓ v)
    (d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1)) (hce : IsChevalleyEilenbergOnForms D j ρi U d) (n : ℕ) (ω : Om D j ρi U n)
    (X : Fin (n + 1) → ComplexLieAlgebraCoordinates D) :
    tw D j ρi U (n + 1) (d n ω) X = chevalleyEilenbergValue (fun X Y => bracketBilinearMap D X Y) (fun X => aL D j hAn lz lzA lzS lzAZ lzSZ X) n
      (tw D j ρi U n ω) X := by
  refine Subtype.ext (LinearMap.ext fun ℓ => funext fun x => ?_)
  change ev D j ℓ x (tw D j ρi U (n + 1) (d n ω) X) = ev D j ℓ x (chevalleyEilenbergValue (fun X Y => bracketBilinearMap D X Y)
    (fun X => aL D j hAn lz lzA lzS lzAZ lzSZ X) n (tw D j ρi U n ω) X)
  rw [show ev D j ℓ x (tw D j ρi U (n + 1) (d n ω) X) = ℓ (((d n ω : Om D j ρi U (n + 1)) : Alt D V (n + 1)) X x)
    from rfl, hce n ω X x ℓ]
  unfold diagonalChevalleyEilenbergValue chevalleyEilenbergValue
  rw [map_add, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    congr 1
    rw [hlz]; rfl
  · cases n with
    | zero => simp [chevalleyEilenbergPairTerm, abstractChevalleyEilenbergPairTerm]
    | succ n =>
      simp only [chevalleyEilenbergPairTerm, abstractChevalleyEilenbergPairTerm]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs
      · rw [map_smul, map_smul]; rfl
      · simp

end ArtinGaloisProofs.DeRhamDifferentialSquare
