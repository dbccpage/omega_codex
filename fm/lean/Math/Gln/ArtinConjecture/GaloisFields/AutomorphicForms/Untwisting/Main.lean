import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Untwisting.ExponentialDerivative
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical Matrix

namespace ArtinGaloisProofs.AutomorphicUntwisting
open ArtinGalois.Fam ArtinGalois.HarmonicFormComparison ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} {D : Datum B} (j : DworkFamily.St.Qb →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
  {σ : Representation ℂ (GL (Fin D.N) D.K) V} (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V)

theorem tw_apply {k : ℕ} (ω : Alt D V k) (X : Fin k → ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) :
    tw D j ρi k ω X x = ρi (fun ι => twistedInfiniteCoordinate D j ι x) (ω X x) := rfl

theorem rho_mul (a b : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (v : V) : ρi (a * b) v = ρi a (ρi b v) := by
  rw [map_mul]; rfl

theorem rho_inj (a : (D.K →+* ℂ) → GL (Fin D.N) ℂ) {v w : V} (h : ρi a v = ρi a w) : v = w := by
  have := congrArg (ρi a⁻¹) h
  rwa [← rho_mul, ← rho_mul, inv_mul_cancel, map_one] at this

theorem pairing_twistForm {k : ℕ} (ω : Alt D V k) (X : Fin (k + 1) → ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) :
    chevalleyEilenbergPairTerm D k (tw D j ρi k ω) X x = ρi (fun ι => twistedInfiniteCoordinate D j ι x) (chevalleyEilenbergPairTerm D k ω X x) := by
  cases k with
  | zero => simp [chevalleyEilenbergPairTerm]
  | succ k' =>
    simp only [chevalleyEilenbergPairTerm, map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
    split_ifs
    · rw [map_smul, tw_apply]
    · rw [map_zero]

variable {ρi}

theorem smth_tw_iff [Module.Finite ℂ V] (hext : IsArchimedeanExtension D j σ ρi) {k : ℕ} (ω : Alt D V k) (X : Fin k → ComplexLieAlgebraCoordinates D) :
    (∀ ℓ : Module.Dual ℂ V, IsSmoothAtInfinity₂ D j (fun x => ℓ (tw D j ρi k ω X x))) ↔
      ∀ ℓ : Module.Dual ℂ V, IsSmoothAtInfinity₂ D j (fun x => ℓ (ω X x)) := by
  constructor
  · intro h ℓ x
    have hs := smooth_mul j hext (-rlC j) ℓ
      (fun Y => ρi (fun ι => twistedInfiniteCoordinate D j ι x)⁻¹ (tw D j ρi k ω X (x * ex D j Y)))
      (fun m => h (m ∘ₗ ρi (fun ι => twistedInfiniteCoordinate D j ι x)⁻¹) x)
    have e : ∀ Y, ρi (coordinatewiseExp ((-rlC j) Y))
        (ρi (fun ι => twistedInfiniteCoordinate D j ι x)⁻¹ (tw D j ρi k ω X (x * ex D j Y))) = ω X (x * ex D j Y) := fun Y => by
      rw [tw_apply, twc_mul_ex_eq_mul_expT, ← rho_mul ρi (fun ι => twistedInfiniteCoordinate D j ι x)⁻¹, inv_mul_cancel_left, ← rho_mul,
        show (-rlC j) Y = -(rl D j Y) from rfl, ← coordinatewiseExp_inv, inv_mul_cancel, map_one]
      rfl
    simpa only [e] using hs
  · intro h ℓ x
    have hs := smooth_mul j hext (rlC j) (ℓ ∘ₗ ρi (fun ι => twistedInfiniteCoordinate D j ι x))
      (fun Y => ω X (x * ex D j Y)) (fun m => h m x)
    have e : ∀ Y, ℓ (tw D j ρi k ω X (x * ex D j Y)) =
        (ℓ ∘ₗ ρi (fun ι => twistedInfiniteCoordinate D j ι x)) (ρi (coordinatewiseExp (rlC j Y)) (ω X (x * ex D j Y))) := fun Y => by
      rw [tw_apply, twc_mul_ex_eq_mul_expT, rho_mul]; rfl
    simpa only [e] using hs

theorem dC_tw_eq_add_dRho [Module.Finite ℂ V] (hext : IsArchimedeanExtension D j σ ρi) {k : ℕ} (ω : Alt D V k) (X : Fin k → ComplexLieAlgebraCoordinates D)
    (h : ∀ ℓ : Module.Dual ℂ V, IsSmoothAtInfinity₂ D j (fun x => ℓ (ω X x))) (ℓ : Module.Dual ℂ V) (Z : ComplexLieAlgebraCoordinates D)
    (x : RamanujanSelberg.G D.K D.N) :
    dC D j (fun y => ℓ (tw D j ρi k ω X y)) Z x =
      dC D j (fun y => (ℓ ∘ₗ ρi (fun ι => twistedInfiniteCoordinate D j ι x)) (ω X y)) Z x +
        dRho D ρi Z (ω X x) (ℓ ∘ₗ ρi (fun ι => twistedInfiniteCoordinate D j ι x)) := by
  let ℓx := ℓ ∘ₗ ρi (fun ι => twistedInfiniteCoordinate D j ι x)
  have hx0 : x * ex D j 0 = x := by
    have e : ex D j 0 = 1 := ArtinGaloisProofs.GaloisConjugateCochains.infiniteLift_unique D j (ArtinGaloisProofs.GaloisConjugateCochains.ex_spec D j 0)
      ⟨fun a b => by simp [Matrix.one_apply]; split_ifs <;> rfl, fun ι => by
        have h0 : rl D j 0 ι = 0 := congrFun (map_zero (rlC j)) ι
        have h1 : twistedInfiniteCoordinate D j ι (1 : RamanujanSelberg.G D.K D.N) = 1 := by
          rw [ArtinGaloisProofs.GaloisConjugateCochains.twistedCoord_eq_ite]; split_ifs <;> simp only [map_one]
        simp [h0, h1, NormedSpace.exp_zero]⟩
    rw [e, mul_one]
  have e : (fun Y => ℓ (tw D j ρi k ω X (x * ex D j Y))) =
      fun Y => ℓx (ρi (coordinatewiseExp (rl D j Y)) (ω X (x * ex D j Y))) := funext fun Y => by
    rw [tw_apply, twc_mul_ex_eq_mul_expT, rho_mul]; rfl
  unfold dC rightDerivative₃
  rw [e, fderiv_mul_co j hext ℓx _ (fun m => h m x), fderiv_mul_co j hext ℓx _ (fun m => h m x),
    ← fderiv_matrixCoeff_eq_derivedRep j hext Z (ω X x) ℓx]
  simp only [hx0]
  ring

theorem mem_forms_iff_twist_mem_trivial_forms [Module.Finite ℂ V] (hext : IsArchimedeanExtension D j σ ρi) (U : Subgroup (FiniteAdelicGL₁₁ D)) (n : ℕ) (ω : Alt D V n) :
    ω ∈ Om D j ρi U n ↔ tw D j ρi n ω ∈ Om D j (triv D V) U n := by
  have hU : ∀ u h x, IsFinPartA D u h → (fun ι => twistedInfiniteCoordinate D j ι (x * h)) = fun ι => twistedInfiniteCoordinate D j ι x :=
    fun u h x hh => funext fun ι => by rw [twistingFactor_mul, twistingFactor_finitePart j hh, mul_one]
  have hK : ∀ κ h x, IsInfK D j κ h → (fun ι => twistedInfiniteCoordinate D j ι (x * h)) = (fun ι => twistedInfiniteCoordinate D j ι x) * κ :=
    fun κ h x hh => funext fun ι => by rw [twistingFactor_mul, hh.2 ι, Pi.mul_apply]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun X hX => funext fun x => ?_, fun X => (smth_tw_iff j hext ω X).2 (h2 X),
      fun X u hu h x hh => ?_, fun κ hκ h hh X x => ?_⟩
    · rw [tw_apply, h1 X hX]; exact map_zero _
    · rw [tw_apply, tw_apply, h3 X u hu h x hh, hU u h x hh]
    · rw [tw_apply, h4 κ hκ h hh X x, ← rho_mul, ← hK κ h x hh]
      rfl
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun X hX => funext fun x => ?_, fun X => (smth_tw_iff j hext ω X).1 (h2 X),
      fun X u hu h x hh => ?_, fun κ hκ h hh X x => ?_⟩
    · exact rho_inj ρi _ ((congrFun (h1 X hX) x).trans (map_zero _).symm)
    · have := h3 X u hu h x hh
      rw [tw_apply, tw_apply, hU u h x hh] at this
      exact rho_inj ρi _ this
    · have := h4 κ hκ h hh X x
      rw [tw_apply] at this
      refine rho_inj ρi (fun ι => twistedInfiniteCoordinate D j ι x) (this.trans ?_)
      show ρi (fun ι => twistedInfiniteCoordinate D j ι (x * h)) (ω X (x * h)) = _
      rw [hK κ h x hh, rho_mul]

end ArtinGaloisProofs.AutomorphicUntwisting

theorem ArtinGalois.HarmonicFormComparison.untwistByCoefficients_holds : ArtinGalois.HarmonicFormComparison.UntwistByCoefficients := by
  unfold ArtinGalois.HarmonicFormComparison.UntwistByCoefficients
  intro B D j wt V _ _ σ ρi hwt hext U n ω
  haveI : Module.Finite ℂ V := by
    obtain ⟨l, e, -⟩ := hwt
    exact Module.Finite.equiv e.symm
  refine ⟨ArtinGaloisProofs.AutomorphicUntwisting.mem_forms_iff_twist_mem_trivial_forms j hext U n ω, fun hω X ℓ x => ?_⟩
  unfold ArtinGalois.HarmonicFormComparison.diagonalChevalleyEilenbergValue
  refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => congrArg₂ _ rfl ?_) ?_
  · rw [ArtinGaloisProofs.AutomorphicUntwisting.dC_tw_eq_add_dRho j hext ω _ (fun m => hω.2.1 _ m) ℓ (X i) x]
    refine Eq.trans (congrArg₂ _ rfl ?_) (add_zero _)
    simp [ArtinGalois.HarmonicFormComparison.dRho]
  · rw [ArtinGaloisProofs.AutomorphicUntwisting.pairing_twistForm]; rfl
