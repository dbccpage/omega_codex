import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.RetractData.CohomologyRetract
set_option autoImplicit false
open CategoryTheory
open HomologicalComplex (homologyMap)
noncomputable section
namespace ArtinGaloisProofs.RetractFromCohomologyInjection
open ArtinGaloisProofs.CochainHomotopyLifting
variable {R : Type} [CommRing R] {P X Y : CochainComplex (ModuleCat.{0} R) ℕ}

theorem pw_eq_end_pow (e : X ⟶ X) : ∀ r, pw e r = (show End X from e) ^ r
  | 0 => rfl
  | r + 1 => by rw [pow_succ', End.mul_def, ← pw_eq_end_pow e r]; rfl

theorem finite_end {M : ℕ} (hY : Nice Y M) (hfin : ∀ j, Finite (Y.X j)) : Finite (Y ⟶ Y) := by
  have : ∀ j : Fin (M + 1), Finite (Y.X j →ₗ[R] Y.X j) := fun j => by
    have := hfin j
    exact Finite.of_injective _ DFunLike.coe_injective
  refine Finite.of_injective (fun φ : Y ⟶ Y => fun j : Fin (M + 1) => (φ.f j).hom) ?_
  intro φ ψ h
  ext j x
  by_cases hj : j ≤ M
  · exact LinearMap.congr_fun (congrFun h ⟨j, by omega⟩) x
  · rw [hY.2 j (by omega) x, map_zero, map_zero]

theorem pow_fix {M' : Type} [AddCommGroup M'] [Module R M'] (u : Module.End R M') (z : M') (h : u z = z) :
    ∀ r : ℕ, (u ^ r) z = z
  | 0 => by simp
  | r + 1 => by rw [pow_succ, Module.End.mul_apply, h, pow_fix u z h r]

theorem hom_zero {M : ℕ} (hP : Nice P M) {i : ℕ} (hi : M < i) (x : P.homology i) : x = 0 := by
  obtain ⟨c, rfl⟩ := class_surj P i x
  have : c = 0 := iCycles_inj P i (by rw [map_zero]; exact hP.2 i hi _)
  simp [this]

theorem ret_equiv {M : ℕ} (hP : Nice P M) (hY : Nice Y M) (hfin : ∀ j, Finite (Y.X j)) (eqv : HomotopyEquiv X Y)
    (f : P ⟶ X) (e : X ⟶ X) (hinj : ∀ i, Function.Injective (homologyMap f i).hom)
    (hr : ∀ i, i ≤ M → LinearMap.range (hm e i) ≤ LinearMap.range (homologyMap f i).hom)
    (hfix : ∀ i, i ≤ M → ∀ x ∈ LinearMap.range (homologyMap f i).hom, hm e i x = x) :
    ∃ g : X ⟶ P, Hq (f ≫ g) (𝟙 P) := by
  have hfe : Finite (End Y) := finite_end hY hfin
  let E0 : Y ⟶ Y := eqv.inv ≫ e ≫ eqv.hom
  obtain ⟨N, hN0, hN⟩ := ArtinGaloisProofs.CochainHomotopyLifting.exists_idem (G := End Y) (show End Y from E0)
  let E : Y ⟶ Y := pw E0 N
  have hEE : E ≫ E = E := by
    have h := hN
    rw [End.mul_def] at h
    simpa only [E, pw_eq_end_pow] using h
  let A : ∀ i, X.homology i →ₗ[R] Y.homology i := fun i => (homologyMap eqv.hom i).hom
  have hBA : ∀ i x, (homologyMap eqv.inv i).hom (A i x) = x := fun i x => by
    have h := (Hq.of_homotopy eqv.homotopyHomInvId).homology i
    rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id, ModuleCat.hom_comp] at h
    exact LinearMap.congr_fun h x
  have hAinj : ∀ i, Function.Injective (A i) := fun i x y hxy => by
    rw [← hBA i x, ← hBA i y, hxy]
  have hE0 : ∀ i y, hm E0 i y = A i (hm e i ((homologyMap eqv.inv i).hom y)) := fun i y => by
    simp only [E0, hm, HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply, A]
  have key1 : ∀ i, i ≤ M → ∀ x, hm E i (A i ((homologyMap f i).hom x)) = A i ((homologyMap f i).hom x) := by
    intro i hi x
    have h1 : hm E0 i (A i ((homologyMap f i).hom x)) = A i ((homologyMap f i).hom x) := by
      rw [hE0, hBA, hfix i hi _ (LinearMap.mem_range_self _ x)]
    simp only [E]
    rw [hm_pw_eq_pow]
    exact pow_fix _ _ h1 N
  let f' : P ⟶ Y := (f ≫ eqv.hom) ≫ E
  have hf' : ∀ i, i ≤ M → ∀ x, (homologyMap f' i).hom x = A i ((homologyMap f i).hom x) := by
    intro i hi x
    have : (homologyMap f' i).hom x = hm E i (A i ((homologyMap f i).hom x)) := by
      simp only [f', hm, HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply, A]
    rw [this, key1 i hi]
  have hfE : f' ≫ E = f' := by simp only [f', Category.assoc, hEE]
  have hinj' : ∀ i, Function.Injective (homologyMap f' i).hom := by
    intro i
    by_cases hi : i ≤ M
    · intro x y hxy
      rw [hf' i hi, hf' i hi] at hxy
      exact hinj i (hAinj i hxy)
    · intro x y _
      rw [hom_zero hP (by omega) x, hom_zero hP (by omega) y]
  have hr' : ∀ i, i ≤ M → LinearMap.range (hm E i) ≤ LinearMap.range (homologyMap f' i).hom := by
    rintro i hi _ ⟨z, rfl⟩
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    simp only [E]
    rw [hm_pw_eq_pow, pow_succ, Module.End.mul_apply]
    obtain ⟨x, hx⟩ := hr i hi (LinearMap.mem_range_self _ ((homologyMap eqv.inv i).hom z))
    have h2 : hm E0 i z = A i ((homologyMap f i).hom x) := by rw [hE0, ← hx]
    have h1 : hm E0 i (A i ((homologyMap f i).hom x)) = A i ((homologyMap f i).hom x) := by
      rw [hE0, hBA, hfix i hi _ (LinearMap.mem_range_self _ x)]
    rw [h2, pow_fix _ _ h1 N']
    exact ⟨x, hf' i hi x⟩
  obtain ⟨g, hg⟩ := ret_core hP hY f' E hfE hinj' hr'
  exact ⟨eqv.hom ≫ E ≫ g, by simpa only [f', Category.assoc] using hg⟩

end ArtinGaloisProofs.RetractFromCohomologyInjection
