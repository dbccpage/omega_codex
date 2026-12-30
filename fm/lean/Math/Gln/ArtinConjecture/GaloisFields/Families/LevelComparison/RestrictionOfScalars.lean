import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.HomotopyRetraction
set_option autoImplicit false
open CategoryTheory
open HomologicalComplex (homologyMap)
noncomputable section
namespace ArtinGaloisProofs.ResCorHomologicalComparison
open ArtinGaloisProofs.CochainHomotopyLifting
variable {S R : Type} [CommRing S] [CommRing R] (f : S →+* R)

abbrev rsC : CochainComplex (ModuleCat.{0} R) ℕ ⥤ CochainComplex (ModuleCat.{0} S) ℕ :=
  (ModuleCat.restrictScalars f).mapHomologicalComplex (ComplexShape.up ℕ)

variable {f} {P Q X : CochainComplex (ModuleCat.{0} R) ℕ}

def rsL {M N : ModuleCat.{0} R} (g : M →ₗ[R] N) :
    ((ModuleCat.restrictScalars f).obj M) →ₗ[S] ((ModuleCat.restrictScalars f).obj N) where
  toFun := g
  map_add' := g.map_add
  map_smul' r x := g.map_smul (f r) x

theorem ev_restrictScalars_map (φ : P ⟶ Q) (j : ℕ) (x : P.X j) : ev ((rsC f).map φ) j x = ev φ j x := rfl
theorem dd_restrictScalars (i j : ℕ) (x : P.X i) : dd ((rsC f).obj P) i j x = dd P i j x := rfl

theorem ScalarRestrictionHomotopy.rs {φ ψ : P ⟶ Q} (h : Hq φ ψ) : Hq ((rsC f).map φ) ((rsC f).map ψ) := by
  obtain ⟨H, hH⟩ := h
  exact ⟨fun j => rsL (H j), fun j x => hH j x⟩


theorem InjH.rs {φ : P ⟶ X} (h : InjectiveOnCohomology φ) : InjectiveOnCohomology ((rsC f).map φ) := fun i z hz hy => h i z hz hy

theorem ImgH.rs {φ : P ⟶ X} {e : X ⟶ X} {m : ℕ} (h : CohomologyImageContained φ e m) : CohomologyImageContained ((rsC f).map φ) ((rsC f).map e) m :=
  fun i hi x hx => h i hi x hx

def unrestrictScalarsHom (hf : Function.Surjective f) (g : (rsC f).obj P ⟶ (rsC f).obj Q) : P ⟶ Q where
  f j := ModuleCat.ofHom
    { toFun := (g.f j).hom
      map_add' := (g.f j).hom.map_add
      map_smul' := fun r x => by
        obtain ⟨s, rfl⟩ := hf r
        exact (g.f j).hom.map_smul s x }
  comm' i j hij := by
    ext x
    exact congrArg (fun u => u.hom x) (g.comm' i j hij)

theorem restrictScalars_map_unrestrictScalarsHom (hf : Function.Surjective f) (g : (rsC f).obj P ⟶ (rsC f).obj Q) : (rsC f).map (unrestrictScalarsHom hf g) = g := by
  ext j x
  rfl

theorem ScalarRestrictionHomotopy.of_restrictScalars₂ (hf : Function.Surjective f) {φ ψ : P ⟶ Q} (h : Hq ((rsC f).map φ) ((rsC f).map ψ)) : Hq φ ψ := by
  obtain ⟨H, hH⟩ := h
  refine ⟨fun j => { toFun := H j, map_add' := (H j).map_add, map_smul' := fun r x => ?_ }, fun j x => hH j x⟩
  obtain ⟨s, rfl⟩ := hf r
  exact (H j).map_smul s x

section htp
variable {R' : Type} [CommRing R'] {P' Q' : CochainComplex (ModuleCat.{0} R') ℕ}

def homotopyComponents (H : ∀ j, P'.X j →ₗ[R'] Q'.X (j - 1)) (i j : ℕ) : P'.X i ⟶ Q'.X j :=
  if h : j + 1 = i then eqToHom (by rw [← h]) ≫ ModuleCat.ofHom (H (j + 1)) else 0

theorem homotopyComponents_succ (H : ∀ j, P'.X j →ₗ[R'] Q'.X (j - 1)) (j : ℕ) : homotopyComponents H (j + 1) j = ModuleCat.ofHom (H (j + 1)) := by
  simp [homotopyComponents]

theorem ScalarRestrictionHomotopy.homotopy {φ ψ : P' ⟶ Q'} (h : Hq φ ψ) : Nonempty (Homotopy φ ψ) := by
  obtain ⟨H, hH⟩ := h
  refine ⟨{ hom := homotopyComponents H, zero := fun i j hij => ?_, comm := fun i => ?_ }⟩
  · simp only [ComplexShape.up_Rel] at hij
    simp [homotopyComponents, hij]
  · have e1 : dNext i (homotopyComponents H) = P'.d i (i + 1) ≫ homotopyComponents H (i + 1) i :=
      dNext_eq _ (show (ComplexShape.up ℕ).Rel i (i + 1) by simp)
    ext x
    rw [e1, homotopyComponents_succ]
    rcases i with _ | l
    · have h00 : ∀ j, homotopyComponents H 0 j = 0 := fun j => by simp [homotopyComponents]
      have e2 : prevD 0 (homotopyComponents H) = 0 := by
        simp only [prevD, AddMonoidHom.mk'_apply, h00, Limits.zero_comp]
      rw [e2]
      have h0 := hH 0 x
      have hz : dd Q' (0 - 1) 0 (H 0 x) = 0 := d_self Q' _
      rw [hz, zero_add] at h0
      simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
        add_zero, ModuleCat.hom_ofHom]
      change ev φ 0 x = nx H 0 (dd P' 0 (0 + 1) x) + ev ψ 0 x
      rw [← h0]; abel
    · have e2 : prevD (l + 1) (homotopyComponents H) = homotopyComponents H (l + 1) l ≫ Q'.d l (l + 1) :=
        prevD_eq _ (show (ComplexShape.up ℕ).Rel l (l + 1) by simp)
      rw [e2, homotopyComponents_succ]
      have h0 := hH (l + 1) x
      simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
      change ev φ (l + 1) x = nx H (l + 1) (dd P' (l + 1) (l + 1 + 1) x) + dd Q' l (l + 1) (H (l + 1) x) + ev ψ (l + 1) x
      have h0' : ev φ (l + 1) x - ev ψ (l + 1) x =
          dd Q' l (l + 1) (H (l + 1) x) + nx H (l + 1) (dd P' (l + 1) (l + 1 + 1) x) := h0
      linear_combination (norm := abel) h0'
end htp
end ArtinGaloisProofs.ResCorHomologicalComparison
