import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.IntertwinedEndomorphisms
set_option autoImplicit false
open CategoryTheory
open HomologicalComplex (homologyMap)
noncomputable section
namespace ArtinGaloisProofs.RetractFromCohomologyInjection
open ArtinGaloisProofs.CochainHomotopyLifting
variable {R : Type} [CommRing R]

section htp
variable {P' Q' : CochainComplex (ModuleCat.{0} R) ℕ}

def homotopyComponents (H : ∀ j, P'.X j →ₗ[R] Q'.X (j - 1)) (i j : ℕ) : P'.X i ⟶ Q'.X j :=
  if h : j + 1 = i then eqToHom (by rw [← h]) ≫ ModuleCat.ofHom (H (j + 1)) else 0

theorem homotopyComponents_succ (H : ∀ j, P'.X j →ₗ[R] Q'.X (j - 1)) (j : ℕ) : homotopyComponents H (j + 1) j = ModuleCat.ofHom (H (j + 1)) := by
  simp [homotopyComponents]

theorem ElementHomotopy.homotopy {φ ψ : P' ⟶ Q'} (h : Hq φ ψ) : Nonempty (Homotopy φ ψ) := by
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

variable {P X Y : CochainComplex (ModuleCat.{0} R) ℕ}

theorem comp_pw_eq_of_comp_eq {f : P ⟶ Y} {E : Y ⟶ Y} (h : f ≫ E = f) : ∀ r, f ≫ pw E r = f
  | 0 => by simp [pw]
  | r + 1 => by rw [pw, ← Category.assoc, comp_pw_eq_of_comp_eq h r, h]

theorem nice_mono {M M' : ℕ} (h : Nice P M) (hM : M ≤ M') : Nice P M' :=
  ⟨h.1, fun j hj x => h.2 j (by omega) x⟩

theorem ret_core {M : ℕ} (hP : Nice P M) (hY : Nice Y M) (f : P ⟶ Y) (E : Y ⟶ Y) (hfE : f ≫ E = f)
    (hinj : ∀ i, Function.Injective (homologyMap f i).hom)
    (hr : ∀ i, i ≤ M → LinearMap.range (hm E i) ≤ LinearMap.range (homologyMap f i).hom) :
    ∃ g : Y ⟶ P, Hq (f ≫ g) (𝟙 P) := by
  have hL : Lifts f E := ⟨𝟙 P, by rw [Category.id_comp, hfE]; exact Hq.rfl' f⟩
  have hfix : ∀ i, i ≤ M → ∀ x ∈ LinearMap.range (homologyMap f i).hom, hm E i x = x := by
    rintro i - _ ⟨y, rfl⟩
    have := congrArg (fun φ : P ⟶ Y => (homologyMap φ i).hom y) hfE
    simpa [HomologicalComplex.homologyMap_comp] using this
  have E1 : Eff f E M := eff_of hP hinj hr hfix hL
  obtain ⟨g, r, hg⟩ := exists_lift (a := 𝟙 P) (f := f) (e := E) (m := M)
    (by rw [Category.id_comp, hfE]; exact Hq.rfl' f) (injectiveOnCohomology_of_injective hinj) (cohomologyImageContained_of_range_le hr) hY.1 hY.2 (𝟙 Y)
  refine ⟨g, E1.unique hP ?_⟩
  have h1 := hg.whiskerL f
  simp only [Category.id_comp, comp_pw_eq_of_comp_eq hfE] at h1
  simpa only [Category.assoc, Category.id_comp] using h1.symm

end ArtinGaloisProofs.RetractFromCohomologyInjection
