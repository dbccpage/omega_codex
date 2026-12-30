import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.DualComplex
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.ContinuousRepresentatives
set_option autoImplicit false
open CategoryTheory
noncomputable section
namespace ArtinGaloisProofs.c2a
section gen
variable {𝒢 T Γ : Type} [Group 𝒢] [CommRing T] [Algebra ℂ T] [Group Γ] {L : ArithmeticGroupCohomology.Level ℂ 𝒢} (a : L.Act T) (ι : Γ →* 𝒢)
structure HeckeActionCommutes (t : MonoidAlgebra ℂ 𝒢) (N : Type) [AddCommGroup N] [Module ℂ N] : Prop where
  mem : ∀ f : 𝒢 → N, f ∈ L.sub N → ArithmeticGroupCohomology.transl N t f ∈ L.sub N
  comm : ∀ (s : T) (f : 𝒢 → N), f ∈ L.sub N →
    ArithmeticGroupCohomology.transl N t (ArithmeticGroupCohomology.transl N (a.op s) f) = ArithmeticGroupCohomology.transl N (a.op s) (ArithmeticGroupCohomology.transl N t f)
variable {N : Type} [AddCommGroup N] [Module ℂ N] (ρ : Representation ℂ Γ N)
def hkL (t : MonoidAlgebra ℂ 𝒢) (h : HeckeActionCommutes a t N) : ArithmeticGroupCohomology.Fn a N →ₗ[T] ArithmeticGroupCohomology.Fn a N where
  toFun f := ⟨ArithmeticGroupCohomology.transl N t f.val, h.mem _ f.2⟩
  map_add' f f' := ArithmeticGroupCohomology.Fn.ext fun g => by
    show ArithmeticGroupCohomology.transl N t (f.val + f'.val) g = ArithmeticGroupCohomology.transl N t f.val g + ArithmeticGroupCohomology.transl N t f'.val g
    rw [map_add]; rfl
  map_smul' s f := ArithmeticGroupCohomology.Fn.ext fun g => by
    show ArithmeticGroupCohomology.transl N t (ArithmeticGroupCohomology.transl N (a.op s) f.val) g = ArithmeticGroupCohomology.transl N (a.op s) (ArithmeticGroupCohomology.transl N t f.val) g
    rw [h.comm s f.val f.2]
theorem heckeLinearMap_val (t : MonoidAlgebra ℂ 𝒢) (h : HeckeActionCommutes a t N) (f : ArithmeticGroupCohomology.Fn a N) :
    (hkL a t h f).val = ArithmeticGroupCohomology.transl N t f.val := rfl
def hkM (t : MonoidAlgebra ℂ 𝒢) (h : HeckeActionCommutes a t N) : AutomorphicCohomology.coefficientModule a ρ ι ⟶ AutomorphicCohomology.coefficientModule a ρ ι :=
  Rep.ofHom ⟨hkL a t h, fun γ => LinearMap.ext fun f => ArithmeticGroupCohomology.Fn.ext fun g => by
    show ArithmeticGroupCohomology.transl N t (fun y => ρ γ (f.val ((ι γ)⁻¹ * y))) g = ρ γ (ArithmeticGroupCohomology.transl N t f.val ((ι γ)⁻¹ * g))
    rw [AutomorphicCohomology.transl_map (ρ γ) t (fun y => f.val ((ι γ)⁻¹ * y)), ArithmeticGroupCohomology.transl_left]⟩
end gen
section tr
variable {𝒢 T : Type} [Group 𝒢] [CommRing T] [Algebra ℂ T] {L : ArithmeticGroupCohomology.Level ℂ 𝒢} (a : L.Act T)
def ev {δ X Y : Type} (P : Submodule ℂ (X → Y → ℂ)) (x : X) (y : Y) : (δ → P) →ₗ[ℂ] (δ → ℂ) where
  toFun n b := (n b).1 x y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem ev_ext {δ X Y : Type} (P : Submodule ℂ (X → Y → ℂ)) {n n' : δ → P} (h : ∀ x y, ev P x y n = ev P x y n') :
    n = n' := funext fun b => Subtype.ext (funext fun x => funext fun y => congrFun (h x y) b)
theorem ev_sub {δ X Y : Type} (P : Submodule ℂ (X → Y → ℂ)) (x : X) (y : Y) {f : 𝒢 → (δ → P)} (hf : f ∈ L.sub (δ → P)) :
    (fun g => ev P x y (f g)) ∈ L.sub (δ → ℂ) := fun k g => by
  show ev P x y (f (g * k)) = (L.χ k).val • ev P x y (f g)
  rw [hf k g, map_smul]
theorem transfer {δ X Y : Type} (P : Submodule ℂ (X → Y → ℂ)) (t : MonoidAlgebra ℂ 𝒢) (h : HeckeActionCommutes a t (δ → ℂ)) :
    HeckeActionCommutes a t (δ → P) where
  mem f hf k g := ev_ext P fun x y => by
    have e := h.mem _ (ev_sub P x y hf) k g
    rw [LocallySymmetricDeRham.BasicFormResolution.transl_lin (ev P x y) t f (g * k), LocallySymmetricDeRham.BasicFormResolution.transl_lin (ev P x y) t f g] at e
    rw [e, map_smul]
  comm s f hf := funext fun g => ev_ext P fun x y => by
    have e := congrFun (h.comm s _ (ev_sub P x y hf)) g
    have e1 : (fun y' => ev P x y (ArithmeticGroupCohomology.transl (δ → P) (a.op s) f y')) = ArithmeticGroupCohomology.transl (δ → ℂ) (a.op s) (fun g => ev P x y (f g)) :=
      funext fun y' => (LocallySymmetricDeRham.BasicFormResolution.transl_lin (ev P x y) _ f y').symm
    have e2 : (fun y' => ev P x y (ArithmeticGroupCohomology.transl (δ → P) t f y')) = ArithmeticGroupCohomology.transl (δ → ℂ) t (fun g => ev P x y (f g)) :=
      funext fun y' => (LocallySymmetricDeRham.BasicFormResolution.transl_lin (ev P x y) _ f y').symm
    rw [← LocallySymmetricDeRham.BasicFormResolution.transl_lin (ev P x y), ← LocallySymmetricDeRham.BasicFormResolution.transl_lin (ev P x y), e1, e2, e]
end tr
end ArtinGaloisProofs.c2a
