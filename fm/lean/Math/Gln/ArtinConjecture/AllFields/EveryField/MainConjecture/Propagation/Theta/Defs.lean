import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ThetaDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring.Laurent
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open Gal (wildLev)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.Cx (Af Pl IsClassFn IsLev IsChar wild)
open Sh (Oper)
variable {p n : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {𝔫 : Sh.Num F} {B : L.Base p} {𝔨 : GlobalChoices₂ B}
  {A R C : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A] [CommRing R] [Algebra ℤ_[p] R] [CommRing C] {V : Set (Pl 𝔫.K)} {U : OpenSubgroup T.LevelClassGroup}

variable (R U) in
abbrev FiniteClassGroupRing : Type := MonoidAlgebra (LaurentRing₃ R) (T.LevelClassGroup ⧸ U.toSubgroup)

def cf (m : FiniteClassGroupRing R U) (g : T.LevelClassGroup ⧸ U.toSubgroup) (k : ℤ) : R := LaurentRing₃.coeff k (m.coeff g)

def lmap (φ : R →+* C) : LaurentRing₃ R →+* LaurentRing₃ C :=
  show LaurentSeries R →+* LaurentSeries C from .mk' ⟨⟨(·.map φ), by ext; simp⟩, fun _ _ => HahnSeries.map_mul φ.toNonUnitalRingHom⟩ fun _ _ => HahnSeries.ext (funext fun _ => φ.map_add _ _)

variable (𝔫 R U) in
def taut : (Af 𝔫.K)ˣ →* (FiniteClassGroupRing R U)ˣ := (MonoidAlgebra.of _ _).toHomUnits.comp ((QuotientGroup.mk' U.toSubgroup).comp ((𝔫.limCl T).comp (Pi.constMonoidHom ℕ _)))

def IsScalar (δ : Fin 1 → (Af 𝔫.K)ˣ →* Rˣ) (Z : Oper 1 R 𝔫.X V) (c : R) : Prop :=
  let H (Z : Oper 1 R 𝔫.X V) := (HomologicalComplex.homologyMap (Z.on (𝔫.X.principalSeriesAt R V δ) ∅) 0).hom
  ∀ z, (∀ v ∉ V, z ∈ Module.End.maxGenEigenspace (H (.hecke _ _ v 1)) (-1)) → H Z z = c • z

variable (V) in
def Full : Prop := ∀ x : (Af 𝔫.K)ˣ, ∃ y u, ArtinAllFields.Cx.IsSUnit V (x / y ^ p / ArtinAllFields.Cx.princ u)

variable [IsCNL C]

variable (V) in
structure Extends (z : R →+* C) (δ : (Af 𝔫.K)ˣ →* Rˣ) (χ : T.LevelClassGroup →* Cˣ) : Prop where
  small : ∀ g, (χ g).1 - 1 ∈ maximalIdeal C
  cls : IsClassFn V fun a => χ (𝔫.limCl T fun _ => a)
  eq : ∀ a, z (δ (ArtinAllFields.Cx.part V a)).1 = (χ (𝔫.limCl T fun _ => ArtinAllFields.Cx.part V a)).1

def Reads (z : R →+* C) (m : FiniteClassGroupRing R U) (θ : 𝔸 C T.LevelClassGroup) : Prop := ∀ (g : T.LevelClassGroup) k, z (cf m g k) = co θ U g k

variable [IsArtinianRing C]

variable (C) in
theorem exists_nil : ∃ e, maximalIdeal C ^ e = ⊥ := jacobson_eq_maximalIdeal (⊥ : Ideal C) bot_ne_top ▸ IsArtinianRing.isNilpotent_jacobson_bot

variable (C U) in
theorem exists_read : ∃ ρ : 𝔸 C T.LevelClassGroup →+* FiniteClassGroupRing C U, ∀ θ (g : T.LevelClassGroup) k, co θ U g k = cf (ρ θ) g k := by
  obtain ⟨f, -, h⟩ := BoundaryRing₂.exists_laurentSeries_quotient_hom (exists_nil C).choose_spec.le
  obtain ⟨f, h⟩ : ∃ f : 𝕆 C →+* LaurentRing₃ C, ∀ x k, 𝕆.coeff k x = LaurentRing₃.coeff k (f x) :=
    ⟨(lmap (RingEquiv.quotientBot C).toRingHom).comp f, fun x k => congrArg (RingEquiv.quotientBot C) (h x k)⟩
  exact ⟨(MonoidAlgebra.mapRingHom _ f).comp (RingHomClass.toRingHom (Iwasawa.proj (A := 𝕆 C) U)), fun θ g k => by simp [co, cf, h]⟩

theorem Reads.mul {z : R →+* C} {m m' : FiniteClassGroupRing R U} {θ θ'} (a : Reads z m θ) (b : Reads z m' θ') : Reads z (m * m') (θ * θ') := by
  obtain ⟨ρ, h⟩ := exists_read C U
  have e (m : FiniteClassGroupRing R U) (g k) : z (cf m g k) = cf (MonoidAlgebra.mapRingHom _ (lmap z) m) g k := by simp [cf]; rfl
  have this (m : FiniteClassGroupRing R U) (θ) : Reads z m θ ↔ MonoidAlgebra.mapRingHom _ (lmap z) m = ρ θ := by
    simp only [Reads, e, h]
    exact ⟨fun h => by ext ⟨g⟩; exact HahnSeries.ext (funext (h g)), fun h _ _ => by rw [h]⟩
  rw [this] at a b ⊢
  rw [map_mul, map_mul, a, b]

end ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation
