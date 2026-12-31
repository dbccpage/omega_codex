import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Strata.Main
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Parabolic.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Fibres.FibreSystem
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Degree.Devissage
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open Function Set ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Cx.FlagStrata ArtinAllFields.Cx.Ind

section W
variable {R G W Γ I : Type} [CommRing R] [AddCommGroup W] [Module R W] [Group G] {H : Subgroup G}

def cosetTruncation (Z : Set (G ⧸ H)) : (G → W) →ₗ[R] (G → W) := LinearMap.pi fun a => if (a : G ⧸ H) ∈ Z then LinearMap.proj a else 0

@[simp] theorem cosetTruncation_apply (Z : Set (G ⧸ H)) (f : G → W) (a : G) : cosetTruncation (R := R) Z f a = if (a : G ⧸ H) ∈ Z then f a else 0 := by
  unfold cosetTruncation; split_ifs <;> simp [*]

variable (R) in
def vanishingSectionsValued (Z₀ Z : Set (G ⧸ H)) (𝒮 : Submodule R (G → W)) : Submodule R (G → W) :=
  (𝒮 ⊓ vanish R W (QuotientGroup.mk ⁻¹' Z₀)).map (cosetTruncation Z)

structure FrameW [TopologicalSpace G] (χ : H →* Rˣ) (U : ℕ → Subgroup G) (Z₀ Z : Set (G ⧸ H)) (𝒮 : Submodule R (G → W)) : Prop where
  tower : Tower U
  lc : IsLocallyConstant χ
  mem : ∀ f, f ∈ 𝒮 ↔ IsInd χ f
  cl₀ : IsClosed Z₀
  cl : IsClosed Z

variable [Group Γ] [MulAction Γ I]

variable (I) in
def csW (𝒮 : Submodule R (G → W)) (ι : Γ →* G) : Sys R Γ I (G → W) :=
  ⟨(· • ·), fun γ f a => f ((ι γ)⁻¹ * a), fun _ => 𝒮, fun _ => ⊥⟩

end W
section leaf
open CategoryTheory ArtinAllFields.EF.Sh ArtinAllFields.Cx.Lc
variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

def VxI (F : CoordSubspace K N) (𝔣 : Set (CoordSubspace K N)) : Type := {v : SubspaceFlagVertex K N // ∀ E ∈ 𝔣, (E ≤ F ∨ F ≤ E) → E ∈ v.fl}

instance (F : CoordSubspace K N) (𝔣 : Set (CoordSubspace K N)) : MulAction (fixAll F) (VxI F 𝔣) where
  smul γ v := ⟨γ.1 • v.1, fun E hE c => by
    have h := v.2 E hE c
    have e : CoordSubspace.move γ.1 E = E := γ.2 E c
    show E ∈ (Vx.map _ _ v.1).fl
    simp only [Vx.map]
    exact ⟨E, h, e⟩⟩
  one_smul v := Subtype.ext (one_smul _ v.1)
  mul_smul a b v := Subtype.ext (mul_smul a.1 b.1 v.1)

def radToFix (F : CoordSubspace K N) : rad F →* fixAll F where
  toFun γ := ⟨((γ : ArtinAllFields.Ch.par F) : GeneralLinearOver K N), StrataDevissage.rad_fixAll γ⟩
  map_one' := rfl
  map_mul' _ _ := rfl

instance (F : CoordSubspace K N) (𝔣 : Set (CoordSubspace K N)) : MulAction (rad F) (VxI F 𝔣) := MulAction.compHom _ (radToFix F)

variable {R : Type} [CommRing R] [Algebra ℤ_[p] R]

def evOneL (T : Set (Pl K)) (J : Subgroup (GA K M)) (W₀ : Type) [AddCommGroup W₀] [Module R W₀] :
    (GA K N → (compactInductionFunctor R T J).obj (Rep.trivial R J W₀)) →ₗ[R] (GA K N → W₀) where
  toFun f a := (f a).1 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end leaf
end ArtinAllFieldsProofs.StrataBlockAnnihilation
