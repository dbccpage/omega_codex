import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.EmptySupport.FlagStabilizerDefs
import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
import Mathlib.Algebra.Homology.TotalComplex
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

def FinHom (R G : Type) [CommRing R] [Group G] : Prop :=
  ∀ A : Rep.{0} R G, Module.Finite R A → ∀ n : ℕ, Module.Finite R (groupHomology A n)

variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

def coefAct (X : Side p K) {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] (S : Set (Pl K)) (π : Submodule R (GA K N → W))
    (H : Subgroup (GeneralLinearOver K N)) : Representation R H (coef S (cong p K N) π) where
  toFun h :=
    { toFun := fun f => ⟨(X.sys (coef S (cong p K N) π) .univ).ρ h f,
        (X.valid_sys (S := S) (U := cong p K N) (π := π) (A := .univ)).sub_act (h : GeneralLinearOver K N) [] f f.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f a; simp [Side.sys]
  map_mul' := fun g h => by ext f a; simp [Side.sys, mul_assoc]

abbrev coefRep (X : Side p K) {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] (S : Set (Pl K)) (π : Submodule R (GA K N → W))
    (H : Subgroup (GeneralLinearOver K N)) : Rep.{0} R H := Rep.of (coefAct X S π H)

def conjEmb (X : Side p K) (H : Subgroup (GeneralLinearOver K N)) (g : GA K N) : H →* GA K N :=
  (MulAut.conj g⁻¹).toMonoidHom.comp (X.emb.comp H.subtype)

def lvl (X : Side p K) (S : Set (Pl K)) (J : Subgroup (GA K N)) (H : Subgroup (GeneralLinearOver K N)) (g : GA K N) : Subgroup H :=
  J.comap ((part S).comp (conjEmb X H g)) ⊓ ((cong p K N).map (part Sᶜ)).comap ((part Sᶜ).comp (conjEmb X H g))

def lvlHom (X : Side p K) (S : Set (Pl K)) (J : Subgroup (GA K N)) (H : Subgroup (GeneralLinearOver K N)) (g : GA K N) : lvl X S J H g →* J :=
  (((part S).comp (conjEmb X H g)).comp ((lvl X S J H g).subtype)).codRestrict J fun h => h.2.1

abbrev lvlRep (X : Side p K) {R : Type} [CommRing R] (S : Set (Pl K)) (J : Subgroup (GA K N)) (W : Rep.{0} R J) (H : Subgroup (GeneralLinearOver K N))
    (g : GA K N) : Rep.{0} R (lvl X S J H g) := Rep.of (W.ρ.comp (lvlHom X S J H g))


def below (σ : Set (CoordSubspace K N)) (F : CoordSubspace K N) : CoordSubspace K N := ⨆ F' ∈ σ, ⨆ (_ : F' < F), F'

def flagUnipotentRadical (σ : Set (CoordSubspace K N)) : Subgroup (GeneralLinearOver K N) where
  carrier := {γ | γ ∈ flagStabilizer σ ∧ ∀ F ∈ insert ⊤ σ, ∀ x ∈ F, (γ : Matrix (Fin N) (Fin N) K).mulVec x - x ∈ below σ F}
  one_mem' := ⟨one_mem _, fun F _ x _ => by simp⟩
  mul_mem' := by
    rintro γ δ ⟨hγ, kγ⟩ ⟨hδ, kδ⟩
    refine ⟨mul_mem hγ hδ, fun F hF x hx => ?_⟩
    have st : ∀ y ∈ below σ F, (γ : Matrix (Fin N) (Fin N) K).mulVec y ∈ below σ F := by
      intro y hy
      have e : (below σ F).map (γ : Matrix (Fin N) (Fin N) K).mulVecLin ≤ below σ F := by
        simp only [below, Submodule.map_iSup]
        refine iSup₂_le fun F' hF' => iSup_le fun lt => ?_
        rw [(mem_flagStabilizer.1 hγ) F' hF']
        exact le_iSup₂_of_le F' hF' (le_iSup_of_le lt le_rfl)
      exact e ⟨y, hy, rfl⟩
    have : ((γ * δ : GeneralLinearOver K N) : Matrix (Fin N) (Fin N) K).mulVec x - x =
        (γ : Matrix (Fin N) (Fin N) K).mulVec ((δ : Matrix (Fin N) (Fin N) K).mulVec x - x) +
          ((γ : Matrix (Fin N) (Fin N) K).mulVec x - x) := by
      simp only [Units.val_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]; abel
    rw [this]
    exact add_mem (st _ (kδ F hF x hx)) (kγ F hF x hx)
  inv_mem' := by
    rintro γ ⟨hγ, kγ⟩
    refine ⟨inv_mem hγ, fun F hF x hx => ?_⟩
    set g : Matrix (Fin N) (Fin N) K := (γ : Matrix (Fin N) (Fin N) K)
    set gi : Matrix (Fin N) (Fin N) K := ((γ⁻¹ : GeneralLinearOver K N) : Matrix (Fin N) (Fin N) K)
    have ggi : g * gi = 1 := by simp [g, gi]
    have hy : gi.mulVec x ∈ F := by
      rcases hF with rfl | hF
      · exact Submodule.mem_top
      · rw [← (mem_flagStabilizer.1 (inv_mem hγ)) F hF]; exact ⟨x, hx, rfl⟩
    have : gi.mulVec x - x = -(g.mulVec (gi.mulVec x) - gi.mulVec x) := by
      rw [Matrix.mulVec_mulVec, ggi, Matrix.one_mulVec]; abel
    rw [this]
    exact neg_mem (kγ F hF _ hy)

def adelicSpan (F : CoordSubspace K N) : Submodule (Af K) (Fin N → Af K) :=
  Submodule.span (Af K) ((fun x i => algebraMap K (Af K) (x i)) '' (F : Set (Fin N → K)))

def adelicFlagStabilizer (σ : Set (CoordSubspace K N)) : Subgroup (GA K N) where
  carrier := {a | ∀ F ∈ σ, (adelicSpan F).map (a : Matrix (Fin N) (Fin N) (Af K)).mulVecLin = adelicSpan F}
  one_mem' := fun F _ => by simp
  mul_mem' := fun {a b} ha hb F hF => by
    rw [Units.val_mul, Matrix.mulVecLin_mul, Submodule.map_comp, hb F hF, ha F hF]
  inv_mem' := fun {a} ha F hF => by
    conv_lhs => rw [← ha F hF]
    rw [← Submodule.map_comp, ← Matrix.mulVecLin_mul, Units.inv_mul, Matrix.mulVecLin_one, Submodule.map_id]

def integralAdelicGL : Subgroup (GA K N) := (Matrix.GeneralLinearGroup.map (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).subtype).range

def E2 {R : Type} [CommRing R]
    (D : HomologicalComplex₂ (ModuleCat.{0} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ)) (a b : ℕ) : ModuleCat.{0} R :=
  (((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) b).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj D).homology a

end ArtinAllFieldsProofs.NeatLevelResolution
