import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Defs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.LimitDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory IsLocalRing _root_.ArtinAllFields.Cx
open ArtinSoluble (UltraRing NatHyperfilter)
export Pat (StageIndex₂ StageUltrafilter₃ OO)
variable (p : ℕ) {N M : ℕ} {K A H : Type} [Group H] [Field K] [NumberField K] [CommRing A]

class IsSt (R : Type) [CommRing R] : Prop where
  isLocal : IsLocalRing R
  artinian : IsArtinianRing R
  nil : IsNilpotent (p : R)

variable (R : ℕ → Type) [∀ j, CommRing (R j)]

abbrev StageRingProduct : Type := ∀ i : StageIndex₂, R i.1

variable (K N) in
abbrev Tower := ∀ i : StageIndex₂, RepCochainComplex (R i.1) (GA K N)

variable {R}

def FactorsThroughGerm (x : StageRingProduct R →+* A) : Prop := ∀ a, (∀ᶠ i in StageUltrafilter₃, a i = 0) → x a = 0

section
variable (Λ : Type) [CommRing Λ] [IsLocalRing Λ]

def TruncatedStageRing (j : ℕ) : Type := Λ ⧸ maximalIdeal Λ ^ (j + 1)
instance (j) : CommRing (TruncatedStageRing Λ j) := inferInstanceAs (CommRing (_ ⧸ _))
instance (j) [Algebra A Λ] : Algebra A (TruncatedStageRing Λ j) := inferInstanceAs (Algebra A (_ ⧸ _))

def red : (StageIndex₂ → Λ) →+* StageRingProduct (TruncatedStageRing Λ) := RingHom.pi fun i => (algebraMap Λ _).comp (Pi.evalRingHom _ i)
theorem red_surjective : Function.Surjective (red Λ) := Function.Surjective.piMap fun _ => Ideal.Quotient.mk_surjective

variable [IsNoetherianRing Λ]

def lim : StageRingProduct (TruncatedStageRing Λ) →+* OO Λ := (red Λ).liftOfSurjective (red_surjective Λ) ⟨Pat.ultraLimitHom Λ, fun _ h =>
  UltraRing.mk_eq_zero.2 fun n => Nat.hyperfilter_le_atTop ((Filter.eventually_ge_atTop n).mono fun j l => UltraRing.mk_mem_pow.2 <| .of_forall fun m =>
    Ideal.pow_le_pow_right (Nat.le_succ_of_le l) (Ideal.Quotient.eq_zero_iff_mem.1 (congrFun h (j, m))))⟩

@[simp] theorem lim_red (a) : lim Λ (red Λ a) = Pat.ultraLimitHom Λ a := RingHom.liftOfRightInverse_comp_apply ..
end

def patchingFunctor (x : StageRingProduct R →+* A) : (∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)) ⥤ ArtinAllFields.OperatorCalculus.Cx A :=
  (⟨ArtinAllFields.OperatorCalculus.pi, ArtinAllFields.OperatorCalculus.piMap, fun _ => rfl, fun _ _ => rfl⟩ : _ ⥤ ArtinAllFields.OperatorCalculus.Cx (StageRingProduct R)) ⋙ (ArtinAllFields.OperatorCalculus.tens x).cx

section
variable {p} [Fact p.Prime] (X : Side p K) (S : ℕ → Set (Pl K)) (x : StageRingProduct R →+* A) (𝔅 : ∀ i : StageIndex₂, Set (GA K N × H × R i.1)) (𝒜 : ℕ → Set (Pos K))

def patch : (∀ i : StageIndex₂, RepCochainComplex (R i.1) H) ⥤ ArtinAllFields.OperatorCalculus.Cx A := Functor.pi (fun i : StageIndex₂ => tot (chains X (S i.2) (𝔅 i) (𝒜 i.2))) ⋙ patchingFunctor x

def patchOp (T : ∀ i : StageIndex₂, Oper N (R i.1) X (S i.2)) : End (patch X S x 𝔅 𝒜) :=
  Functor.whiskerRight (NatTrans.pi fun i => totMap ((T i).nat _ _)) _

def patchRes {𝒜 𝒜' : ℕ → Set (Pos K)} (le : 𝒜' ≤ 𝒜) : patch X S x 𝔅 𝒜 ⟶ patch X S x 𝔅 𝒜' :=
  Functor.whiskerRight (NatTrans.pi fun i : StageIndex₂ => totMap (chainsRestrict X _ _ (le i.2))) _
end

def toPatched (x : StageRingProduct R →+* A) (Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)) (k : ℤ) (v : ∀ i, (Y i).X k) : ((patchingFunctor x).obj Y).X k :=
  letI := x.toAlgebra
  (1 : A) ⊗ₜ[StageRingProduct R] (show (ArtinAllFields.OperatorCalculus.pi Y).X k from v)

abbrev IsHomotopyEquivalence {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} (f : Y ⟶ Y') : Prop := HomologicalComplex.homotopyEquivalences _ _ f

def Carries {𝒞 ι : Type*} [Category 𝒞] {Y Y' : 𝒞} (f : Y ⟶ Y') (a : ι → (Y ⟶ Y)) (b : ι → (Y' ⟶ Y')) : Prop := ∀ T, a T ≫ f = f ≫ b T

variable {p} in
def Oper.Null [Fact p.Prime] {X : Side p K} {S} (T : Oper N A X S) : Prop := ∃ h : ∀ C, Homotopy (T.1 C) 0,
  ∀ C C' φ k i j, (locMap (C := C) (C' := C') (φ := φ) k).f i ≫ (h C').hom i j = (h C).hom i j ≫ (locMap k).f j

variable (T : Set (Pl K))

structure IsTower (V : Tower N K R) : Prop where
  within : ∃ b, ∀ i, Within b (V i)
  mod : ∀ i k, IsMod T ((V i).X k)

structure IsTest (π : Tower M K R) : Prop where
  within : ∃ b, ∀ i, Within b (π i)
  induced : ∃ J J₀, IsCompactOpenSubgroupAt T J ∧ IsCompactOpenSubgroupAt T J₀ ∧ ∀ (i : StageIndex₂) k, ∃ W : Rep.{0} (R i.1) J, IsSmoothRep W ∧ Module.Free (R i.1) W ∧
    (∀ g : J, g.1 ∈ J₀ → ∀ w, ∃ y, W.ρ g w = w + p • y) ∧ Nonempty ((π i).X k ≅ (compactInductionFunctor _ T J).obj W)

def IsSlope (u : ℕ) (π : Tower M K R) : Prop := ∀ k : ℤ, ∃ J, IsCompactOpenSubgroupAt T J ∧ ∀ b : ℕ, ∃ r : ℕ, ∀ i : StageIndex₂, ∃ (W W' : Rep.{0} (R i.1) J) (κ : W ⟶ W'),
  (∀ᶠ g in nhds 1, W.ρ g = 1 ∧ W'.ρ g = 1) ∧
    (∃ (s : W →ₗ[R i.1] Fin r → R i.1) (t : _ →ₗ[R i.1] W') (e : W →ₗ[R i.1] W'), κ.hom.toLinearMap = t ∘ₗ s + p ^ b • e) ∧
    ∃ f g a a', u • 𝟙 ((π i).X k) = f ≫ (compactInductionFunctor _ T J).map κ ≫ g + a ≫ (π i).d (k - 1) k + (π i).d k (k + 1) ≫ a'

end ArtinAllFields.EF.Sh
