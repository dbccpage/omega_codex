import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CrossedProducts.Basic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProducts
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.SplitTowers.GaloisAction

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime (F H0 g α β ρ)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace ClosedSurfaceGroupGalois.L0

structure ArithAtEveryPrime (X : BaseAtEveryPrime p) where
  G1 : Subgroup (padicAbsGaloisGroup p)
  G1_open : IsOpen (G1 : Set (padicAbsGaloisGroup p))
  ρ1 : G1 → MulAut X.F
  co : G1 → G1 → X.F
  cont : Continuous fun q : G1 × X.F => ρ1 q.1 q.2
  co_cont : Continuous fun q : G1 × G1 => co q.1 q.2
  ρ_mul : ∀ (s t : G1) (y : X.F), ρ1 s (ρ1 t y) = co s t * ρ1 (s * t) y * (co s t)⁻¹
  co_co : ∀ s t u : G1, ρ1 s (co t u) * co s (t * u) = co s t * co (s * t) u
  co_one_left : ∀ t : G1, co 1 t = 1
  co_one_right : ∀ s : G1, co s 1 = 1
  co_in : ∀ s t : G1, (s : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → (t : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → co s t = 1
  mem : ∀ τ : padicInertiaSubgroup p, τ ∈ X.H0 ↔ (τ : padicAbsGaloisGroup p) ∈ G1
  res : ∀ (τ : X.H0) (σ : G1), (σ : padicAbsGaloisGroup p) = ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) → ρ1 σ = X.ρ τ
  ht : AbsoluteGrothendieck.CrossedProductExtension.L0.HomologyIsHodgeTate ρ1

namespace ArithAtEveryPrime
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceGroupGalois.L0.Arith
variable {X : BaseAtEveryPrime p} (A : ArithAtEveryPrime X)

@[simp] theorem ρ_one : A.ρ1 1 = 1 := by rw [A.res 1 1 rfl, map_one]
attribute [simp] co_one_left co_one_right

theorem ρ_mul' (s t : A.G1) (y : X.F) : A.ρ1 (s * t) y = (A.co s t)⁻¹ * A.ρ1 s (A.ρ1 t y) * A.co s t := by
  rw [A.ρ_mul]; group

theorem ρ_inv_ρ (s : A.G1) (y : X.F) : A.ρ1 s⁻¹ (A.ρ1 s y) = A.co s⁻¹ s * y * (A.co s⁻¹ s)⁻¹ := by
  rw [A.ρ_mul, inv_mul_cancel, A.ρ_one]; rfl

theorem ρ_ρ_inv (s : A.G1) (y : X.F) : A.ρ1 s (A.ρ1 s⁻¹ y) = A.co s s⁻¹ * y * (A.co s s⁻¹)⁻¹ := by
  rw [A.ρ_mul, mul_inv_cancel, A.ρ_one]; rfl

theorem ρ_co_inv (s : A.G1) : A.ρ1 s (A.co s⁻¹ s) = A.co s s⁻¹ := by
  have h := A.co_co s s⁻¹ s
  simpa using h

theorem co_small (N : Subgroup X.F) (hN : IsOpen (N : Set X.F)) : ∃ U : Subgroup (padicAbsGaloisGroup p),
    IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ U ≤ A.G1 ∧
      ∀ s t : A.G1, (s : padicAbsGaloisGroup p) ∈ U → (t : padicAbsGaloisGroup p) ∈ U → A.co s t ∈ N := by
  have h1 : (fun q : A.G1 × A.G1 => A.co q.1 q.2) ⁻¹' (N : Set X.F) ∈ nhds ((1, 1) : A.G1 × A.G1) :=
    (hN.preimage A.co_cont).mem_nhds (by simp)
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 h1
  obtain ⟨w, hw, hwo, hw1⟩ := mem_nhds_iff.1 (Filter.inter_mem hu hv)
  have hV : IsOpen (Subtype.val '' w) := A.G1_open.isOpenEmbedding_subtypeVal.isOpenMap _ hwo
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV ⟨1, hw1, rfl⟩
  refine ⟨U.toSubgroup, U.isOpen, fun g hg => ?_, fun s t hs ht => ?_⟩
  · obtain ⟨g', -, rfl⟩ := hU hg
    exact g'.2
  · obtain ⟨s', hs', e1⟩ := hU hs
    obtain ⟨t', ht', e2⟩ := hU ht
    obtain rfl : s' = s := Subtype.ext e1
    obtain rfl : t' = t := Subtype.ext e2
    exact huv (Set.mk_mem_prod (hw hs').1 (hw ht').2)

end ArithAtEveryPrime

end ClosedSurfaceGroupGalois.L0

namespace ClosedSurfaceTowers.CrossedProductTowers
open ClosedSurfaceGroupGalois.L0

@[ext] structure GaloisCrossedProductAtEveryPrime {X : BaseAtEveryPrime p} (A : ClosedSurfaceGroupGalois.L0.ArithAtEveryPrime X) : Type where
  left : X.F
  right : A.G1

namespace GaloisCrossedProductAtEveryPrime
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.GaloisCrossedProduct
variable {X : BaseAtEveryPrime p} {A : ClosedSurfaceGroupGalois.L0.ArithAtEveryPrime X}

instance instMul : Mul (GaloisCrossedProductAtEveryPrime A) := ⟨fun a b => ⟨a.left * A.ρ1 a.right b.left * A.co a.right b.right, a.right * b.right⟩⟩

instance instOne : One (GaloisCrossedProductAtEveryPrime A) := ⟨⟨1, 1⟩⟩

instance instInv : Inv (GaloisCrossedProductAtEveryPrime A) := ⟨fun a => ⟨(A.co a.right⁻¹ a.right)⁻¹ * A.ρ1 a.right⁻¹ a.left⁻¹, a.right⁻¹⟩⟩

@[simp] theorem mul_left (a b : GaloisCrossedProductAtEveryPrime A) : (a * b).left = a.left * A.ρ1 a.right b.left * A.co a.right b.right := rfl

@[simp] theorem mul_right (a b : GaloisCrossedProductAtEveryPrime A) : (a * b).right = a.right * b.right := rfl

@[simp] theorem one_left : (1 : GaloisCrossedProductAtEveryPrime A).left = 1 := rfl

@[simp] theorem one_right : (1 : GaloisCrossedProductAtEveryPrime A).right = 1 := rfl

@[simp] theorem inv_left (a : GaloisCrossedProductAtEveryPrime A) : a⁻¹.left = (A.co a.right⁻¹ a.right)⁻¹ * A.ρ1 a.right⁻¹ a.left⁻¹ := rfl

@[simp] theorem inv_right (a : GaloisCrossedProductAtEveryPrime A) : a⁻¹.right = a.right⁻¹ := rfl

instance instGroup : Group (GaloisCrossedProductAtEveryPrime A) := Group.ofLeftAxioms
  (fun a b c => by
    refine GaloisCrossedProductAtEveryPrime.ext ?_ (mul_assoc _ _ _)
    simp only [mul_left, mul_right, map_mul, A.ρ_mul, mul_assoc, A.co_co, inv_mul_cancel_left])
  (fun a => GaloisCrossedProductAtEveryPrime.ext (by simp) (by simp))
  (fun a => GaloisCrossedProductAtEveryPrime.ext (by simp [mul_assoc]) (by simp))

def inl : X.F →* GaloisCrossedProductAtEveryPrime A where
  toFun v := ⟨v, 1⟩
  map_one' := rfl
  map_mul' v w := GaloisCrossedProductAtEveryPrime.ext (by simp) (by simp)

def inr (s : A.G1) : GaloisCrossedProductAtEveryPrime A := ⟨1, s⟩

def rightHom : GaloisCrossedProductAtEveryPrime A →* A.G1 where
  toFun := GaloisCrossedProductAtEveryPrime.right
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem left_inl (v : X.F) : (inl v : GaloisCrossedProductAtEveryPrime A).left = v := rfl

@[simp] theorem right_inl (v : X.F) : (inl v : GaloisCrossedProductAtEveryPrime A).right = 1 := rfl

@[simp] theorem left_inr (s : A.G1) : (inr s : GaloisCrossedProductAtEveryPrime A).left = 1 := rfl

@[simp] theorem right_inr (s : A.G1) : (inr s : GaloisCrossedProductAtEveryPrime A).right = s := rfl

@[simp] theorem rightHom_eq (a : GaloisCrossedProductAtEveryPrime A) : rightHom a = a.right := rfl

theorem inl_injective : Function.Injective (inl : X.F → GaloisCrossedProductAtEveryPrime A) := fun _ _ h => congrArg GaloisCrossedProductAtEveryPrime.left h

@[simp] theorem inl_inj {v w : X.F} : (inl v : GaloisCrossedProductAtEveryPrime A) = inl w ↔ v = w := inl_injective.eq_iff

theorem inl_left_mul_inr_right (a : GaloisCrossedProductAtEveryPrime A) : inl a.left * inr a.right = a := GaloisCrossedProductAtEveryPrime.ext (by simp) (by simp)

theorem inr_one : (inr 1 : GaloisCrossedProductAtEveryPrime A) = 1 := rfl

theorem inr_mul_inr (s t : A.G1) : (inr s * inr t : GaloisCrossedProductAtEveryPrime A) = inl (A.co s t) * inr (s * t) :=
  GaloisCrossedProductAtEveryPrime.ext (by simp) (by simp)

theorem mul_inl (a : GaloisCrossedProductAtEveryPrime A) (v : X.F) : a * inl v = inl (a.left * A.ρ1 a.right v * a.left⁻¹) * a :=
  GaloisCrossedProductAtEveryPrime.ext (by simp) (by simp)

theorem conj_inl (a : GaloisCrossedProductAtEveryPrime A) (v : X.F) : a * inl v * a⁻¹ = inl (a.left * A.ρ1 a.right v * a.left⁻¹) := by
  rw [mul_inl, mul_inv_cancel_right]

theorem inl_aut (s : A.G1) (v : X.F) : (inl (A.ρ1 s v) : GaloisCrossedProductAtEveryPrime A) = inr s * inl v * (inr s)⁻¹ := by
  rw [conj_inl]; simp

theorem eq_inl (a : GaloisCrossedProductAtEveryPrime A) (h : a.right = 1) : a = inl a.left := GaloisCrossedProductAtEveryPrime.ext rfl h

instance instTopologicalSpace : TopologicalSpace (GaloisCrossedProductAtEveryPrime A) := TopologicalSpace.induced (fun a => (a.left, a.right)) inferInstance

theorem continuous_pair : Continuous fun a : GaloisCrossedProductAtEveryPrime A => (a.left, a.right) := continuous_induced_dom

theorem continuous_left : Continuous (GaloisCrossedProductAtEveryPrime.left : GaloisCrossedProductAtEveryPrime A → X.F) := continuous_pair.fst

theorem continuous_right : Continuous (GaloisCrossedProductAtEveryPrime.right : GaloisCrossedProductAtEveryPrime A → A.G1) := continuous_pair.snd

end GaloisCrossedProductAtEveryPrime

end ClosedSurfaceTowers.CrossedProductTowers

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct
