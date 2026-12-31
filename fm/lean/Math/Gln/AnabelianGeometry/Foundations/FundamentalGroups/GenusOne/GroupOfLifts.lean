import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.QuotientDatum
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.WeightFiltration.WordWeights
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.CurveWithGaloisAction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.OpenNormalSubgroup
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.ConjugacyClassStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.FreeBasis

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace LA

open HR B

section ExH

variable {K : Type} [Field K] {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
  (l : ℕ) {n : ℕ} (S : Fin n → HPlace (HE.Cl K) L) (H : Subgroup (HE.GK K))

def IsSubgroupActionOnField (mA : H → L ≃+* L) : Prop :=
  (∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x)) ∧
  (∀ g₁ (x : HE.Cl K), mA g₁ (algebraMap _ L x) = algebraMap _ L ((g₁ : HE.GK K) x)) ∧
  (∀ x : L, IsOpen {g₁ : H | mA g₁ x = x}) ∧
  (∀ g₁ i, (S i).1.comap (mA g₁).symm.toRingHom = (S i).1)

variable {H} {mA : H → L ≃+* L}

omit [Algebra (HE.Cl K) L] in
theorem action_one_apply_of_mul (hm : ∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x)) (y : L) : mA 1 y = y := by
  have h := hm 1 1 y
  rw [mul_one] at h
  exact (mA 1).injective h.symm

variable (H)

def liftPairsSubgroup (hm : ∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x)) :
    Subgroup (H × RingAut (CurveWithGaloisAction.CurveTowerField (A := A) l S)) where
  carrier := {x | ∀ y : L, x.2 (algebraMap L _ y) = algebraMap L _ (mA x.1 y)}
  one_mem' := fun y => by
    show algebraMap L _ y = algebraMap L _ (mA 1 y)
    rw [action_one_apply_of_mul hm]
  mul_mem' := fun {x z} hx hz y => by
    show x.2 (z.2 _) = _
    rw [hz y, hx, ← hm]
    rfl
  inv_mem' := fun {x} hx y => by
    show x.2.symm (algebraMap L _ y) = algebraMap L _ (mA x.1⁻¹ y)
    rw [RingEquiv.symm_apply_eq, hx, ← hm, mul_inv_cancel, action_one_apply_of_mul hm]

variable (hm : ∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x))

abbrev ExH : Type := ↥(liftPairsSubgroup (A := A) l S H hm)

def liftGroupEmbedding (e : ExH (A := A) l S H hm) : H × (CurveWithGaloisAction.CurveTowerField (A := A) l S → CurveWithGaloisAction.CurveTowerField (A := A) l S) :=
  (e.1.1, fun z => e.1.2 z)

instance topologicalSpace_liftGroup : TopologicalSpace (ExH (A := A) l S H hm) :=
  TopologicalSpace.induced (liftGroupEmbedding l S H hm) (@instTopologicalSpaceProd _ _ _ (CurveWithGaloisAction.towerPointwiseTopology₂ (A := A) l S))

def liftGroupProjection : ExH (A := A) l S H hm →* H := (MonoidHom.fst _ _).comp (liftPairsSubgroup l S H hm).subtype

end ExH

section ESide

variable {K : Type} [Field K] {E : Type} [Group E] (π : E →* HE.GK K) (H : Subgroup (HE.GK K))

abbrev LiftGroupOver : Type := ↥(H.comap π)

def piH : LiftGroupOver π H →* H := (π.comp (H.comap π).subtype).codRestrict H (fun x => x.2)

def kerToRestrictedKer (f : π.ker) : (piH π H).ker :=
  ⟨⟨f.1, by show π f.1 ∈ H; rw [MonoidHom.mem_ker.mp f.2]; exact H.one_mem⟩, by
    rw [MonoidHom.mem_ker]; apply Subtype.ext; exact MonoidHom.mem_ker.mp f.2⟩

end ESide

section W2

variable (l : ℕ) [Fact l.Prime] {G E E' : Type} [Group G] [TopologicalSpace G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] (pi : E →* G) (pi' : E' →* G)

def BasOut {n : ℕ} (hn : 0 < n) (c' : Fin n → pi'.ker) (x : Fin (n + 1) → pi'.ker) : Prop :=
  HasNonzeroRiemannRochSpace.Setting l x ∧ (∀ i : Fin n, 1 ≤ i.1 → x ⟨i.1 + 1, by omega⟩ = c' i) ∧
  (∀ fi : List (Fin (n + 1)) → pi'.ker → ℤ_[l], HasNonzeroRiemannRochSpace.IsWordCoordinateSystem l x fi →
    fi [0] (c' ⟨0, hn⟩) = 0 ∧ fi [1] (c' ⟨0, hn⟩) = 0 ∧
    (n = 1 → IsUnit (fi [0, 1] (c' ⟨0, hn⟩))) ∧ (2 ≤ n → IsUnit (fi [2] (c' ⟨0, hn⟩)))) ∧
  Subgroup.normalizer (HasNonzeroRiemannRochSpace.ClosedCyclicSubgroup₄ (c' ⟨0, hn⟩) : Set pi'.ker) = HasNonzeroRiemannRochSpace.ClosedCyclicSubgroup₄ (c' ⟨0, hn⟩)

def PurityConclusion {n : ℕ} (c' : Fin n → pi'.ker) (e' : E') : Prop :=
  ∃ Q : ℕ, 2 ≤ Q ∧
    (∀ i, ∃ f : pi'.ker, e' * (c' i : E') * e'⁻¹ = (f : E') * (c' i : E') ^ Q * (f : E')⁻¹) ∧
    ∃ a : ℤ, a ^ 2 ≤ 4 * (Q : ℤ) ∧ ∀ (b : ℕ) (x : pi'.ker), ∃ g ∈ GenusOneLevelSubgroup.LevelSubgroup₆ c' (l ^ b),
      ((g : pi'.ker) : E') =
        (e' * e') * (x : E') * (e' * e')⁻¹ * (e' * (x : E') * e'⁻¹) ^ (-a) * (x : E') ^ Q

def CuspConjugacyLiftingHypothesis {n : ℕ} (hn : 0 < n) (c' : Fin n → pi'.ker) (be0 : pi.ker ≃ₜ* pi'.ker)
    (DD : Set (G × (pi.ker ≃ₜ* pi'.ker))) (g0 : G) (II : Set G) : Prop :=
  (∃ x, BasOut l pi' hn c' x) ∧
  (∀ (e' : E') (i : Fin n), ∃ f : pi'.ker,
    (HasNonzeroRiemannRochSpace.adK pi' e') '' (HasNonzeroRiemannRochSpace.ClosedCyclicSubgroup₄ (c' i) : Set pi'.ker) = (fun z => f * z * f⁻¹) '' (HasNonzeroRiemannRochSpace.ClosedCyclicSubgroup₄ (c' i))) ∧
  (∀ (e : E) (i : Fin n), ∃ f : pi'.ker,
    (fun z => be0 (HasNonzeroRiemannRochSpace.adK pi e (be0.symm z))) '' (HasNonzeroRiemannRochSpace.ClosedCyclicSubgroup₄ (c' i) : Set pi'.ker) =
      (fun z => f * z * f⁻¹) '' (HasNonzeroRiemannRochSpace.ClosedCyclicSubgroup₄ (c' i))) ∧
  (g0, be0) ∈ DD ∧
  (∀ p ∈ DD, ∃ (e : E) (e' : E'), pi e = p.1 ∧ pi' e' = p.1 ∧
    (∀ f, p.2 (HasNonzeroRiemannRochSpace.adK pi e f) = HasNonzeroRiemannRochSpace.adK pi' e' (p.2 f)) ∧
    (∀ (b : ℕ) (f : pi.ker), p.2 f * (be0 f)⁻¹ ∈ GenusOneLevelSubgroup.LevelSubgroup₆ c' (l ^ b)) ∧
    (∀ i, IsConj (p.2 (be0.symm (c' i))) (c' i)) ∧ PurityConclusion l pi' c' e') ∧
  (∀ g ∈ II, ∃ (e : E) (e' : E'), pi e = g ∧ pi' e' = g ∧
    (∀ f : pi.ker, e * f.1 = f.1 * e) ∧ ∀ f : pi'.ker, e' * f.1 = f.1 * e') ∧
  ∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) → ∀ g : G,
    ∃ p ∈ DD, ∃ k : ℕ, ∃ i ∈ II, g⁻¹ * p.1 ^ k * i ∈ N

def LiftingUpToInner (be0 : pi.ker ≃ₜ* pi'.ker) (DD : Set (G × (pi.ker ≃ₜ* pi'.ker))) : Prop :=
  (∀ e : E, ∃ e' : E', pi' e' = pi e ∧ ∀ f, be0 (HasNonzeroRiemannRochSpace.adK pi e f) = HasNonzeroRiemannRochSpace.adK pi' e' (be0 f)) ∧
  ∀ p ∈ DD, ∃ f' : pi'.ker, ∀ f, p.2 f = f' * be0 f * f'⁻¹

end W2

def LiftingUpToInnerTheorem : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (G E E' : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
    [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E']
    (pi : E →* G) (pi' : E' →* G), Continuous pi → Function.Surjective pi →
    Continuous pi' → Function.Surjective pi' →
  ∀ (n : ℕ) (hn : 0 < n) (c' : Fin n → pi'.ker) (be0 : pi.ker ≃ₜ* pi'.ker)
    (DD : Set (G × (pi.ker ≃ₜ* pi'.ker))) (g0 : G) (II : Set G),
    CuspConjugacyLiftingHypothesis l pi pi' hn c' be0 DD g0 II → LiftingUpToInner pi pi' be0 DD

def HasGenusOneTowerModel (l : ℕ) [Fact l.Prime] {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) {n : ℕ} (c : Fin n → π.ker) : Prop :=
  ∃ G' : Subgroup (HE.GK K), IsOpen (G' : Set (HE.GK K)) ∧ G'.Normal ∧
  ∃ (L A : Type) (_ : Field L) (_ : Field A) (_ : Algebra (HE.Cl K) L) (_ : Algebra L A)
    (S : Fin n → HPlace (HE.Cl K) L), IsHyperbolicCurveData (HE.Cl K) L A 1 S ∧
  ∃ (mA : G' → L ≃+* L), IsSubgroupActionOnField S G' mA ∧
  ∃ al0 : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* π.ker, IsInertiaMarking π.ker c l S al0 ∧
  ∃ (DD : Set (G' × (towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* π.ker))) (g0 : G'), (g0, al0) ∈ DD ∧
    (∀ p ∈ DD,
      (∃ gh : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S),
        (∀ x : L, gh (algebraMap L _ x) = algebraMap L _ (mA p.1 x)) ∧
        ∃ e : E, π e = p.1 ∧ MarkingIntertwinesConj π.ker l S gh p.2 e ∧ PurityConclusion l π c e) ∧
      (∀ (b : ℕ) (s : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)), p.2 s * (al0 s)⁻¹ ∈ GenusOneLevelSubgroup.LevelSubgroup₆ c (l ^ b)) ∧
      ∀ i, IsConj (p.2 (al0.symm (c i))) (c i)) ∧
    ∀ N : Subgroup (HE.GK K), N.Normal → IsOpen (N : Set (HE.GK K)) → ∀ g ∈ G',
      ∃ p ∈ DD, ∃ k : ℕ, g⁻¹ * (p.1 : HE.GK K) ^ k ∈ N

def GenusOneTowerModelExists (n : ℕ) : Prop :=
  GenusOneLevelSubgroup.LabelledGenusOneHypotheses n fun _ l _ _ _ _ _ _ _ π c _ _ => HasGenusOneTowerModel l π c

def LiftGroupIsProfinite : Prop :=
  ∀ (p l n : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    (S : Fin n → HPlace (HE.Cl K) L), IsHyperbolicCurveData (HE.Cl K) L A 1 S →
  ∀ (H : Subgroup (HE.GK K)), IsOpen (H : Set (HE.GK K)) → ∀ (mA : H → L ≃+* L) (hA : IsSubgroupActionOnField S H mA),
    IsTopologicalGroup (ExH (A := A) l S H hA.1) ∧ CompactSpace (ExH (A := A) l S H hA.1) ∧
    T2Space (ExH (A := A) l S H hA.1) ∧ TotallyDisconnectedSpace (ExH (A := A) l S H hA.1) ∧
    Continuous (liftGroupProjection (A := A) l S H hA.1) ∧ Function.Surjective (liftGroupProjection (A := A) l S H hA.1) ∧
    ∃ j : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* (liftGroupProjection (A := A) l S H hA.1).ker,
      ∀ σ, (j σ).1.1.1 = 1 ∧ (j σ).1.1.2 = σ.toRingEquiv

def GenusOneModelGivesSolution (n : ℕ) : Prop :=
  LiftingUpToInnerTheorem → GenusOneFreeBasis.GenusOneGroupFreeProL → GenusOneFreeBasis.CuspGroupClassInvariant → LiftGroupIsProfinite → GenusOneLevelSubgroup.LabelledGenusOneHypotheses n fun _ l _ K _ _ _ _ _ π c _ _ =>
    HasGenusOneTowerModel l π c → ∃ G' : Subgroup (HE.GK K), IsOpen (G' : Set (HE.GK K)) ∧ G'.Normal ∧
      SolutionOverOpenNormalSubgroup.HasCurveSolutionOverSubgroup l n 1 G' π c

end LA
end G
end PadicSections
