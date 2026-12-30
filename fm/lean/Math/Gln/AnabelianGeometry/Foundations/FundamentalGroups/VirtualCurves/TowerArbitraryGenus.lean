import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.VirtualCurves.TowerGenusZero
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic

noncomputable section

namespace PadicSections
namespace G

open B HR FrattiniFrame
open Pointwise

variable {K : Type} [Field K]

structure CurveFamilyAnyGenus (p l n : ℕ) (K : Type) [Field K] {E0 : Type} [Group E0] [TopologicalSpace E0]
    (π : E0 →* HE.GK K) where
  g : ℕ
  L : ValuationSubring (HE.Cl K) → Type
  A : ValuationSubring (HE.Cl K) → Type
  [fL : ∀ s, Field (L s)]
  [fA : ∀ s, Field (A s)]
  [aL : ∀ s, Algebra (kF (K := K) p) (L s)]
  [aA : ∀ s, Algebra (L s) (A s)]
  S : ∀ s, Fin n → HPlace (kF (K := K) p) (L s)
  al : ∀ s, towerGaloisGroup₂ (kF (K := K) p) (L s) (A s) l (Set.range (S s)) ≃ₜ* π.ker
  tr : ∀ (g : HE.GK K) (s s' : ValuationSubring (HE.Cl K)), HE.act g s = s' → L s ≃+* L s'

attribute [instance] CurveFamilyAnyGenus.fL CurveFamilyAnyGenus.fA CurveFamilyAnyGenus.aL CurveFamilyAnyGenus.aA

variable {p l n : ℕ} {E0 : Type} [Group E0] [TopologicalSpace E0] [IsTopologicalGroup E0]
  {π : E0 →* HE.GK K}

abbrev PlaceTuplePoints (C : CurveFamilyAnyGenus p l n K π) (r : ℕ) : Type :=
  Σ s : ValuationSubring (HE.Cl K), ℕ × (Fin r → HPlace (kF (K := K) p) (C.L s))

abbrev puncturedTowerField (C : CurveFamilyAnyGenus p l n K π) (s : ValuationSubring (HE.Cl K)) {r : ℕ}
    (P : Fin r → HPlace (kF (K := K) p) (C.L s)) :
    IntermediateField (C.L s) (C.A s) :=
  twT (kF (K := K) p) (C.L s) (C.A s) l (labelledPlaces (C.S s) P)

abbrev puncturedTowerGaloisGroup (C : CurveFamilyAnyGenus p l n K π) (s : ValuationSubring (HE.Cl K)) {r : ℕ}
    (P : Fin r → HPlace (kF (K := K) p) (C.L s)) : Type :=
  towerGaloisGroup₂ (kF (K := K) p) (C.L s) (C.A s) l (labelledPlaces (C.S s) P)

def isFrobeniusTransport (C : CurveFamilyAnyGenus p l n K π) (Gp : Subgroup (HE.GK K)) (s : ValuationSubring (HE.Cl K)) (d : ℕ)
    (th : C.L s ≃+* C.L s) : Prop :=
  ∃ (g : HE.GK K) (hg : HE.act g s = s), g ∈ Gp ∧ HE.Fr p g s d ∧ th = C.tr g s s hg

def vcMarkG (C : CurveFamilyAnyGenus p l n K π) (s : ValuationSubring (HE.Cl K)) {r : ℕ}
    (P : Fin r → HPlace (kF (K := K) p) (C.L s)) {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (F : Subgroup E) (cc : Fin (n + r) → F)
    (al : puncturedTowerGaloisGroup (l := l) C s P ≃ₜ* F) : Prop :=
  ∀ i, ∃ W : towerPlace (kF (K := K) p) (C.L s) (C.A s) l (labelledPlaces (C.S s) P),
    W.1.comap (algebraMap (C.L s) _) = (Fin.append (C.S s) P i).1 ∧
    ∃ f : F, (twStab W).map al.toMulEquiv.toMonoidHom =
      MulAut.conj f • (Subgroup.zpowers (cc i)).topologicalClosure

def vcRelG (C : CurveFamilyAnyGenus p l n K π) (s : ValuationSubring (HE.Cl K)) {r : ℕ}
    (P : Fin r → HPlace (kF (K := K) p) (C.L s)) {E : Type} [Group E] [TopologicalSpace E]
    (F : Subgroup E) (ph : puncturedTowerField (l := l) C s P ≃+* puncturedTowerField (l := l) C s P)
    (al : puncturedTowerGaloisGroup (l := l) C s P ≃ₜ* F) (e : E) : Prop :=
  ∀ σ σ' : puncturedTowerGaloisGroup (l := l) C s P, twIsConj ph σ σ' → ((al σ' : F) : E) = e * (al σ : E) * e⁻¹

def vcOverTh (C : CurveFamilyAnyGenus p l n K π) (s : ValuationSubring (HE.Cl K)) {r : ℕ}
    (P : Fin r → HPlace (kF (K := K) p) (C.L s)) (th : C.L s ≃+* C.L s)
    (ph : puncturedTowerField (l := l) C s P ≃+* puncturedTowerField (l := l) C s P) : Prop :=
  ∀ x : C.L s, ph (algebraMap (C.L s) _ x) = algebraMap (C.L s) _ (th x)

def isFixedPlace₂ (C : CurveFamilyAnyGenus p l n K π) (s : ValuationSubring (HE.Cl K)) (th : C.L s ≃+* C.L s)
    (V : HPlace (kF (K := K) p) (C.L s)) : Prop :=
  V.1.comap th.toRingHom = V.1

structure VcTowG (p l n : ℕ) (K : Type) [Field K] (E0 : Type) [Group E0] [TopologicalSpace E0]
    [IsTopologicalGroup E0] (π : E0 →* HE.GK K) (c0 : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))) (C : CurveFamilyAnyGenus p l n K π) (Gp : Subgroup (HE.GK K)) where
  E : ℕ → Type
  [g : ∀ r, Group (E r)] [t : ∀ r, TopologicalSpace (E r)] [tg : ∀ r, IsTopologicalGroup (E r)]
  [cp : ∀ r, CompactSpace (E r)] [td : ∀ r, TotallyDisconnectedSpace (E r)]
  isOpen_subgroup : IsOpen (Gp : Set (HE.GK K))
  q : Gp →* E 0
  qc : Continuous q
  qs : Function.Surjective q
  pr : ∀ r, E (r + 1) →* E r
  projectionProperty : ∀ r, Continuous (pr r)
  projectionDatum : ∀ r, Function.Surjective (pr r)
  c : ∀ r, Fin (n + r) → (pr r).ker
  fil : ∀ r, (pr (r + 1)).ker →* (pr r).ker
  fil_continuous : ∀ r, Continuous (fil r)
  fil_last : ∀ r, fil r (c (r + 1) (Fin.last (n + r))) = 1
  fil_cast : ∀ r (i : Fin (n + r)), fil r (c (r + 1) (Fin.castSucc i)) = c r i
  q1 : π.ker ≃ₜ* (pr 0).ker
  q1c : ∀ i, q1 (c0 i) = c 0 i
  qq : Subgroup.comap π Gp →* E 1
  liftMap_continuous : Continuous qq
  proj_liftMap : ∀ e : Subgroup.comap π Gp, pr 0 (qq e) = q ⟨π e, e.2⟩
  liftMap_of_mem_ker : ∀ (e : Subgroup.comap π Gp) (he : π e = 1), ((qq e : E 1)) = (q1 ⟨e, he⟩ : E 1)
  qInert : ∀ (g : Gp) (s : ValuationSubring (HE.Cl K)), s ≠ ⊤ → HE.below s ∉ S →
    HE.InertAt (g : HE.GK K) s → q g = 1
  qGeo : ∀ g : Gp, q g = 1 → (∀ z : kF (K := K) p, (g : HE.GK K) (z : HE.Cl K) = z) ∧
    ∀ e : E0, π e = g → ∃ f ∈ π.ker, ∀ x ∈ π.ker, e * x * e⁻¹ = f * x * f⁻¹
  filOnto : ∀ r, Function.Surjective (fil r)
  filKer : ∀ r, (fil r).ker =
    (Subgroup.normalClosure ({c (r + 1) (Fin.last (n + r))} : Set (pr (r + 1)).ker)).topologicalClosure
  fl : ∀ r, E (r + 2) →* E (r + 1)
  auxiliary_property₃ : ∀ r, Continuous (fl r)
  kernel_auxiliary_relation : ∀ r (x : (pr (r + 1)).ker), fl r x = (fil r x : E (r + 1))
  filtration_projection_compat : ∀ r (y : E (r + 2)), pr r (fl r y) = pr r (pr (r + 1) y)
  keeps : ∀ r (y : E (r + 1)) (i : Fin (n + r)), ∃ f ∈ (pr r).ker,
    (fun z => y * z * y⁻¹) '' (closedCyclicSubgroup (fun j => ((c r j : (pr r).ker) : E (r + 1))) i : Set (E (r + 1))) =
      (fun z => f * z * f⁻¹) '' (closedCyclicSubgroup (fun j => ((c r j : (pr r).ker) : E (r + 1))) i : Set (E (r + 1)))
  Wt : ∀ (r : ℕ) (x : PlaceTuplePoints C r), (puncturedTowerGaloisGroup (l := l) C x.1 x.2.2 ≃ₜ* (pr r).ker) →
    (puncturedTowerField (l := l) C x.1 x.2.2 ≃+* puncturedTowerField (l := l) C x.1 x.2.2) → E (r + 1) → Prop

attribute [instance] VcTowG.g VcTowG.t VcTowG.tg VcTowG.cp VcTowG.td

section Out

variable {c0 : Fin n → π.ker} {S : Set (ValuationSubring K)} {PL : Set (ValuationSubring (HE.Cl K))}
  {C : CurveFamilyAnyGenus p l n K π} {Gp : Subgroup (HE.GK K)}

def vcDownG (T : VcTowG p l n K E0 π c0 S PL C Gp) : (r : ℕ) → T.E r →* T.E 0
  | 0 => MonoidHom.id _
  | r + 1 => (vcDownG T r).comp (T.pr r)

def isAdmittedFamilyWitness (T : VcTowG p l n K E0 π c0 S PL C Gp) (r : ℕ) (x : PlaceTuplePoints C r)
    (al : puncturedTowerGaloisGroup (l := l) C x.1 x.2.2 ≃ₜ* (T.pr r).ker)
    (ph : puncturedTowerField (l := l) C x.1 x.2.2 ≃+* puncturedTowerField (l := l) C x.1 x.2.2) (e : T.E (r + 1)) : Prop :=
  Function.Injective x.2.2 ∧ (∀ j i, x.2.2 j ≠ C.S x.1 i) ∧
    vcMarkG C x.1 x.2.2 (T.pr r).ker (T.c r) al ∧
    (∃ th, isFrobeniusTransport C Gp x.1 x.2.1 th ∧ vcOverTh C x.1 x.2.2 th ph) ∧
    vcRelG C x.1 x.2.2 (T.pr r).ker ph al e

def hasAdmittedFamilyWitness (T : VcTowG p l n K E0 π c0 S PL C Gp) (r : ℕ) (x : PlaceTuplePoints C r) (h : T.E r) : Prop :=
  ∃ (al : puncturedTowerGaloisGroup (l := l) C x.1 x.2.2 ≃ₜ* (T.pr r).ker)
    (ph : puncturedTowerField (l := l) C x.1 x.2.2 ≃+* puncturedTowerField (l := l) C x.1 x.2.2) (e : T.E (r + 1)),
    T.Wt r x al ph e ∧ T.pr r e = h

def towerKernelConjEquiv (T : VcTowG p l n K E0 π c0 S PL C Gp) (r : ℕ) (y : T.E (r + 1)) :
    (T.pr r).ker ≃ₜ* (T.pr r).ker where
  toFun x := ⟨y * x * y⁻¹, (T.pr r).normal_ker.conj_mem x x.2 y⟩
  invFun x := ⟨y⁻¹ * x * y, by simpa using (T.pr r).normal_ker.conj_mem x x.2 y⁻¹⟩
  left_inv x := by ext; simp [mul_assoc]
  right_inv x := by ext; simp [mul_assoc]
  map_mul' x z := by ext; simp [mul_assoc]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const

def familyCompKeepsPlaceOver (s : ValuationSubring (HE.Cl K)) {r : ℕ} (P : Fin r → HPlace (kF (K := K) p) (C.L s))
    (ph : puncturedTowerField (l := l) C s P ≃+* puncturedTowerField (l := l) C s P) (ga : puncturedTowerGaloisGroup (l := l) C s P)
    (y : HPlace (kF (K := K) p) (C.L s)) : Prop :=
  ∃ W : towerPlace (kF (K := K) p) (C.L s) (C.A s) l (labelledPlaces (C.S s) P),
    W.1.comap (algebraMap (C.L s) _) = y.1 ∧ W.1.comap (ph.trans ga.toRingEquiv).toRingHom = W.1

structure VcTowOutG (T : VcTowG p l n K E0 π c0 S PL C Gp) : Prop where
  sound : ∀ r x al ph e, T.Wt r x al ph e → isAdmittedFamilyWitness T r x al ph e ∧ x.1 ∈ PL ∧
    ∀ th, isFrobeniusTransport C Gp x.1 x.2.1 th → vcOverTh C x.1 x.2.2 th ph → ∀ j, isFixedPlace₂ C x.1 th (x.2.2 j)
  wt0 : ∀ x al ph e, T.Wt 0 x al ph e →
    (∃ f ∈ (T.pr 0).ker, ∀ (σ : puncturedTowerGaloisGroup (l := l) C x.1 x.2.2)
      (τ : towerGaloisGroup₂ (kF (K := K) p) (C.L x.1) (C.A x.1) l (Set.range (C.S x.1))), IsRes l σ τ →
        ((al σ : (T.pr 0).ker) : T.E 1) = f * (T.q1 (C.al x.1 τ) : T.E 1) * f⁻¹) ∧
    ∃ g : Gp, T.pr 0 e = T.q g ∧ HE.Fr p (g : HE.GK K) x.1 x.2.1
  ex : ∀ (r : ℕ) (x : PlaceTuplePoints C r), x.1 ∈ PL → Function.Injective x.2.2 → (∀ j i, x.2.2 j ≠ C.S x.1 i) →
    ∀ (g : Gp) (hg : HE.act (g : HE.GK K) x.1 = x.1), HE.Fr p (g : HE.GK K) x.1 x.2.1 →
      (∀ j, isFixedPlace₂ C x.1 (C.tr g x.1 x.1 hg) (x.2.2 j)) →
      ∃ h : T.E r, vcDownG T r h = T.q g ∧ hasAdmittedFamilyWitness T r x h
  new : ∀ r x al ph e, T.Wt r x al ph e →
    ∀ y : HPlace (kF (K := K) p) (C.L x.1), (∀ i, C.S x.1 i ≠ y) → (∀ j, x.2.2 j ≠ y) →
      ∀ ga : puncturedTowerGaloisGroup (l := l) C x.1 x.2.2, familyCompKeepsPlaceOver x.1 x.2.2 ph ga y →
      ∃ (alp : puncturedTowerGaloisGroup (l := l) C x.1 (Fin.snoc x.2.2 y) ≃ₜ* (T.pr (r + 1)).ker)
        (php : puncturedTowerField (l := l) C x.1 (Fin.snoc x.2.2 y) ≃+* puncturedTowerField (l := l) C x.1 (Fin.snoc x.2.2 y))
        (ep : T.E (r + 2)),
        T.Wt (r + 1) ⟨x.1, x.2.1, Fin.snoc x.2.2 y⟩ alp php ep ∧
        T.pr (r + 1) ep = ((al ga : (T.pr r).ker) : T.E (r + 1)) * e ∧
        ∀ σp σ, IsRes l σp σ → T.fil r (alp σp) = al σ
  old : ∀ (r : ℕ) (x : PlaceTuplePoints C (r + 1)) alp php ep, T.Wt (r + 1) x alp php ep →
    ∃ (al : puncturedTowerGaloisGroup (l := l) C x.1 (Fin.init x.2.2) ≃ₜ* (T.pr r).ker)
      (ph : puncturedTowerField (l := l) C x.1 (Fin.init x.2.2) ≃+* puncturedTowerField (l := l) C x.1 (Fin.init x.2.2))
      (e : T.E (r + 1)) (ga : puncturedTowerGaloisGroup (l := l) C x.1 (Fin.init x.2.2)),
      T.Wt r ⟨x.1, x.2.1, Fin.init x.2.2⟩ al ph e ∧
      familyCompKeepsPlaceOver x.1 (Fin.init x.2.2) ph ga (x.2.2 (Fin.last r)) ∧
      T.pr (r + 1) ep = ((al ga : (T.pr r).ker) : T.E (r + 1)) * e ∧
      ∀ σp σ, IsRes l σp σ → T.fil r (alp σp) = al σ
  inn : ∀ r x al ph e, T.Wt r x al ph e → ∀ ga : puncturedTowerGaloisGroup (l := l) C x.1 x.2.2,
    T.Wt r x al (ph.trans ga.toRingEquiv) (((al ga : (T.pr r).ker) : T.E (r + 1)) * e)
  adj : ∀ r x al ph e, T.Wt r x al ph e → ∀ y : T.E (r + 1), vcDownG T (r + 1) y = 1 →
    T.Wt r x (al.trans (towerKernelConjEquiv T r y)) ph (y * e * y⁻¹)
  powW : ∀ r x al ph e, T.Wt r x al ph e → ∀ k : ℕ, 1 ≤ k →
    T.Wt r ⟨x.1, x.2.1 * k, x.2.2⟩ al ((ph : RingAut (puncturedTowerField (l := l) C x.1 x.2.2)) ^ k) (e ^ k)
  conjW : ∀ r x al ph e, T.Wt r x al ph e → ∀ (y : T.E (r + 1)) (σ : Gp),
    vcDownG T (r + 1) y = T.q σ →
      ∃ P' : Fin r → HPlace (kF (K := K) p) (C.L (HE.act (σ : HE.GK K) x.1)),
        (∀ j, (P' j).1 = (x.2.2 j).1.comap (C.tr σ x.1 _ rfl).symm.toRingHom) ∧
        ∃ gh : puncturedTowerField (l := l) C x.1 x.2.2 ≃+* puncturedTowerField (l := l) C (HE.act (σ : HE.GK K) x.1) P',
          (∀ z : C.L x.1, gh (algebraMap (C.L x.1) _ z) = algebraMap _ _ (C.tr σ x.1 _ rfl z)) ∧
          ∃ (al' : puncturedTowerGaloisGroup (l := l) C (HE.act (σ : HE.GK K) x.1) P' ≃ₜ* (T.pr r).ker)
            (ph' : puncturedTowerField (l := l) C (HE.act (σ : HE.GK K) x.1) P' ≃+*
              puncturedTowerField (l := l) C (HE.act (σ : HE.GK K) x.1) P'),
            (∀ z, ph' (gh z) = gh (ph z)) ∧
            (∀ τ τ', (∀ z, τ' (gh z) = gh (τ z)) → al' τ' = towerKernelConjEquiv T r y (al τ)) ∧
            T.Wt r ⟨HE.act (σ : HE.GK K) x.1, x.2.1, P'⟩ al' ph' (y * e * y⁻¹)
  conjE : ∀ (r : ℕ) (x : PlaceTuplePoints C r) (h : T.E r), hasAdmittedFamilyWitness T r x h → ∀ (y : T.E r) (σ : Gp),
    vcDownG T r y = T.q σ →
      ∃ P' : Fin r → HPlace (kF (K := K) p) (C.L (HE.act (σ : HE.GK K) x.1)),
        (∀ j, (P' j).1 = (x.2.2 j).1.comap (C.tr σ x.1 _ rfl).symm.toRingHom) ∧
        hasAdmittedFamilyWitness T r ⟨HE.act (σ : HE.GK K) x.1, x.2.1, P'⟩ (y * h * y⁻¹)
  conj : ∀ (r : ℕ) (x : PlaceTuplePoints C r) (h h' : T.E r), hasAdmittedFamilyWitness T r x h → hasAdmittedFamilyWitness T r x h' →
    ∃ k : T.E r, vcDownG T r k = 1 ∧ h' = k * h * k⁻¹
  pow : ∀ (r : ℕ) (x : PlaceTuplePoints C r) (h : T.E r), hasAdmittedFamilyWitness T r x h → ∀ k : ℕ, 1 ≤ k →
    hasAdmittedFamilyWitness T r ⟨x.1, x.2.1 * k, x.2.2⟩ (h ^ k)
  dense : ∀ r : ℕ, closure {h : T.E r | ∃ x : PlaceTuplePoints C r, hasAdmittedFamilyWitness T r x h} = Set.univ

end Out

end G
end PadicSections

end
