import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.VirtualCurves.GroupInduction

noncomputable section

namespace PadicSections
namespace G

open HR

variable {K : Type} [Field K]

def vcPts (p : ℕ) {n r : ℕ} (a : Fin n → Option (kF (K := K) p)) (P : Fin r → kF (K := K) p) :
    Fin (n + r) → Option (kF (K := K) p) :=
  Fin.append a (fun j => some (P j))

def vcOverA (p : ℕ) {n : ℕ} (Fm : PlaceCalculusFamily K) (hn : Fm.n = n) (s : ValuationSubring (HE.Cl K))
    (a : Fin n → Option (kF (K := K) p)) : Prop :=
  ∀ i, Option.map Subtype.val (a i) = Fm.a s (Fin.cast hn.symm i)

structure VcTow (p l n : ℕ) (K : Type) [Field K] (E0 : Type) [Group E0] [TopologicalSpace E0]
    [IsTopologicalGroup E0] (π : E0 →* HE.GK K) (c0 : Fin n → π.ker) (S : Set (ValuationSubring K))
    (Fm : PlaceCalculusFamily K) (hn : Fm.n = n)
    (als : ∀ s : ValuationSubring (HE.Cl K), s ∈ Fm.PL → ∀ a : Fin n → Option (kF (K := K) p),
      vcOverA p Fm hn s a → MarkedLineGaloisGroup l a ≃ₜ* π.ker) (Gp : Subgroup (HE.GK K)) where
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
  Wt : ∀ (r : ℕ) (x : PlaceDegreeTuple K r) (a : Fin n → Option (kF (K := K) p)) (P : Fin r → kF (K := K) p),
    (MarkedLineGaloisGroup l (vcPts p a P) ≃ₜ* (pr r).ker) → (MarkedLineTower l (vcPts p a P) ≃+* MarkedLineTower l (vcPts p a P)) →
    E (r + 1) → Prop

attribute [instance] VcTow.g VcTow.t VcTow.tg VcTow.cp VcTow.td

section Out

variable {p l n : ℕ} {E0 : Type} [Group E0] [TopologicalSpace E0] [IsTopologicalGroup E0]
  {π : E0 →* HE.GK K} {c0 : Fin n → π.ker} {S : Set (ValuationSubring K)} {Fm : PlaceCalculusFamily K}
  {hn : Fm.n = n} {als : ∀ s : ValuationSubring (HE.Cl K), s ∈ Fm.PL → ∀ a : Fin n → Option (kF (K := K) p),
      vcOverA p Fm hn s a → MarkedLineGaloisGroup l a ≃ₜ* π.ker} {Gp : Subgroup (HE.GK K)}

def vcDown (T : VcTow p l n K E0 π c0 S Fm hn als Gp) : (r : ℕ) → T.E r →* T.E 0
  | 0 => MonoidHom.id _
  | r + 1 => (vcDown T r).comp (T.pr r)

def isAdmittedTowerWitness (T : VcTow p l n K E0 π c0 S Fm hn als Gp) (r : ℕ) (x : PlaceDegreeTuple K r)
    (a : Fin n → Option (kF (K := K) p)) (P : Fin r → kF (K := K) p)
    (al : MarkedLineGaloisGroup l (vcPts p a P) ≃ₜ* (T.pr r).ker) (ph : MarkedLineTower l (vcPts p a P) ≃+* MarkedLineTower l (vcPts p a P))
    (e : T.E (r + 1)) : Prop :=
  vcOverA p Fm hn x.1 a ∧ (∀ j, ((P j : kF (K := K) p) : HE.Cl K) = x.2.2 j) ∧
    PtNorm (vcPts p a P) ∧ Mark (T.pr r).ker (T.c r) l (vcPts p a P) al ∧
    FixesLineCoordinate l (vcPts p a P) ph ∧ ActsAsPowOnConstants l (vcPts p a P) (p ^ x.2.1) ph ∧
    Rel (T.pr r).ker l (vcPts p a P) ph al e

def hasAdmittedTowerWitness (T : VcTow p l n K E0 π c0 S Fm hn als Gp) (r : ℕ) (x : PlaceDegreeTuple K r) (h : T.E r) : Prop :=
  ∃ (a : Fin n → Option (kF (K := K) p)) (P : Fin r → kF (K := K) p)
    (al : MarkedLineGaloisGroup l (vcPts p a P) ≃ₜ* (T.pr r).ker) (ph : MarkedLineTower l (vcPts p a P) ≃+* MarkedLineTower l (vcPts p a P))
    (e : T.E (r + 1)), T.Wt r x a P al ph e ∧ T.pr r e = h

def towerKernelConj (T : VcTow p l n K E0 π c0 S Fm hn als Gp) (r : ℕ) (y : T.E (r + 1)) :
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

def vcResRel {r : ℕ} (a : Fin n → Option (kF (K := K) p)) (P : Fin r → kF (K := K) p)
    (y : kF (K := K) p) (σp : MarkedLineGaloisGroup l (vcPts p a (Fin.snoc P y))) (σ : MarkedLineGaloisGroup l (vcPts p a P)) : Prop :=
  ∀ (z : MarkedLineTower l (vcPts p a P)) (z' : MarkedLineTower l (vcPts p a (Fin.snoc P y))),
    (z : AlgebraicClosure (RatFunc (kF (K := K) p))) = z' →
      ((σ z : MarkedLineTower l (vcPts p a P)) : AlgebraicClosure (RatFunc (kF (K := K) p))) = (σp z' : _)

def compKeepsPlaceOver {m : ℕ} (b : Fin m → Option (kF (K := K) p)) (ph : MarkedLineTower l b ≃+* MarkedLineTower l b) (ga : MarkedLineGaloisGroup l b)
    (y : kF (K := K) p) : Prop :=
  ∃ W : towerPlace (kF (K := K) p) (RatFunc (kF (K := K) p))
      (AlgebraicClosure (RatFunc (kF (K := K) p))) l (ptS b),
    twOverSet (kF (K := K) p) (RatFunc (kF (K := K) p)) {V | OverPt (some y) V} _ W.1 ∧
    W.1.comap (ph.trans ga.toRingEquiv).toRingHom = W.1

structure VcTowOut (T : VcTow p l n K E0 π c0 S Fm hn als Gp) : Prop where
  sound : ∀ r x a P al ph e, T.Wt r x a P al ph e → isAdmittedTowerWitness T r x a P al ph e ∧ x.1 ∈ Fm.PL ∧
    (∀ i, Option.map (fun z => z ^ (p ^ x.2.1)) (a i) = a i) ∧ ∀ j, P j ^ (p ^ x.2.1) = P j
  wt0 : ∀ x a P al ph e, T.Wt 0 x a P al ph e →
    (∃ (hs : x.1 ∈ Fm.PL) (ho : vcOverA p Fm hn x.1 (vcPts p a P)), ∃ f ∈ (T.pr 0).ker, ∀ σ : MarkedLineGaloisGroup l (vcPts p a P),
      ((al σ : (T.pr 0).ker) : T.E 1) = f * (T.q1 (als x.1 hs (vcPts p a P) ho σ) : T.E 1) * f⁻¹) ∧
    ∃ g : Gp, T.pr 0 e = T.q g ∧ HE.Fr p (g : HE.GK K) x.1 x.2.1
  ex : ∀ (r : ℕ) (x : PlaceDegreeTuple K r), x.1 ∈ Fm.PL → Function.Injective x.2.2 →
    (∀ j, x.2.2 j ^ (p ^ x.2.1) = x.2.2 j ∧ ¬ ∃ i, Fm.a x.1 i = some (x.2.2 j)) →
    ∀ g : Gp, HE.Fr p (g : HE.GK K) x.1 x.2.1 → ∃ h : T.E r, vcDown T r h = T.q g ∧ hasAdmittedTowerWitness T r x h
  new : ∀ r x a P al ph e, T.Wt r x a P al ph e →
    ∀ y : kF (K := K) p, (∀ i, a i ≠ some y) → (∀ j, P j ≠ y) → ∀ ga : MarkedLineGaloisGroup l (vcPts p a P),
      compKeepsPlaceOver (vcPts p a P) ph ga y →
      ∃ (alp : MarkedLineGaloisGroup l (vcPts p a (Fin.snoc P y)) ≃ₜ* (T.pr (r + 1)).ker)
        (php : MarkedLineTower l (vcPts p a (Fin.snoc P y)) ≃+* MarkedLineTower l (vcPts p a (Fin.snoc P y)))
        (ep : T.E (r + 2)),
        T.Wt (r + 1) (x.1, x.2.1, Fin.snoc x.2.2 (y : HE.Cl K)) a (Fin.snoc P y) alp php ep ∧
        T.pr (r + 1) ep = ((al ga : (T.pr r).ker) : T.E (r + 1)) * e ∧
        ∀ σp σ, vcResRel a P y σp σ → T.fil r (alp σp) = al σ
  old : ∀ (r : ℕ) (x : PlaceDegreeTuple K (r + 1)) a (P : Fin r → kF (K := K) p) (y : kF (K := K) p) alp php ep,
    T.Wt (r + 1) x a (Fin.snoc P y) alp php ep →
    ∃ (al : MarkedLineGaloisGroup l (vcPts p a P) ≃ₜ* (T.pr r).ker) (ph : MarkedLineTower l (vcPts p a P) ≃+* MarkedLineTower l (vcPts p a P))
      (e : T.E (r + 1)) (ga : MarkedLineGaloisGroup l (vcPts p a P)),
      T.Wt r (x.1, x.2.1, Fin.init x.2.2) a P al ph e ∧ compKeepsPlaceOver (vcPts p a P) ph ga y ∧
      T.pr (r + 1) ep = ((al ga : (T.pr r).ker) : T.E (r + 1)) * e ∧
      ∀ σp σ, vcResRel a P y σp σ → T.fil r (alp σp) = al σ
  inn : ∀ r x a P al ph e, T.Wt r x a P al ph e → ∀ ga : MarkedLineGaloisGroup l (vcPts p a P),
    T.Wt r x a P al (ph.trans ga.toRingEquiv) (((al ga : (T.pr r).ker) : T.E (r + 1)) * e)
  adj : ∀ r x a P al ph e, T.Wt r x a P al ph e → ∀ y : T.E (r + 1), vcDown T (r + 1) y = 1 →
    T.Wt r x a P (al.trans (towerKernelConj T r y)) ph (y * e * y⁻¹)
  conjE : ∀ (r : ℕ) (x : PlaceDegreeTuple K r) (h : T.E r), hasAdmittedTowerWitness T r x h → ∀ (y : T.E r) (σ : Gp),
    vcDown T r y = T.q σ →
      hasAdmittedTowerWitness T r (HE.act (σ : HE.GK K) x.1, x.2.1, fun j => (σ : HE.GK K) (x.2.2 j)) (y * h * y⁻¹)
  conj : ∀ (r : ℕ) (x : PlaceDegreeTuple K r) (h h' : T.E r), hasAdmittedTowerWitness T r x h → hasAdmittedTowerWitness T r x h' →
    ∃ k : T.E r, vcDown T r k = 1 ∧ h' = k * h * k⁻¹
  pow : ∀ (r : ℕ) (x : PlaceDegreeTuple K r) (h : T.E r), hasAdmittedTowerWitness T r x h → ∀ k : ℕ, 1 ≤ k →
    hasAdmittedTowerWitness T r (x.1, x.2.1 * k, x.2.2) (h ^ k)
  dense : ∀ r : ℕ, closure {h : T.E r | ∃ x : PlaceDegreeTuple K r, hasAdmittedTowerWitness T r x h} = Set.univ

end Out

end G
end PadicSections

end
