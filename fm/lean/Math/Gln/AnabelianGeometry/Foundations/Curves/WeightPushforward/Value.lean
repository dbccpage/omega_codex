import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.WeightPushforward.Part01
import Gln.AnabelianGeometry.Foundations.Curves.WeightPushforward.FixedPlaceStatements
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.ClassFunction

noncomputable section

namespace PadicSections
namespace G
namespace CcGEightE

open B HR

theorem sumZ_psJ_ofUnitsMultiset (k : ℕ) (A : Multiset Qbˣ) :
    groupRingSumHom (groupRingPowerMap k (ofUnitsMultiset A)) = (A.map fun a : Qbˣ => (a : Qb) ^ k).sum := by
  induction A using Multiset.induction_on with
  | empty => simp [ofUnitsMultiset]
  | cons a A ih =>
    have e1 : ofUnitsMultiset (a ::ₘ A) = MonoidAlgebra.single a (1 : ℤ) + ofUnitsMultiset A := by simp [ofUnitsMultiset]
    rw [e1, map_add, map_add, ih, Multiset.map_cons, Multiset.sum_cons]
    simp [groupRingSumHom, groupRingPowerMap]

def primePowerUnit (p d : ℕ) (hp : p ≠ 0) : Qbˣ := Units.mk0 ((p : Qb) ^ d) (pow_ne_zero _ (Nat.cast_ne_zero.2 hp))

def wF (p d : ℕ) (hp : p ≠ 0) (A : Multiset Qbˣ) (m : ℕ) : UnitsGroupRing₂ :=
  MonoidAlgebra.single (primePowerUnit p d hp) (1 : ℤ) + 1 - ofUnitsMultiset A - (m : UnitsGroupRing₂)

theorem sumZ_groupRingPowerMap_wF (p d : ℕ) (hp : p ≠ 0) (A : Multiset Qbˣ) (m k : ℕ) :
    groupRingSumHom (groupRingPowerMap k (wF p d hp A m)) = (p : Qb) ^ (d * k) + 1 - (A.map fun a : Qbˣ => (a : Qb) ^ k).sum - (m : Qb) := by
  unfold wF
  simp only [map_sub, map_add, map_one, map_natCast, sumZ_psJ_ofUnitsMultiset]
  simp [groupRingSumHom, groupRingPowerMap, primePowerUnit, pow_mul]

variable {p l n : ℕ} {K : Type} [Field K] {E0 : Type} [Group E0] [TopologicalSpace E0]
  [IsTopologicalGroup E0] {π : E0 →* HE.GK K} {c0 : Fin n → π.ker} {S : Set (ValuationSubring K)}
  {PL : Set (ValuationSubring (HE.Cl K))} {C : CurveFamilyAnyGenus p l n K π} {Gla : ℕ → ℕ → Subgroup (HE.GK K)}

variable (T : VcTowG p l n K E0 π c0 S PL C (Gla 1 1)) [Fact l.Prime]
  (io : Qb →+* PadicAlgCl l) (PP : ValuationSubring Qb)

def WeightOnePushforwardIdentity (r : ℕ) (Hs : Subgroup (T.E r)) (f' : VirtualEigenvalueFunctions₂.SubgroupData (ccDat T r) Hs → UnitsGroupRing₂) : Prop :=
  ∀ x al ph e, T.Wt r x al ph e → T.pr r e ∈ Hs → ∀ th, isFrobeniusTransport C (Gla 1 1) x.1 x.2.1 th →
    vcOverTh C x.1 x.2.2 th ph →
    ∀ ga : HPlace (kF (K := K) p) (C.L x.1) → puncturedTowerGaloisGroup (l := l) C x.1 x.2.2,
      (∀ y ∈ ccFix x th, familyCompKeepsPlaceOver x.1 x.2.2 ph (ga y) y) →
      groupRingSumHom (ccEv f' (T.pr r e)) =
        ∑ᶠ y ∈ ccFix x th, groupRingSumHom (ccEv (1 : VirtualEigenvalueFunctions₂.SubgroupData (ccDat T (r + 1)) (Hs.comap (T.pr r)) → UnitsGroupRing₂)
          (((al (ga y) : (T.pr r).ker) : T.E (r + 1)) * e))

theorem val (hO : VcTowOutG T) (hC : CcGEightD.FixedPlaceCountFormula T) (hF : CcGEightD.FrobeniusStabilizesPlaceOverFixed T) (hp : p ≠ 0)
    (r : ℕ) (Hs : Subgroup (T.E r)) (f' : VirtualEigenvalueFunctions₂.SubgroupData (ccDat T r) Hs → UnitsGroupRing₂)
    (hf' : f' ∈ VirtualEigenvalueFunctions₂.VirtualEigenvalueFunctions l (ccDat T r) Hs io PP) (hG : WeightOnePushforwardIdentity T r Hs f') (h : VirtualEigenvalueFunctions₂.SubgroupData (ccDat T r) Hs) :
    ∃ d, 1 ≤ d ∧ ∃ A : Multiset Qbˣ, A.card = 2 * C.g ∧ f' h = wF p d hp A (n + r) := by
  obtain ⟨x, al, ph, e, hW, hpr⟩ := h.2
  obtain ⟨th1, hFr1, -⟩ := (hO.sound r x al ph e hW).1.2.2.2.1
  obtain ⟨g1, hg1, -, hFrd, -⟩ := hFr1
  obtain ⟨A, hcard, hA⟩ := hC r x al ph e hW
  refine ⟨x.2.1, hFrd.1, A, hcard, CcGEightC.det_eq _ _ (fun k hk => ?_)⟩
  have hWk := hO.powW r x al ph e hW k hk
  set x' : PlaceTuplePoints C r := ⟨x.1, x.2.1 * k, x.2.2⟩ with hx'
  obtain ⟨th, hFr, hOv⟩ := (hO.sound _ _ _ _ _ hWk).1.2.2.2.1
  obtain ⟨ga, hga⟩ := hF r x' al _ _ hWk th hFr hOv
  have hprk : T.pr r (e ^ k) ∈ Hs := by
    rw [map_pow, hpr]; exact Hs.pow_mem h.1.2 k
  have hdk : T.pr r (e ^ k) ∈ ccDat T r := ⟨x', al, _, _, hWk, rfl⟩
  have key := hG x' al _ _ hWk hprk th hFr hOv ga hga
  have hL : ccEv f' (T.pr r (e ^ k)) = f' ⟨⟨T.pr r (e ^ k), hprk⟩, hdk⟩ := by
    unfold ccEv; rw [dif_pos ⟨hprk, hdk⟩]
  have hR : ∀ y ∈ ccFix x' th,
      groupRingSumHom (ccEv (1 : VirtualEigenvalueFunctions₂.SubgroupData (ccDat T (r + 1)) (Hs.comap (T.pr r)) → UnitsGroupRing₂)
        (((al (ga y) : (T.pr r).ker) : T.E (r + 1)) * e ^ k)) = 1 := by
    intro y hy
    obtain ⟨alp, php, ep, hWp, hprp, -⟩ := hO.new r x' al _ _ hWk y hy.1 hy.2.1 (ga y) (hga y hy)
    have hm1 : ((al (ga y) : (T.pr r).ker) : T.E (r + 1)) * e ^ k ∈ Hs.comap (T.pr r) := by
      rw [Subgroup.mem_comap, map_mul, MonoidHom.mem_ker.1 (al (ga y)).2, one_mul]; exact hprk
    have hm2 : ((al (ga y) : (T.pr r).ker) : T.E (r + 1)) * e ^ k ∈ ccDat T (r + 1) :=
      ⟨(⟨x'.1, x'.2.1, Fin.snoc x'.2.2 y⟩ : PlaceTuplePoints C (r + 1)), alp, php, ep, hWp, hprp⟩
    unfold ccEv; rw [dif_pos ⟨hm1, hm2⟩]; simp
  obtain ⟨hfin0, hcnt0⟩ := hA k hk th hFr hOv
  have hfin : (ccFix x' th).Finite := hfin0
  have hcnt : ((ccFix x' th).ncard : Qb) = (p : Qb) ^ (x.2.1 * k) + 1 - (A.map fun a : Qbˣ => (a : Qb) ^ k).sum - ((n + r : ℕ) : Qb) := hcnt0
  rw [hL, finsum_mem_congr rfl hR, finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_const,
    ← Set.ncard_eq_toFinset_card _ hfin, nsmul_eq_mul, mul_one] at key
  have hR0 := ((VirtualEigenvalueFunctions₂.virtualEigenvalueFunction_classFunction l) (ccDat T r) io PP Hs f' hf').1 h ⟨⟨T.pr r (e ^ k), hprk⟩, hdk⟩ k hk
    (by ext; simp [map_pow, hpr])
  rw [← hR0, key, sumZ_groupRingPowerMap_wF]
  exact hcnt

end CcGEightE
end G
end PadicSections

end
