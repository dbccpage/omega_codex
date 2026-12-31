import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.VirtualCurves.TowerUniqueness
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.CuspNormaliser
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement
import Gln.AnabelianGeometry.Foundations.Combinatorics.IntegralTraces.FewLetterChanges
import Gln.AnabelianGeometry.Foundations.Combinatorics.IntegralTraces.WordMeasures

noncomputable section

namespace PadicSections
namespace G

open B HR FrattiniFrame Classical

section Gen

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def posX (l : ℕ) [Fact l.Prime] (N : Subgroup G) (Kl : Set G) : Submodule ℤ_[l] (N → ℤ_[l]) where
  carrier := {ch | Continuous ch ∧ (∀ a b, ch (a * b) = ch a + ch b) ∧
    ∀ a : N, (a : G) ∈ Kl → ch a = 0}
  add_mem' := by
    intro u v hu hv
    refine ⟨hu.1.add hv.1, fun a b => ?_, fun a ha => ?_⟩
    · simp only [Pi.add_apply, hu.2.1, hv.2.1]; ring
    · simp only [Pi.add_apply, hu.2.2 a ha, hv.2.2 a ha, add_zero]
  zero_mem' := ⟨continuous_const, fun a b => by simp, fun a _ => rfl⟩
  smul_mem' := by
    intro t u hu
    refine ⟨hu.1.const_smul t, fun a b => ?_, fun a ha => ?_⟩
    · simp only [Pi.smul_apply, hu.2.1, smul_add]
    · simp only [Pi.smul_apply, hu.2.2 a ha, smul_zero]

def posKeeps (N : Subgroup G) (Kl : Set G) (y : G) : Prop :=
  (∀ a ∈ N, y⁻¹ * a * y ∈ N) ∧ ∀ a ∈ Kl, y⁻¹ * a * y ∈ Kl

def posConjL (l : ℕ) [Fact l.Prime] (N : Subgroup G) (Kl : Set G) (y : G) (hy : posKeeps N Kl y) :
    posX l N Kl →ₗ[ℤ_[l]] posX l N Kl where
  toFun ch := ⟨fun a => ch.1 ⟨y⁻¹ * a * y, hy.1 a a.2⟩, by
    refine ⟨ch.2.1.comp (Continuous.subtype_mk
      ((continuous_const.mul continuous_subtype_val).mul continuous_const) _), fun a b => ?_,
      fun a ha => ch.2.2.2 ⟨_, _⟩ (hy.2 a ha)⟩
    have : (⟨y⁻¹ * ((a * b : N) : G) * y, hy.1 _ (a * b).2⟩ : N) =
        ⟨y⁻¹ * a * y, hy.1 a a.2⟩ * ⟨y⁻¹ * b * y, hy.1 b b.2⟩ := by
      apply Subtype.ext; simp only [Subgroup.coe_mul]; group
    simp only
    rw [this, ch.2.2.1]⟩
  map_add' u v := rfl
  map_smul' t u := rfl

def conjugationTrace (l : ℕ) [Fact l.Prime] (N : Subgroup G) (Kl : Set G) (y : G) : ℤ_[l] :=
  if hy : posKeeps N Kl y then LinearMap.trace ℤ_[l] _ (posConjL l N Kl y hy) else 0

end Gen

variable {K : Type} [Field K] {p l n : ℕ} {E0 : Type} [Group E0] [TopologicalSpace E0]
  [IsTopologicalGroup E0] {π : E0 →* HE.GK K} {c0 : Fin n → π.ker} {S : Set (ValuationSubring K)}
  {PL : Set (ValuationSubring (HE.Cl K))} {C : CurveFamilyAnyGenus p l n K π} {Gp : Subgroup (HE.GK K)}

def posKl (T : VcTowG p l n K E0 π c0 S PL C Gp) (r : ℕ) (Sg : Set (Fin (n + r))) :
    Set (T.E (r + 1)) :=
  {w | ∃ f ∈ (T.pr r).ker, ∃ i ∈ Sg,
    ∃ z ∈ closedCyclicSubgroup (fun j => ((T.c r j : (T.pr r).ker) : T.E (r + 1))) i, w = f * z * f⁻¹}

def openNormalSubgroupsAtLevel (T : VcTowG p l n K E0 π c0 S PL C Gp) (r : ℕ) : Set (Subgroup (T.E (r + 1))) :=
  {N | N ≤ (T.pr r).ker ∧ IsOpen (N.subgroupOf (T.pr r).ker : Set (T.pr r).ker) ∧ N.Normal}

def posSupp [Fact l.Prime] (T : VcTowG p l n K E0 π c0 S PL C Gp) (r : ℕ) (y : T.E (r + 1)) : Prop :=
  ∀ N1 ∈ openNormalSubgroupsAtLevel T r, ∃ N ∈ openNormalSubgroupsAtLevel T r, N ≤ N1 ∧ ∃ b ∈ N1, conjugationTrace l N ∅ (b * y) ≠ 1

def posChain [Fact l.Prime] (T : VcTowG p l n K E0 π c0 S PL C Gp) (x : T.E 1) :
    (m : ℕ) → Set (T.E (m + 1))
  | 0 => {x}
  | m + 1 => {h | posSupp T (m + 1) h ∧ T.pr (m + 1) h ∈ posChain T x m}

def integralTraceCondition [Fact l.Prime] (T : VcTowG p l n K E0 π c0 S PL C Gp) (r : ℕ) (h : T.E r) (Q : ℕ) : Prop :=
  ∀ (j : ℕ), 1 ≤ j → ∀ (s : ℕ) (ta : (T.pr r).ker →* Multiplicative (Fin s → ZMod l)),
    IsOpen (ta.ker : Set (T.pr r).ker) → ∀ y : T.E (r + 1), T.pr r y = h ^ j →
    (∀ f : (T.pr r).ker, ta (towerKernelConjEquiv T r y f) = ta f) →
    ∀ Sg : Finset (Fin (n + r)), (∀ i ∈ Sg, n < i.val ∧ ta (T.c r i) = 1) →
    ∃ la : ℤ, (la : ℤ_[l]) = (Q : ℤ_[l]) ^ j *
        (1 - conjugationTrace l (ta.ker.map (T.pr r).ker.subtype) (posKl T r (Sg : Set (Fin (n + r)))) y) ∧
      (la - (Q : ℤ) ^ j) ^ 2 ≤
        ((l : ℤ) ^ s * (2 * C.g + n + r - Sg.card)) ^ 2 * (Q : ℤ) ^ j

def posFixOff (x : PlaceTuplePoints C 0) (ph : puncturedTowerField (l := l) C x.1 x.2.2 ≃+* puncturedTowerField (l := l) C x.1 x.2.2) : Prop :=
  ∃ y : HPlace (kF (K := K) p) (C.L x.1), (∀ i, C.S x.1 i ≠ y) ∧
    ∃ W : towerPlace (kF (K := K) p) (C.L x.1) (C.A x.1) l (labelledPlaces (C.S x.1) x.2.2),
      W.1.comap (algebraMap (C.L x.1) _) = y.1 ∧ W.1.comap ph.toRingHom = W.1

def PointsFromIntegralTraces : Prop :=
  WeilSchmidtFrobenius → ∀ (p l n : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))),
    p.Prime → p ≠ l → Continuous π → Function.Surjective π → S.Finite →
    InertiaInnerOutside π S → (∀ u ∈ PL, HE.below u ∉ S) → IsDensePlaceSet p PL →
    ∀ (C : CurveFamilyAnyGenus p l n K π) (Gla : ℕ → ℕ → Subgroup (HE.GK K))
      (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p), IsCurveFamily p l n π c PL C Gla ze →
    ∀ (T : VcTowG p l n K E π c S PL C (Gla 1 1)), VcTowOutG T →
    ∀ (x : PlaceTuplePoints C 0) (al : puncturedTowerGaloisGroup (l := l) C x.1 x.2.2 ≃ₜ* (T.pr 0).ker)
      (ph : puncturedTowerField (l := l) C x.1 x.2.2 ≃+* puncturedTowerField (l := l) C x.1 x.2.2) (e : T.E 1), T.Wt 0 x al ph e →
    (∀ r h, h ∈ posChain T e r → integralTraceCondition T (r + 1) h (p ^ x.2.1)) → posFixOff x ph

def PosChainsLeaf : Prop :=
  WeilSchmidtFrobenius → ∀ (p l n : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))),
    p.Prime → p ≠ l → Continuous π → Function.Surjective π → S.Finite →
    InertiaInnerOutside π S → (∀ u ∈ PL, HE.below u ∉ S) → IsDensePlaceSet p PL →
    ∀ (C : CurveFamilyAnyGenus p l n K π) (Gla : ℕ → ℕ → Subgroup (HE.GK K))
      (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p), IsCurveFamily p l n π c PL C Gla ze →
    ∀ (T : VcTowG p l n K E π c S PL C (Gla 1 1)), VcTowOutG T →
    ∀ (x : PlaceTuplePoints C 0) (al : puncturedTowerGaloisGroup (l := l) C x.1 x.2.2 ≃ₜ* (T.pr 0).ker)
      (ph : puncturedTowerField (l := l) C x.1 x.2.2 ≃+* puncturedTowerField (l := l) C x.1 x.2.2) (e : T.E 1), T.Wt 0 x al ph e →
    ¬ posFixOff x ph → ∀ r, (posChain T e r).Nonempty

def PosFamLeaf : Prop :=
  WeilSchmidtFrobenius → ∀ (p l n : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))),
    p.Prime → p ≠ l → Continuous π → Function.Surjective π → S.Finite →
    InertiaInnerOutside π S → (∀ u ∈ PL, HE.below u ∉ S) → IsDensePlaceSet p PL →
    ∀ (C : CurveFamilyAnyGenus p l n K π) (Gla : ℕ → ℕ → Subgroup (HE.GK K))
      (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p), IsCurveFamily p l n π c PL C Gla ze →
    ∀ (T : VcTowG p l n K E π c S PL C (Gla 1 1)), VcTowOutG T →
    ∀ (x : PlaceTuplePoints C 0) (al : puncturedTowerGaloisGroup (l := l) C x.1 x.2.2 ≃ₜ* (T.pr 0).ker)
      (ph : puncturedTowerField (l := l) C x.1 x.2.2 ≃+* puncturedTowerField (l := l) C x.1 x.2.2) (e : T.E 1), T.Wt 0 x al ph e →
    ∃ Cc : ℕ, ∀ k, ∀ h ∈ posChain T e k, integralTraceCondition T (k + 1) h (p ^ x.2.1) →
      ∃ F : PosFamK (ZMod l) (Cc : ℝ) k, ∀ (f : Fin 6 ↪o Fin k) w, 0 < F.mt 6 f w


def lefschetzTerm [Fact l.Prime] (T : VcTowG p l n K E0 π c0 S PL C Gp) (cy : T.E 0 → ℤ_[l]) (r : ℕ)
    (N : Subgroup (T.E (r + 1))) (Kl : Set (T.E (r + 1))) (y : T.E (r + 1)) : ℤ_[l] :=
  cy (vcDownG T (r + 1) y) * (1 - conjugationTrace l N Kl y)

def posNeg [Fact l.Prime] (T : VcTowG p l n K E0 π c0 S PL C Gp) (cy : T.E 0 → ℤ_[l]) (r : ℕ)
    (h : T.E r) : Prop :=
  ∃ N ∈ openNormalSubgroupsAtLevel T r, ∃ y : T.E (r + 1), T.pr r y = h ∧
    ∃ m : ℕ, 1 ≤ m ∧ lefschetzTerm T cy r N ∅ y = -(m : ℤ_[l])

def isContinuousDegreeCharacter [Fact l.Prime] (T : VcTowG p l n K E0 π c0 S PL C Gp) (cy : T.E 0 → ℤ_[l]) : Prop :=
  Continuous cy ∧ ∀ (r : ℕ) (x : PlaceTuplePoints C r) (h : T.E r), hasAdmittedFamilyWitness T r x h →
    cy (vcDownG T r h) = (p : ℤ_[l]) ^ x.2.1

def ContinuousDegreeCharacterExists : Prop :=
  WeilSchmidtFrobenius → ∀ (p l n : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))),
    p.Prime → p ≠ l → Continuous π → Function.Surjective π → S.Finite →
    InertiaInnerOutside π S → (∀ u ∈ PL, HE.below u ∉ S) → IsDensePlaceSet p PL →
    ∀ (C : CurveFamilyAnyGenus p l n K π) (Gla : ℕ → ℕ → Subgroup (HE.GK K))
      (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p), IsCurveFamily p l n π c PL C Gla ze →
    ∀ (T : VcTowG p l n K E π c S PL C (Gla 1 1)), VcTowOutG T →
    ∀ (x : PlaceTuplePoints C 0) (al : puncturedTowerGaloisGroup (l := l) C x.1 x.2.2 ≃ₜ* (T.pr 0).ker)
      (ph : puncturedTowerField (l := l) C x.1 x.2.2 ≃+* puncturedTowerField (l := l) C x.1 x.2.2) (e : T.E 1), T.Wt 0 x al ph e →
    ∃ cy : T.E 0 → ℤ_[l], isContinuousDegreeCharacter T cy

def PosBaseLeaf : Prop :=
  WeilSchmidtFrobenius → ∀ (p l n : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))),
    p.Prime → p ≠ l → Continuous π → Function.Surjective π → S.Finite →
    InertiaInnerOutside π S → (∀ u ∈ PL, HE.below u ∉ S) → IsDensePlaceSet p PL →
    ∀ (C : CurveFamilyAnyGenus p l n K π) (Gla : ℕ → ℕ → Subgroup (HE.GK K))
      (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p), IsCurveFamily p l n π c PL C Gla ze →
    ∀ (T : VcTowG p l n K E π c S PL C (Gla 1 1)), VcTowOutG T →
    ∀ (x : PlaceTuplePoints C 0) (al : puncturedTowerGaloisGroup (l := l) C x.1 x.2.2 ≃ₜ* (T.pr 0).ker)
      (ph : puncturedTowerField (l := l) C x.1 x.2.2 ≃+* puncturedTowerField (l := l) C x.1 x.2.2) (e : T.E 1), T.Wt 0 x al ph e →
    ∀ cy : T.E 0 → ℤ_[l], isContinuousDegreeCharacter T cy → ¬ posFixOff x ph → posNeg T cy 1 e

def PosStepLeaf : Prop :=
  WeilSchmidtFrobenius → ∀ (p l n : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))),
    p.Prime → p ≠ l → Continuous π → Function.Surjective π → S.Finite →
    InertiaInnerOutside π S → (∀ u ∈ PL, HE.below u ∉ S) → IsDensePlaceSet p PL →
    ∀ (C : CurveFamilyAnyGenus p l n K π) (Gla : ℕ → ℕ → Subgroup (HE.GK K))
      (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p), IsCurveFamily p l n π c PL C Gla ze →
    ∀ (T : VcTowG p l n K E π c S PL C (Gla 1 1)), VcTowOutG T →
    ∀ (x : PlaceTuplePoints C 0) (al : puncturedTowerGaloisGroup (l := l) C x.1 x.2.2 ≃ₜ* (T.pr 0).ker)
      (ph : puncturedTowerField (l := l) C x.1 x.2.2 ≃+* puncturedTowerField (l := l) C x.1 x.2.2) (e : T.E 1), T.Wt 0 x al ph e →
    ∀ cy : T.E 0 → ℤ_[l], isContinuousDegreeCharacter T cy → ∀ (r : ℕ), 1 ≤ r → ∀ h : T.E r, posNeg T cy r h →
      ∃ h' : T.E (r + 1), T.pr r h' = h ∧ posSupp T r h' ∧ posNeg T cy (r + 1) h'

theorem posChains_of (hD : ContinuousDegreeCharacterExists) (hB : PosBaseLeaf) (hS : PosStepLeaf) : PosChainsLeaf := by
  intro hW p l n _ ka K _ _ _ _ _ hK E _ _ _ _ _ _ π c S PL h1 h2 h3 h4 h5 h6 h7 h8 C Gla ze hFG
    T hT x al ph e hx hno
  obtain ⟨cy, hcy⟩ := hD hW p l n ka K hK E π c S PL h1 h2 h3 h4 h5 h6 h7 h8 C Gla ze hFG T hT x al ph e hx
  have key : ∀ m, ∃ h ∈ posChain T e m, posNeg T cy (m + 1) h := by
    intro m
    induction m with
    | zero =>
      exact ⟨e, rfl, hB hW p l n ka K hK E π c S PL h1 h2 h3 h4 h5 h6 h7 h8 C Gla ze hFG T hT x al ph e
        hx cy hcy hno⟩
    | succ m ih =>
      obtain ⟨h, hh, hn⟩ := ih
      obtain ⟨h', hp, hs, hn'⟩ := hS hW p l n ka K hK E π c S PL h1 h2 h3 h4 h5 h6 h7 h8 C Gla ze hFG
        T hT x al ph e hx cy hcy (m + 1) (by omega) h hn
      exact ⟨h', ⟨hs, by rw [hp]; exact hh⟩, hn'⟩
  intro m
  obtain ⟨h, hh, -⟩ := key m
  exact ⟨h, hh⟩

theorem false_of_support_of_word_bounds (l : ℕ) [Fact l.Prime] (hR : PosRamseyLeaf) (hS : PosSuppLeaf)
    (hW1 : LogarithmicLetterChanges) (hW2 : PosWordsSixLeaf) (Cc : ℕ)
    (F : (k : ℕ) → PosFamK (ZMod l) (Cc : ℝ) k) (hF : ∀ k f w, 0 < (F k).mt 6 f w) : False := by
  obtain ⟨ν, hν, hc⟩ := hR _ _ F
  have hsq : ∀ K, (∑ w, ((ν K w : ℝ)) ^ 2) ≤ (Cc : ℝ) * ((K : ℝ) + 1) ^ 2 := by
    intro K
    obtain ⟨k, f, hf⟩ := hν K
    rw [hf]; exact (F k).sq K f
  have hH := hS _ Cc ν hsq hc
  have h01 : (0 : ZMod l) ≠ 1 := zero_ne_one
  let w : Fin 6 → ZMod l := ![0, 1, 0, 1, 0, 1]
  apply posWords_six hW1 hW2 _ _ Cc hH w
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨k, f, hf⟩ := hν 6
    rw [hf]; exact (hF k f w).ne'
  · exact ⟨h01, h01, h01⟩

theorem pointsFromIntegralTraces_of_parts (hCh : PosChainsLeaf) (hFa : PosFamLeaf) (hR : PosRamseyLeaf) (hS : PosSuppLeaf)
    (hW1 : LogarithmicLetterChanges) (hW2 : PosWordsSixLeaf) : PointsFromIntegralTraces := by
  intro hW p l n _ ka K _ _ _ _ _ hK E _ _ _ _ _ _ π c S PL h1 h2 h3 h4 h5 h6 h7 h8 C Gla ze hFG
    T hT x al ph e hx hIW
  by_contra hno
  have hne := hCh hW p l n ka K hK E π c S PL h1 h2 h3 h4 h5 h6 h7 h8 C Gla ze hFG T hT x al ph e hx hno
  obtain ⟨Cc, hCc⟩ := hFa hW p l n ka K hK E π c S PL h1 h2 h3 h4 h5 h6 h7 h8 C Gla ze hFG T hT x al ph e hx
  have hk : ∀ k, ∃ F : PosFamK (ZMod l) (Cc : ℝ) k, ∀ f w, 0 < F.mt 6 f w := fun k =>
    hCc k _ (hne k).some_mem (hIW k _ (hne k).some_mem)
  exact false_of_support_of_word_bounds l hR hS hW1 hW2 Cc (fun k => (hk k).choose) (fun k => (hk k).choose_spec)

end G
end PadicSections
