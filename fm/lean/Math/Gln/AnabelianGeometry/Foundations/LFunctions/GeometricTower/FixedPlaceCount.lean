import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.Defs

noncomputable section

namespace PadicSections
namespace G
namespace FixedPlaceCountSplit

open B CurveTraceFormula EigenvalueRatioUnit GeometricTowerFields

def PlaceFibreCardEqDegree : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K →
    (∀ x : HPlace (kk p K) (LL p K), piK p K x ≠ ⊤) ∧
    ∀ s : ValuationSubring K, s ≠ ⊤ →
      {x : HPlace (kk p K) (LL p K) | piK p K x = s}.Finite ∧
      {x : HPlace (kk p K) (LL p K) | piK p K x = s}.ncard = placeDegreeLog (Nat.card ka) s ∧
      1 ≤ placeDegreeLog (Nat.card ka) s

def PowFixesPlaceIffDegreeDvd : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K →
    ∀ σ : HE.GK K, (∀ c : kk p K, σ (c : HE.Cl K) = (c : HE.Cl K) ^ Nat.card ka) →
    ∀ j : ℕ, 1 ≤ j → ∀ x : HPlace (kk p K) (LL p K),
      ((∀ a b : LL p K, (σ ^ j) (a : HE.Cl K) = (b : HE.Cl K) → (a ∈ x.1 ↔ b ∈ x.1)) ↔
        placeDegreeLog (Nat.card ka) (piK p K x) ∣ j)

theorem towerRestriction_pow_apply {p : ℕ} {K : Type} [Field K] {l : ℕ} {S : Set (ValuationSubring K)}
    (ph0 : HE.GK K) (ph : RingAut (TT p K l S)) (hph : IsTowerRestriction ph0 ph) (m : ℕ) (x : TT p K l S) :
    (((ph ^ m) x : TT p K l S) : HE.Cl K) = (ph0 ^ m) (x : HE.Cl K) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, pow_succ]
    change (((ph ^ m) (ph x) : TT p K l S) : HE.Cl K) = (ph0 ^ m) (ph0 (x : HE.Cl K))
    rw [ih, hph x]

end FixedPlaceCountSplit
end G
end PadicSections

namespace PadicSections
namespace G
namespace FixedPlaceCountSplit

open B CurveTraceFormula EigenvalueRatioUnit GeometricTowerFields

theorem fixedPlaceCount_of_fibre_of_stabiliser (hF1 : PlaceFibreCardEqDegree) (hS1 : PowFixesPlaceIffDegreeDvd) : FixedPlaceCount := by
  classical
  intro l p _ hp hlp E _ _ _ _ _ ka K _ _ _ _ _ hF n R hc hi hl2 S hSf htop h3 hur ph0 ph hph hFr
    j hj hfin
  obtain ⟨hne, exists_place_above₆⟩ := hF1 p hp ka K hF
  have hk : ∀ c : kk p K, ph0 (c : HE.Cl K) = (c : HE.Cl K) ^ Nat.card ka := by
    intro c
    have h := congrArg (fun y : TT p K l S => (y : HE.Cl K)) (hFr.2.2.2.1 c)
    rw [hph] at h
    rw [SubmonoidClass.coe_pow] at h
    exact h
  have hfix : ∀ x : HPlace (kk p K) (LL p K),
      phFix (ph ^ j) x ↔ placeDegreeLog (Nat.card ka) (piK p K x) ∣ j := by
    intro x
    rw [← hS1 p hp ka K hF ph0 hk j hj x]
    constructor
    · intro h a b hab
      refine h a b ?_
      apply Subtype.ext
      rw [towerRestriction_pow_apply ph0 ph hph j]
      exact hab
    · intro h a b hab
      refine h a b ?_
      have := congrArg (fun y : TT p K l S => (y : HE.Cl K)) hab
      rw [towerRestriction_pow_apply ph0 ph hph j] at this
      exact this
  set X := {x : HPlace (kk p K) (LL p K) | x ∉ SL p K S ∧ phFix (ph ^ j) x} with hXdef
  set T := {s : ValuationSubring K | s ≠ ⊤ ∧ s ∉ S ∧ placeDegreeLog (Nat.card ka) s ∣ j} with hTdef
  have hmemX : ∀ x, x ∈ X ↔ piK p K x ∈ T := by
    intro x
    simp only [hXdef, hTdef, Set.mem_ofPred_eq, hfix]
    exact ⟨fun h => ⟨hne x, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩
  have hsub : T ⊆ piK p K '' X := by
    intro s hs
    have hc := (exists_place_above₆ s hs.1).2.1
    have hpos := (exists_place_above₆ s hs.1).2.2
    have hne0 : {x : HPlace (kk p K) (LL p K) | piK p K x = s}.ncard ≠ 0 := by omega
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero hne0
    refine ⟨x, (hmemX x).2 ?_, hx⟩
    rw [show piK p K x = s from hx]; exact hs
  have hTf : T.Finite := (hfin.image _).subset hsub
  refine ⟨hTf, fun f => ?_⟩
  change ∑ᶠ x ∈ X, f (piK p K x) = ∑ᶠ s ∈ T, (placeDegreeLog (Nat.card ka) s : E) * f s
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hTf]
  have hmaps : ∀ x ∈ hfin.toFinset, piK p K x ∈ hTf.toFinset := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx ⊢
    exact (hmemX x).1 hx
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Set.Finite.mem_toFinset] at hs
  have hset : hfin.toFinset.filter (fun x => piK p K x = s) = (exists_place_above₆ s hs.1).1.toFinset := by
    ext x
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨(hmemX x).2 ?_, h⟩
      rw [h]; exact hs
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const,
    hset, ← Set.ncard_eq_toFinset_card _ (exists_place_above₆ s hs.1).1, (exists_place_above₆ s hs.1).2.1, nsmul_eq_mul]

end FixedPlaceCountSplit
end G
end PadicSections
