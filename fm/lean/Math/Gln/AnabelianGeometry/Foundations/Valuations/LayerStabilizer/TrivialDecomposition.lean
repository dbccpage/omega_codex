import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.LayerStabilizer.Defs
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.Exhaustion
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormBasic

noncomputable section

namespace PadicSections
namespace G

open B

def AlgebraicCongruentToBase : Prop :=
  ∀ (K M : Type) [Field K] [Field M] (f : K →+* M) (W : ValuationSubring M),
    IsAlgClosed (IsLocalRing.ResidueField (W.comap f)) → ∀ y ∈ W,
    (∃ q : Polynomial K, q ≠ 0 ∧ q.eval₂ f y = 0) → ∃ a : K, f a ∈ W ∧ W.valuation (y - f a) < 1

theorem grdOne2StabFTriv_lt {M : Type} [Field M] (W : ValuationSubring M) (z : M) :
    W.valuation z < 1 ↔ z = 0 ∨ z⁻¹ ∉ W := by
  by_cases hz : z = 0
  · simp [hz]
  · have h0 : W.valuation z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 h0)]
    simp [hz]

theorem grdOne2StabFTriv_of (hRes : AlgebraicCongruentToBase) : NonReductionDecompositionTrivial := by
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW N hN hnr
  have hov : valuationLiesOverAlong (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) := fun c => by
    rw [← hW c]; rfl
  have hsurj : Function.Surjective (grdOneResHom (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) hov) := by
    by_contra h
    exact hnr ⟨hov, h⟩
  have hac : IsAlgClosed (IsLocalRing.ResidueField (W.comap N.val.toRingHom)) := by
    have := GrdNineADropBasic_res_algClosed O
    exact IsAlgClosed.of_ringEquiv _ _
      (RingEquiv.ofBijective _ ⟨(grdOneResHom (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) hov).injective, hsurj⟩)
  have hcong : ∀ y ∈ W, ∃ c : k₁, algebraMap L (twT k₁ L A l (Set.range S)) (algebraMap k₁ L c) ∈ W ∧
      W.valuation (y - algebraMap L (twT k₁ L A l (Set.range S)) (algebraMap k₁ L c)) < 1 := by
    intro y hy
    obtain ⟨N1, hN1, hyN1⟩ := towerExhaustedByFiniteLayers_holds k₁ L A l (Set.range S) y
    have : FiniteDimensional L N1 := hN1.1
    have hint : IsIntegral L y := by
      have h1 : IsIntegral L (⟨y, hyN1⟩ : N1) := IsIntegral.of_finite L _
      simpa using h1.map N1.val
    refine (fun h => h) ?_
    obtain ⟨a, haW, hva⟩ := hRes N (twT k₁ L A l (Set.range S)) N.val.toRingHom W hac y hy
      ⟨(minpoly L y).map (algebraMap L N), (Polynomial.map_ne_zero (minpoly.ne_zero hint)), by
        rw [Polynomial.eval₂_map]
        have : (N.val.toRingHom).comp (algebraMap L N) = algebraMap L (twT k₁ L A l (Set.range S)) := by ext; rfl
        rw [this, ← Polynomial.aeval_def, minpoly.aeval]⟩
    obtain ⟨cb, hcb⟩ := hsurj (IsLocalRing.residue _ (⟨a, haW⟩ : W.comap N.val.toRingHom))
    obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective cb
    refine ⟨c, (hW c).2 c.2, ?_⟩
    have e1 : grdOneResHom (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) hov
        (IsLocalRing.residue O c) = IsLocalRing.residue _ (grdOneLoc _ O _ hov c) := by
      unfold grdOneResHom
      have := grdOneLoc_isLocalHom _ O _ hov
      exact IsLocalRing.ResidueField.map_residue _ _
    rw [e1, eq_comm, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff] at hcb
    have hx := (ValuationSubring.valuation_lt_one_iff _ _).1 hcb
    rw [grdOne2StabFTriv_lt] at hx
    have hzc : (((⟨a, haW⟩ : W.comap N.val.toRingHom) - grdOneLoc _ O _ hov c : W.comap N.val.toRingHom) : N) =
        a - grdOneIota (k₁ := k₁) N (c : k₁) := rfl
    rw [hzc] at hx
    have hfz : N.val.toRingHom (a - grdOneIota (k₁ := k₁) N (c : k₁)) =
        N.val.toRingHom a - algebraMap L (twT k₁ L A l (Set.range S)) (algebraMap k₁ L c) := by
      rw [map_sub]; rfl
    have hx2 : W.valuation (N.val.toRingHom (a - grdOneIota (k₁ := k₁) N (c : k₁))) < 1 := by
      rw [grdOne2StabFTriv_lt]
      rcases hx with h | h
      · left; rw [h, map_zero]
      · right; intro h'; apply h; show N.val.toRingHom _ ∈ W; rw [map_inv₀]; exact h'
    rw [hfz] at hx2
    have := Valuation.map_add_lt W.valuation hva hx2
    convert this using 2; ring
  have hD : grdOneD W ⊓ grdOneH N ≤ grdOneH0 (l := l) N := by
    rintro σ ⟨hσD, hσH⟩
    have hσD' : ∀ y, σ y ∈ W ↔ y ∈ W := hσD
    have hI : ∀ y ∈ W, W.valuation (σ y - y) < 1 := by
      intro y hy
      obtain ⟨c, -, hc⟩ := hcong y hy
      have hσc : σ (algebraMap L (twT k₁ L A l (Set.range S)) (algebraMap k₁ L c)) =
          algebraMap L (twT k₁ L A l (Set.range S)) (algebraMap k₁ L c) := σ.commutes _
      have h1 : W.valuation (σ (y - algebraMap L (twT k₁ L A l (Set.range S)) (algebraMap k₁ L c))) < 1 := by
        rw [grdOne2StabFTriv_lt] at hc ⊢
        rcases hc with h | h
        · left; rw [h, map_zero]
        · right; rw [← map_inv₀]; intro h'; exact h ((hσD' _).1 h')
      rw [map_sub, hσc] at h1
      have h2 : W.valuation (-(y - algebraMap L (twT k₁ L A l (Set.range S)) (algebraMap k₁ L c))) < 1 := by
        rwa [Valuation.map_neg]
      have := Valuation.map_add_lt W.valuation h1 h2
      convert this using 2; ring
    rcases hIn W hW σ hσD' hI with h1 | ⟨W', -, hst⟩
    · rw [h1]; exact one_mem _
    · exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Or.inr ⟨hσH, W', hst⟩))
  rw [sup_eq_right.2 hD, Subgroup.relIndex_self]

end G
end PadicSections
