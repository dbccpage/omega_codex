import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProEllQuotient.MatchedSubgroup
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProEllQuotient.InertiaMatchingLemmas

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

def MatchingStepFiniteGenerators : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p →
      ∀ be : π.ker →* HR.MarkedLineGaloisGroup l a, IsProLQuotientMatchingInertia π c l a be → NrLNrm p π c l a be → (∃ (u1 : ValuationSubring (HE.Cl K)) (d1 : ℕ) (e1 : E), u1 ∈ closurePlacesOffSet S ∧ 1 ≤ d1 ∧
          HE.Fr p (π e1) u1 d1 ∧ NrLRelAt π l a be e1) →
        (∀ e : E, FixesConstants₂ p (π e) → NrLRelAt π l a be e) →
        ∀ j : ℕ, 1 ≤ j → (∀ e : E, IsMatchedAtFiniteGenerators π c l a be j e) → ∀ e : E, IsMatchedAtFiniteGenerators π c l a be (j + 1) e

def MatchingStepOfFrobeniusConjugate : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p →
      ∀ be : π.ker →* HR.MarkedLineGaloisGroup l a, IsProLQuotientMatchingInertia π c l a be → NrLNrm p π c l a be →
      ∀ (u1 : ValuationSubring (HE.Cl K)) (d1 : ℕ) (e1 : E), u1 ∈ closurePlacesOffSet S → 1 ≤ d1 →
        HE.Fr p (π e1) u1 d1 → NrLRelAt π l a be e1 →
        ∀ j : ℕ, 1 ≤ j → ∀ e : E, IsMatchedAtFiniteGenerators π c l a be j e →
          NrLRelAt π l a be (e * e1 * e⁻¹) → IsMatchedAtFiniteGenerators π c l a be (j + 1) e

def CommutatorFixesConstants : Prop :=
  ∀ (p : ℕ), 2 ≤ p → ∀ (K : Type) [Field K] (g h : HE.GK K), FixesConstants₂ p (g * h * g⁻¹ * h⁻¹)

theorem nrLEndB_leaf (h1 : FiniteMatchingLevelOne) (hS : MatchingStepFiniteGenerators) (hL : FiniteMatchingLimit) : AllMatchedOfGeometricAndFrobenius := by
  intro p n hp hn ka' K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs c S hS0 hInn hu u0 hu0 d0 b0 hD0 ka hk hkg
    a ha hx l hl hlp be hbe hnr h0 hg
  have h1' := h1 p n hp hn ka' K hK E π hπ hπs c S hS0 hInn hu u0 hu0 d0 b0 hD0 ka hk hkg a ha hx l hl
    hlp be hbe hnr h0
  have hS' := hS p n hp hn ka' K hK E π hπ hπs c S hS0 hInn hu u0 hu0 d0 b0 hD0 ka hk hkg a ha hx l hl
    hlp be hbe hnr h0 hg
  have hall : ∀ e : E, NrLRelAt π l a be e := by
    intro e
    refine hL p n hp hn ka' K hK E π hπ hπs c S hS0 hInn hu u0 hu0 d0 b0 hD0 ka hk hkg a ha hx l hl
      hlp be hbe hnr h0 e ?_
    have hj : ∀ j : ℕ, ∀ e' : E, IsMatchedAtFiniteGenerators π c l a be (j + 1) e' := by
      intro j
      induction j with
      | zero => exact h1'
      | succ m ih => exact hS' (m + 1) (by omega) ih
    intro j
    rcases j with _ | j
    · obtain ⟨gh, g1, g2, g3⟩ := h1' e
      exact ⟨gh, g1, g2, g3⟩
    · exact hj j e
  refine nrLOne_rest π l a be hbe.2.1 fun g gh _ _ => ?_
  obtain ⟨e, he⟩ := hπs g
  exact ⟨e, he, hall e⟩

theorem nrLEndB_step (hC : MatchingStepOfFrobeniusConjugate) (hM : CommutatorFixesConstants) : MatchingStepFiniteGenerators := by
  intro p n hp hn ka' K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs c S hS0 hInn hu u0 hu0 d0 b0 hD0 ka hk hkg
    a ha hx l hl hlp be hbe hnr h0 hg j hj hall e
  obtain ⟨u1, d1, e1, hu1, hd1, hF, hR⟩ := h0
  have hcomm : NrLRelAt π l a be (e * e1 * e⁻¹ * e1⁻¹) := by
    apply hg
    have := hM p hp.two_le K (π e) (π e1)
    simpa [map_mul, map_inv] using this
  have hconj : NrLRelAt π l a be (e * e1 * e⁻¹) := by
    have := nrLEndP_mul π l a be hcomm hR
    simpa [mul_assoc] using this
  exact hC p n hp hn ka' K hK E π hπ hπs c S hS0 hInn hu u0 hu0 d0 b0 hD0 ka hk hkg a ha hx l hl
    hlp be hbe hnr u1 d1 e1 hu1 hd1 hF hR j hj e (hall e) hconj

private lemma nrLEndB_comm_root {L : Type} [Field L] (g h : L →+* L) (m : ℕ) (x : L) (hm : 1 ≤ m)
    (hx : x ^ m = 1) : g (h x) = h (g x) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hx
    exact zero_ne_one hx
  let u : Lˣ := Units.mk0 x hx0
  have hu : u ∈ rootsOfUnity m L := by
    rw [mem_rootsOfUnity]; ext; simp [u, hx]
  let ξ : rootsOfUnity m L := ⟨u, hu⟩
  have : NeZero m := ⟨by omega⟩
  obtain ⟨s, hs⟩ := (restrictRootsOfUnity g m).map_cyclic
  obtain ⟨t, ht⟩ := (restrictRootsOfUnity h m).map_cyclic
  have key : restrictRootsOfUnity g m (restrictRootsOfUnity h m ξ) =
      restrictRootsOfUnity h m (restrictRootsOfUnity g m ξ) := by
    rw [hs, ht, hs, ht, ← zpow_mul, ← zpow_mul, mul_comm]
  have := congrArg (fun z : rootsOfUnity m L => ((z : Lˣ) : L)) key
  simpa [ξ, u] using this

private lemma nrLEndB_comm_k (p : ℕ) (hp : 2 ≤ p) {K : Type} [Field K] (g h : HE.GK K)
    (x : HE.Cl K) (hx : x ∈ HE.kSet (K := K) p) : g (h x) = h (g x) := by
  obtain ⟨n, hn, hxn⟩ := hx
  by_cases h0 : x = 0
  · subst h0; simp
  have hpn : 2 ≤ p ^ n := le_trans hp (Nat.le_self_pow (by omega) p)
  have hx1 : x ^ (p ^ n - 1) = 1 := by
    have h2 : x ^ (p ^ n - 1) * x = 1 * x := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hxn, one_mul]
    exact mul_right_cancel₀ h0 h2
  exact nrLEndB_comm_root (g : HE.Cl K →+* HE.Cl K) (h : HE.Cl K →+* HE.Cl K) _ x (by omega) hx1

private lemma nrLEndB_kSet_map (p : ℕ) {K : Type} [Field K] (g : HE.GK K) (x : HE.Cl K)
    (hx : x ∈ HE.kSet (K := K) p) : g x ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, hxn⟩ := hx
  exact ⟨n, hn, by rw [← map_pow, hxn]⟩

theorem nrLEndB_comm : CommutatorFixesConstants := by
  intro p hp K _ g h x hx
  have hy : h⁻¹ x ∈ HE.kSet (K := K) p := nrLEndB_kSet_map p h⁻¹ x hx
  have h1 : h (g⁻¹ (h⁻¹ x)) = g⁻¹ (h (h⁻¹ x)) := (nrLEndB_comm_k p hp g⁻¹ h _ hy).symm
  have h2 : h (h⁻¹ x) = x := by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
  have h3 : g (g⁻¹ x) = x := by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
  show (g * h * g⁻¹ * h⁻¹) x = x
  simp only [AlgEquiv.mul_apply]
  rw [h1, h2, h3]

theorem nrLEndB_leafCore (h1 : FiniteMatchingLevelOne) (hC : MatchingStepOfFrobeniusConjugate) (hL : FiniteMatchingLimit) : AllMatchedOfGeometricAndFrobenius :=
  nrLEndB_leaf h1 (nrLEndB_step hC nrLEndB_comm) hL

end GenusZeroPrimeToP
end G
end PadicSections
