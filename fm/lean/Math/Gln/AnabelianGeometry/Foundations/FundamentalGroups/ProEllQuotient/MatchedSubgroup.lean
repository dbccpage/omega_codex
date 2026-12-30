import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProEllQuotient.FiltrationDivisibility
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProEllQuotient.Part01
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProEllQuotient.InertiaMatching

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

variable {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {n : ℕ} (π : E →* HE.GK K) (l : ℕ) (a : Fin n → Option (HE.Cl K))
    (be : π.ker →* HR.MarkedLineGaloisGroup l a)

theorem nrLEndP_one : NrLRelAt π l a be 1 := by
  refine ⟨RingEquiv.refl _, rfl, fun x => by simp, fun f x => ?_⟩
  have : (⟨(1 : E) * f.1 * 1⁻¹, (MonoidHom.normal_ker π).conj_mem f.1 f.2 1⟩ : π.ker) = f := by
    ext; simp
  rw [this]; rfl

theorem nrLEndP_mul {e e' : E} (h : NrLRelAt π l a be e) (h' : NrLRelAt π l a be e') :
    NrLRelAt π l a be (e * e') := by
  obtain ⟨gh, ht, hc, hr⟩ := h
  obtain ⟨gh', ht', hc', hr'⟩ := h'
  refine ⟨gh'.trans gh, ?_, fun x => ?_, fun f x => ?_⟩
  · show gh (gh' _) = _
    rw [ht', ht]
  · show gh (gh' _) = _
    rw [hc', hc, map_mul, AlgEquiv.mul_apply]
  · have h1 := hr' f
    have h2 := hr ⟨e' * f.1 * e'⁻¹, (MonoidHom.normal_ker π).conj_mem f.1 f.2 e'⟩
    have heq : (⟨e * e' * f.1 * (e * e')⁻¹, (MonoidHom.normal_ker π).conj_mem f.1 f.2 (e * e')⟩ : π.ker)
        = ⟨e * (e' * f.1 * e'⁻¹) * e⁻¹, (MonoidHom.normal_ker π).conj_mem _
          ((MonoidHom.normal_ker π).conj_mem f.1 f.2 e') e⟩ := by
      ext; simp [mul_assoc]
    rw [heq, h2 x, h1]
    rfl

theorem nrLEndP_inv {e : E} (h : NrLRelAt π l a be e) : NrLRelAt π l a be e⁻¹ := by
  obtain ⟨gh, ht, hc, hr⟩ := h
  refine ⟨gh.symm, ?_, fun x => ?_, fun f x => ?_⟩
  · show gh.symm _ = _
    rw [RingEquiv.symm_apply_eq, ht]
  · rw [RingEquiv.symm_apply_eq, hc]
    congr 1
    show x = (π e * π e⁻¹) x
    rw [← map_mul, mul_inv_cancel, map_one]; rfl
  · set f' : π.ker := ⟨e⁻¹ * f.1 * e⁻¹⁻¹, (MonoidHom.normal_ker π).conj_mem f.1 f.2 e⁻¹⟩
    have hf : (⟨e * f'.1 * e⁻¹, (MonoidHom.normal_ker π).conj_mem f'.1 f'.2 e⟩ : π.ker) = f := by
      ext; simp [f', mul_assoc]
    have h1 := hr f' (gh x)
    rw [hf] at h1
    rw [RingEquiv.symm_symm, h1]
    simp

theorem nrLEndP_ker (f0 : π.ker) : NrLRelAt π l a be (f0 : E) := by
  refine ⟨(be f0).toRingEquiv, ?_, fun x => ?_, fun f x => ?_⟩
  · show (be f0) (HR.tM l a) = HR.tM l a
    exact (be f0).commutes _
  · have h0 : π (f0 : E) = 1 := f0.2
    rw [h0]
    exact (be f0).commutes _
  · have heq : (⟨(f0 : E) * f.1 * (f0 : E)⁻¹, (MonoidHom.normal_ker π).conj_mem f.1 f.2 f0⟩ : π.ker)
        = f0 * f * f0⁻¹ := rfl
    rw [heq, map_mul, map_mul, map_inv]
    rfl

def nrLEndP_grp : Subgroup E where
  carrier := {e | NrLRelAt π l a be e}
  one_mem' := nrLEndP_one π l a be
  mul_mem' := nrLEndP_mul π l a be
  inv_mem' := nrLEndP_inv π l a be

theorem nrLEndP_pow {e : E} (h : NrLRelAt π l a be e) (m : ℕ) : NrLRelAt π l a be (e ^ m) :=
  (nrLEndP_grp π l a be).pow_mem h m

theorem lawOfMatchedLiftOverEach_holds : LawOfMatchedLiftOverEach := by
  intro p n hp hn ka' K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs c S hS hInn hu u0 hu0 d0 b0 hD0 ka hk hkg
    a ha hx l hl hlp be hbe hnr hall
  refine nrLOne_rest π l a be hbe.2.1 fun g gh _ _ => ?_
  obtain ⟨e, he⟩ := hπs g
  exact ⟨e, he, hall e⟩

theorem nrLEndP_leaf (hD : MatchedOfPowerMatched) (hA : MatchedOfGeometricAndFrobenius) : AllMatchedOfGeometricAndFrobenius :=
  nrLEnd_of hD hA lawOfMatchedLiftOverEach_holds

def MatchingLevelSuccOfGeometric : Prop :=
  CofWith fun p K _ E _ _ _ π n c S =>
    ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, Dat p π c u0 d0 b0 → ∀ ka, KSk p S (Dat p π c) u0 d0 b0 ka →
    CrossedMapGroupCompatibility p π c S d0 ka → ∀ a, PointsForRelation p S (Dat p π c) a → CrossedMapKummerForm p d0 ka a →
    ∀ l : ℕ, l.Prime → l ≠ p →
      ∀ be : π.ker →* HR.MarkedLineGaloisGroup l a, IsProLQuotientMatchingInertia π c l a be → NrLNrm p π c l a be → (∃ (u1 : ValuationSubring (HE.Cl K)) (d1 : ℕ) (e1 : E), u1 ∈ closurePlacesOffSet S ∧ 1 ≤ d1 ∧
          HE.Fr p (π e1) u1 d1 ∧ NrLRelAt π l a be e1) →
        (∀ e : E, FixesConstants₂ p (π e) → NrLRelAt π l a be e) →
        ∀ j : ℕ, 1 ≤ j → (∀ e : E, NrLMatchC π c l a be j e) → ∀ e : E, NrLMatchC π c l a be (j + 1) e

theorem allElementsMatched_of_inertiaMatching (h1 : InertiaMatchingLevelOne) (hS : MatchingLevelSuccOfGeometric) (hL : InertiaMatchingLimit) : AllMatchedOfGeometricAndFrobenius := by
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
    have hj : ∀ j : ℕ, ∀ e' : E, NrLMatchC π c l a be (j + 1) e' := by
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

end GenusZeroPrimeToP
end G
end PadicSections
