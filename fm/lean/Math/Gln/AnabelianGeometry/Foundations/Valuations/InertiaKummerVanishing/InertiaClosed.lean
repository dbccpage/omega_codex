import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaKummerVanishing.TopologicalLemmas

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K]

def absGaloisInertiaSubgroup (s : ValuationSubring (Cl K)) : Subgroup (GK K) where
  carrier := {g | InertAt g s}
  one_mem' := by
    refine ⟨fun a => Iff.rfl, fun a _ => ?_⟩
    simp
  mul_mem' := by
    rintro g h ⟨hg1, hg2⟩ ⟨hh1, hh2⟩
    refine ⟨fun a => ?_, fun a ha => ?_⟩
    · show g (h a) ∈ s ↔ a ∈ s
      rw [hg1, hh1]
    · show s.valuation (g (h a) - a) < 1
      have hha : h a ∈ s := (hh1 a).2 ha
      have e : g (h a) - a = (g (h a) - h a) + (h a - a) := by ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (hg2 _ hha) (hh2 a ha))
  inv_mem' := by
    rintro g ⟨hg1, hg2⟩
    have key : ∀ a, g (g⁻¹ a) = a := fun a => by
      rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
    refine ⟨fun a => ?_, fun a ha => ?_⟩
    · rw [← hg1 (g⁻¹ a), key]
    · have hb : g⁻¹ a ∈ s := (hg1 _).1 (by rw [key]; exact ha)
      have := hg2 _ hb
      rw [key] at this
      rw [← Valuation.map_neg, neg_sub]
      exact this

theorem absGaloisInertiaSubgroup_closed (s : ValuationSubring (Cl K)) :
    IsClosed ((absGaloisInertiaSubgroup s : Subgroup (GK K)) : Set (GK K)) := by
  have := isClosed_setOf_forall_galois_apply (K := K) (fun a b => (b ∈ s ↔ a ∈ s) ∧ (a ∈ s → s.valuation (b - a) < 1))
  convert this using 1
  ext g
  simp only [SetLike.mem_coe, Set.mem_setOf_eq]
  show InertAt g s ↔ _
  unfold InertAt
  constructor
  · rintro ⟨h1, h2⟩ a; exact ⟨h1 a, h2 a⟩
  · intro h; exact ⟨fun a => (h a).1, fun a => (h a).2⟩

theorem closure_zpowers_subset_of_isClosed (H : Subgroup (GK K)) (hH : IsClosed (H : Set (GK K))) {y : GK K}
    (hy : y ∈ H) : closure (Subgroup.zpowers y : Set (GK K)) ⊆ H :=
  closure_minimal (fun _ hz => (Subgroup.zpowers_le.2 hy) hz) hH

theorem absGaloisInertiaSubgroup_closure {s : ValuationSubring (Cl K)} {y z : GK K} (hy : InertAt y s)
    (hz : z ∈ closure (Subgroup.zpowers y : Set (GK K))) : InertAt z s :=
  closure_zpowers_subset_of_isClosed (absGaloisInertiaSubgroup s) (absGaloisInertiaSubgroup_closed s) (y := y) hy hz

theorem absGaloisInertiaSubgroup_zpow {s : ValuationSubring (Cl K)} {y : GK K} (hy : InertAt y s) (j : ℤ) :
    InertAt (y ^ j) s :=
  (absGaloisInertiaSubgroup s).zpow_mem (show y ∈ absGaloisInertiaSubgroup s from hy) j

theorem absGaloisInertiaSubgroup_pow {s : ValuationSubring (Cl K)} {y : GK K} (hy : InertAt y s) (j : ℕ) :
    InertAt (y ^ j) s :=
  (absGaloisInertiaSubgroup s).pow_mem (show y ∈ absGaloisInertiaSubgroup s from hy) j

theorem exists_inv_mul_zpow_mem_of_mem_closure {ta z : GK K} (hz : z ∈ closure (Subgroup.zpowers ta : Set (GK K)))
    (N : Subgroup (GK K)) (hN : IsOpen (N : Set (GK K))) : ∃ j : ℤ, z⁻¹ * ta ^ j ∈ N := by
  have hU : IsOpen ((fun x => z * x) '' (N : Set (GK K))) := isOpenMap_mul_left z _ hN
  have hzU : z ∈ (fun x => z * x) '' (N : Set (GK K)) := ⟨1, N.one_mem, mul_one z⟩
  obtain ⟨w, hwU, hw⟩ := mem_closure_iff.1 hz _ hU hzU
  obtain ⟨x, hx, rfl⟩ := hwU
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hw
  refine ⟨j, ?_⟩
  rw [hj, inv_mul_cancel_left]
  exact hx

theorem eq_one_of_inertAt_top {y : GK K} (hy : InertAt y (⊤ : ValuationSubring (Cl K))) : y = 1 := by
  ext a
  show y a = a
  by_contra hne
  have hd : y a - a ≠ 0 := sub_ne_zero.2 hne
  have h1 := hy.2 a (ValuationSubring.mem_top _)
  have h2 : (⊤ : ValuationSubring (Cl K)).valuation (y a - a)⁻¹ ≤ 1 :=
    (⊤ : ValuationSubring (Cl K)).valuation_le_one_iff _ |>.2 (ValuationSubring.mem_top _)
  rw [map_inv₀] at h2
  have h3 : 1 ≤ (⊤ : ValuationSubring (Cl K)).valuation (y a - a) := by
    have hv : (⊤ : ValuationSubring (Cl K)).valuation (y a - a) ≠ 0 := by
      rw [Valuation.ne_zero_iff]; exact hd
    exact (inv_le_one₀ (pos_iff_ne_zero.2 hv)).1 h2
  exact absurd h1 (not_lt.2 h3)

end G
end PadicSections

end
