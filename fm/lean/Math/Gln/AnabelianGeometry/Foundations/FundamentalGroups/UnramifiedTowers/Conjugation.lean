import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTowers.PlacesOffS

noncomputable section

namespace PadicSections
namespace G
namespace ValuationActionConjugation

open HE

theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₂₅ {L : Type} [Field L] (w : ValuationSubring L) (x : L) :
    w.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ w := by
  by_cases hx : x = 0
  · simp [hx]
  · have hp : 0 < w.valuation x := (Valuation.pos_iff _).2 hx
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, inv_le_one₀ hp]
    simp [hx, not_le]

variable {K : Type} [Field K]

theorem val_map (g : GK K) (w : ValuationSubring (Cl K)) (hg : ∀ a, g a ∈ w ↔ a ∈ w) (x : Cl K) :
    w.valuation (g x) < 1 ↔ w.valuation x < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₂₅, valuation_lt_one_iff_eq_zero_or_inv_notMem₂₅, ← map_inv₀, hg]
  simp

theorem val_act (g : GK K) (u : ValuationSubring (Cl K)) (x : Cl K) :
    (act g u).valuation x < 1 ↔ u.valuation (g.symm x) < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₂₅, valuation_lt_one_iff_eq_zero_or_inv_notMem₂₅]
  simp [act, ValuationSubring.mem_comap, map_inv₀]

theorem mem_act (g : GK K) (u : ValuationSubring (Cl K)) (x : Cl K) :
    x ∈ act g u ↔ g.symm x ∈ u := by
  simp [act, ValuationSubring.mem_comap]

theorem inert_one (u : ValuationSubring (Cl K)) : InertAt (1 : GK K) u :=
  ⟨fun a => by simp, fun a _ => by simp⟩

theorem inert_mul {g h : GK K} {u : ValuationSubring (Cl K)} (hg : InertAt g u) (hh : InertAt h u) :
    InertAt (g * h) u := by
  refine ⟨fun a => by rw [AlgEquiv.mul_apply, hg.1, hh.1], fun a ha => ?_⟩
  rw [AlgEquiv.mul_apply, show g (h a) - a = (g (h a) - h a) + (h a - a) by ring]
  exact Valuation.map_add_lt _ (hg.2 _ ((hh.1 a).2 ha)) (hh.2 a ha)

theorem inert_inv {g : GK K} {u : ValuationSubring (Cl K)} (hg : InertAt g u) : InertAt g⁻¹ u := by
  have h1 : ∀ a, g⁻¹ a ∈ u ↔ a ∈ u := by
    intro a
    have := hg.1 (g⁻¹ a)
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at this
    exact this.symm
  refine ⟨h1, fun a ha => ?_⟩
  rw [← val_map g u hg.1, map_sub, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply,
    Valuation.map_sub_swap]
  exact hg.2 a ha

theorem act_mul (g h : GK K) (u : ValuationSubring (Cl K)) : act (g * h) u = act g (act h u) := by
  ext x
  simp only [mem_act]
  rfl

theorem act_one (u : ValuationSubring (Cl K)) : act (1 : GK K) u = u := by
  ext x
  simp only [mem_act]
  rfl

theorem act_inv_act (g : GK K) (u : ValuationSubring (Cl K)) : act g⁻¹ (act g u) = u := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem act_inv_of (g : GK K) (u : ValuationSubring (Cl K)) (h : act g u = u) : act g⁻¹ u = u := by
  conv_lhs => rw [← h]
  exact act_inv_act g u

theorem inert_conj (g : GK K) {i : GK K} {u : ValuationSubring (Cl K)} (hi : InertAt i u) :
    InertAt (g * i * g⁻¹) (act g u) := by
  have e : ∀ a, g.symm ((g * i * g⁻¹) a) = i (g.symm a) := by
    intro a
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.symm_apply_apply, AlgEquiv.aut_inv]
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · rw [mem_act, mem_act, e, hi.1]
  · rw [val_act, map_sub, e]
    exact hi.2 _ ((mem_act g u a).1 ha)

theorem fr_conj (g : GK K) {p : ℕ} {i : GK K} {u : ValuationSubring (Cl K)} (hi : Fr p i u 1) :
    Fr p (g * i * g⁻¹) (act g u) 1 := by
  have e : ∀ a, g.symm ((g * i * g⁻¹) a) = i (g.symm a) := by
    intro a
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.symm_apply_apply, AlgEquiv.aut_inv]
  refine ⟨le_refl 1, fun a => ?_, fun a ha => ?_⟩
  · rw [mem_act, mem_act, e, hi.2.1]
  · rw [val_act, map_sub, e, map_pow]
    exact hi.2.2 _ ((mem_act g u a).1 ha)

theorem below_act (g : GK K) (u : ValuationSubring (Cl K)) : below (act g u) = below u := by
  ext x
  simp only [below, ValuationSubring.mem_comap, mem_act]
  simp

theorem act_ne_top (g : GK K) {u : ValuationSubring (Cl K)} (hu : u ≠ ⊤) : act g u ≠ ⊤ := by
  intro h
  apply hu
  rw [eq_top_iff]
  intro b _
  have : g b ∈ act g u := by rw [h]; trivial
  rw [mem_act, AlgEquiv.symm_apply_apply] at this
  exact this

theorem off_act {S : Set (ValuationSubring K)} (g : GK K) {u : ValuationSubring (Cl K)}
    (hu : UnramifiedTowerFamily.Off S u) : UnramifiedTowerFamily.Off S (act g u) :=
  ⟨act_ne_top g hu.1, by rw [below_act]; exact hu.2⟩

theorem fp_conj {S : Set (ValuationSubring K)} {p : ℕ} (g : GK K) {i : GK K} (hi : UnramifiedTowerFamily.IsDegreeOneFrobeniusOffS₂ S p i) :
    UnramifiedTowerFamily.IsDegreeOneFrobeniusOffS₂ S p (g * i * g⁻¹) := by
  obtain ⟨u, hu, hf⟩ := hi
  exact ⟨act g u, off_act g hu, fr_conj g hf⟩

end ValuationActionConjugation
end G
end PadicSections
