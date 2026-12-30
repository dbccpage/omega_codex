import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CompositeValuation.UnitRatio
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CompositeValuation.ResidueMap

noncomputable section

namespace PadicSections
namespace G
namespace HR

variable {k' : Type} [Field k'] {l n : ℕ} {a : Fin n → Option k'} (w : ValuationSubring (MarkedLineTower l a))

def keepsValuationRing (σ : MarkedLineGaloisGroup l a) : Prop := ∀ y, σ y ∈ w ↔ y ∈ w

theorem keepsValuationRing_mul {σ τ : MarkedLineGaloisGroup l a} (hσ : keepsValuationRing w σ) (hτ : keepsValuationRing w τ) :
    keepsValuationRing w (σ * τ) := fun y => by rw [AlgEquiv.mul_apply, hσ, hτ]

theorem keepsValuationRing_inv {σ : MarkedLineGaloisGroup l a} (hσ : keepsValuationRing w σ) : keepsValuationRing w σ⁻¹ := fun y => by
  rw [← hσ (σ⁻¹ y)]; simp

theorem keepsValuationRing_pow {σ : MarkedLineGaloisGroup l a} (hσ : keepsValuationRing w σ) (k : ℕ) : keepsValuationRing w (σ ^ k) := by
  induction k with
  | zero => intro y; simp
  | succ k ih => rw [pow_succ]; exact keepsValuationRing_mul w ih hσ

def residueCocycle (σ : MarkedLineGaloisGroup l a) (b : MarkedLineTower l a) : IsLocalRing.ResidueField w := residueOrZero w (σ b / b)

theorem residueOrZero_apply_of_keepsValuationRing (hR : ∀ z ∈ w, ∃ c : k', cM l a c ∈ w ∧ w.valuation (z - cM l a c) < 1)
    {σ : MarkedLineGaloisGroup l a} (hσ : keepsValuationRing w σ) {z : MarkedLineTower l a} (hz : z ∈ w) :
    residueOrZero w (σ z) = residueOrZero w z := by
  obtain ⟨c, hc, hzc⟩ := hR z hz
  have h1 : residueOrZero w z = residueOrZero w (cM l a c) := (residueOrZero_eq_iff w hz hc).2 hzc
  have h2 := residueOrZero_map w σ.toRingEquiv hσ hz hc h1
  have h3 : σ (cM l a c) = cM l a c := AlgEquiv.commutes σ _
  change residueOrZero w (σ z) = residueOrZero w (σ (cM l a c)) at h2
  rw [h2, h3, h1]

theorem residueCocycle_unit (hR : ∀ z ∈ w, ∃ c : k', cM l a c ∈ w ∧ w.valuation (z - cM l a c) < 1)
    {σ : MarkedLineGaloisGroup l a} (hσ : keepsValuationRing w σ) {b u : MarkedLineTower l a} (hb : b ≠ 0) (hu : w.valuation u = 1) :
    residueCocycle w σ (b * u) = residueCocycle w σ b := by
  have hu0 : u ≠ 0 := by intro h0; rw [h0, map_zero] at hu; exact zero_ne_one hu
  have he : σ (b * u) / (b * u) = (σ b / b) * (σ u * u⁻¹) := by
    rw [map_mul]; field_simp
  have hm1 := mem_of_valuation_eq_one w (valuation_apply_div_self_eq_one w σ hσ b hb)
  have hsu : σ u ∈ w := (hσ u).2 (mem_of_valuation_eq_one w hu)
  have hui := mem_of_valuation_eq_one w (valuation_inv_eq_one w hu)
  unfold residueCocycle
  rw [he, residueOrZero_mul₂ w hm1 (mul_mem hsu hui), residueOrZero_mul₂ w hsu hui,
    residueOrZero_apply_of_keepsValuationRing w hR hσ (mem_of_valuation_eq_one w hu), residueOrZero_inv w hu,
    mul_inv_cancel₀ (residueOrZero_ne_zero w hu), mul_one]

theorem residueCocycle_const {σ : MarkedLineGaloisGroup l a} {b : MarkedLineTower l a} {c : k'} (hc : c ≠ 0) :
    residueCocycle w σ (b * cM l a c) = residueCocycle w σ b := by
  have hc' : cM l a c ≠ 0 := by
    unfold cM; simpa using hc
  unfold residueCocycle
  rw [map_mul, show σ (cM l a c) = cM l a c from AlgEquiv.commutes σ _]
  congr 1
  field_simp

theorem residueCocycle_mul (hR : ∀ z ∈ w, ∃ c : k', cM l a c ∈ w ∧ w.valuation (z - cM l a c) < 1)
    {σ τ : MarkedLineGaloisGroup l a} (hσ : keepsValuationRing w σ) (hτ : keepsValuationRing w τ) {b : MarkedLineTower l a} (hb : b ≠ 0) :
    residueCocycle w (σ * τ) b = residueCocycle w σ b * residueCocycle w τ b := by
  have htb : τ b ≠ 0 := by simpa using hb
  have h1 := valuation_apply_div_self_eq_one w τ hτ b hb
  have he : (σ * τ) b / b = (σ (τ b) / τ b) * (τ b / b) := by
    rw [AlgEquiv.mul_apply]; field_simp
  have hm := mem_of_valuation_eq_one w (valuation_apply_div_self_eq_one w σ hσ (τ b) htb)
  unfold residueCocycle
  rw [he, residueOrZero_mul₂ w hm (mem_of_valuation_eq_one w h1)]
  congr 1
  have : τ b = b * (τ b / b) := by field_simp
  change residueCocycle w σ (τ b) = residueCocycle w σ b
  rw [this, residueCocycle_unit w hR hσ hb h1]

theorem residueCocycle_one {b : MarkedLineTower l a} (hb : b ≠ 0) : residueCocycle w 1 b = 1 := by
  unfold residueCocycle; rw [AlgEquiv.one_apply, div_self hb, residueOrZero_one₂]

theorem residueCocycle_pow (hR : ∀ z ∈ w, ∃ c : k', cM l a c ∈ w ∧ w.valuation (z - cM l a c) < 1)
    {σ : MarkedLineGaloisGroup l a} (hσ : keepsValuationRing w σ) {b : MarkedLineTower l a} (hb : b ≠ 0) (k : ℕ) :
    residueCocycle w (σ ^ k) b = residueCocycle w σ b ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, residueCocycle_one w hb]
  | succ k ih =>
    rw [pow_succ, residueCocycle_mul w hR (keepsValuationRing_pow w hσ k) hσ hb, ih, pow_succ]

theorem residueCocycle_inv (hR : ∀ z ∈ w, ∃ c : k', cM l a c ∈ w ∧ w.valuation (z - cM l a c) < 1)
    {σ : MarkedLineGaloisGroup l a} (hσ : keepsValuationRing w σ) {b : MarkedLineTower l a} (hb : b ≠ 0) :
    residueCocycle w σ⁻¹ b = (residueCocycle w σ b)⁻¹ := by
  have h := residueCocycle_mul w hR (keepsValuationRing_inv w hσ) hσ hb
  rw [inv_mul_cancel, residueCocycle_one w hb] at h
  exact eq_inv_of_mul_eq_one_left h.symm

end HR
end G
end PadicSections
