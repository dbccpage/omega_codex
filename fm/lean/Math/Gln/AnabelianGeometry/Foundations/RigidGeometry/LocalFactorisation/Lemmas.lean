import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalFactorisation.GroupingFactors
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem place_valuation_algebraMap_eq_one₂ {B L : Type} [Field B] [Field L] [Algebra B L] (V : HPlace B L) {c : B} (hc : c ≠ 0) :
    V.1.valuation (algebraMap B L c) = 1 := by
  have h1 : V.1.valuation (algebraMap B L c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap B L c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  have h3 : V.1.valuation (algebraMap B L c) * V.1.valuation (algebraMap B L c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  by_contra hlt
  rw [not_le] at hlt
  have : V.1.valuation (algebraMap B L c) * V.1.valuation (algebraMap B L c⁻¹) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h2) hlt
  rw [h3] at this
  exact lt_irrefl _ this

theorem valuation_le_one_of_val {B L : Type} [Field B] [Field L] [Algebra B L] (V : HPlace B L) {h : L} {c : B}
    (hv : Val V h c) : V.1.valuation h ≤ 1 := by
  have hv' : V.1.valuation (h - algebraMap B L c) < 1 := hv
  have hc : V.1.valuation (algebraMap B L c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have e : h = (h - algebraMap B L c) + algebraMap B L c := by ring
  rw [e]
  exact (Valuation.map_add _ _ _).trans (max_le hv'.le hc)

theorem sum_mul_ite_eq_cast_sum_filter {ι : Type} [Fintype ι] (P : ι → Prop) (e : ι → ℕ) :
    ∑ s, (e s : ℤ) * (if P s then 1 else 0) = ((∑ s ∈ Finset.univ.filter P, e s : ℕ) : ℤ) := by
  push_cast
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
end PadicSections.G.LocalCurveModels
