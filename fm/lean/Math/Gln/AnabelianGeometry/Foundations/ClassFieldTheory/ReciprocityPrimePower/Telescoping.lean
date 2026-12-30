import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityPrimePower.Coboundary

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

variable {K : Type} [Field K] {l : ℕ} [Fact l.Prime]

theorem telescopingProduct_eq {G : Type} [CommGroup G] (f : ℕ → G) :
    ∀ d : ℕ, ∏ j ∈ Finset.range d, f j * (f (j + 1))⁻¹ = f 0 * (f d)⁻¹
  | 0 => by simp
  | d + 1 => by
    rw [Finset.prod_range_succ, telescopingProduct_eq f d]
    rw [mul_assoc, ← mul_assoc (f d)⁻¹, inv_mul_cancel, one_mul]

theorem telescoping_of_trivial_on_stabilizers {p : ℕ} (hp : p.Prime) {ka : Type} [Field ka] [Finite ka] [CharP ka p]
    [Algebra ka K] (hK : B.IsFunField ka K) (et : GK K →* (PadicAlgCl l)ˣ)
    (hst : ∀ w : ValuationSubring (Cl K), w ≠ ⊤ → ∀ s ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K), act s w = w → et s = 1)
    (ph : GK K) (hph : ∀ c ∈ kSet (K := K) p, ph c = c ^ Nat.card ka)
    (x : B.HPlace ka K) (g : GK K) (hg : g ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K)) (hF : IsFrobeniusOverPlace x (g * ph ^ x.deg))
    (T : Finset (letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)))
    (hT : ∀ P, P ∈ T ↔ constantExtensionPlaceOver x P.1) :
    ∏ P ∈ T, frobeniusIndexRatio p et ph P.1 = (et g)⁻¹ := by
  obtain ⟨w0, hb0, hF0⟩ := hF
  have hw0t : w0 ≠ ⊤ := by
    intro h; apply x.2.2; rw [← hb0]; exact below_eq_top_of_eq_top w0 h
  have h0 := PlaceBelowFiniteField.card_ne_zero_of_frob w0 _ hF0
  rw [hb0] at h0
  have hQ := card_residueField_eq_card_pow_deg₂ x h0
  obtain ⟨Pl, hPl, -, hprod⟩ := placeCocycle_prod hp hK ph hph x w0 hw0t hb0 hQ T hT
    (fun P => frobeniusIndexRatio p et ph P.1)
  rw [hprod]
  have hW := frobeniusTranslateValuation_ne_top_and_below ph x w0 hw0t hb0
  set f : ℕ → (PadicAlgCl l)ˣ := fun j => valuationCharacterIndex p et (act ph (frobeniusTranslateValuation ph w0 j)) with hf
  have hv : ∀ j, frobeniusTranslateValuation ph w0 j = act (ph ^ j)⁻¹ w0 := fun j => comap_galois_eq_act_inv _ _
  have hstep : ∀ j, act ph (frobeniusTranslateValuation ph w0 (j + 1)) = frobeniusTranslateValuation ph w0 j := by
    intro j
    rw [hv, hv, ← act_valuationSubring_mul]
    congr 1
    rw [pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  have hc : ∀ j, frobeniusIndexRatio p et ph (Pl j).1 = f j * (f (j + 1))⁻¹ := by
    intro j
    rw [← hPl j, frobeniusIndexRatio_eq_index_act_mul_inv et hst hp (ka := ka) ph _ (hW j).1]
    simp only [hf, hstep]
  rw [Finset.prod_congr rfl fun j _ => hc j, telescopingProduct_eq]
  set d := x.deg
  set A : GK K := ph * (ph ^ d)⁻¹
  have hFix := act_eq_self_of_frobAt _ w0 hF0
  have hA : act ph w0 = act (A * g⁻¹ * A⁻¹) (act ph (frobeniusTranslateValuation ph w0 d)) := by
    rw [hv d, ← act_valuationSubring_mul, ← act_valuationSubring_mul]
    have hFix' : act (g * ph ^ d)⁻¹ w0 = w0 := by
      conv_lhs => rw [← hFix]
      rw [act_inv_act_valuationSubring₂]
    conv_lhs => rw [← hFix']
    rw [← act_valuationSubring_mul]
    congr 1
    simp only [A]
    group
  have htg : A * g⁻¹ * A⁻¹ ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K) := by
    have := conj_mem_geometric (p := p) A g⁻¹ (inv_mem_geometricGroupOfSubfield hg)
    exact this
  have het : et (A * g⁻¹ * A⁻¹) = (et g)⁻¹ := by
    rw [map_mul, map_mul, mul_comm (et A), mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one,
      map_inv]
  have hf0 : f 0 = (et g)⁻¹ * f d := by
    have h1 : frobeniusTranslateValuation ph w0 0 = w0 := by rw [hv, pow_zero, inv_one, valuationSubring_act_one]
    simp only [hf]
    rw [h1, hA, valuationCharacterIndex_act et hst hp (ka := ka) _ htg _ (act_valuationSubring_ne_top ph (hW d).1), het]
  rw [hf0, mul_assoc, mul_inv_cancel, mul_one]

end FunctionFieldLFunctionRoots
end G
end PadicSections
