import Gln.AnabelianGeometry.Foundations.Valuations.Places.ResidueSection

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots CharacterSumRootsModLevel EulerProductAndPowerSums KummerReductionSourceData

variable {K : Type} [Field K] {p : ℕ} [hp : Fact p.Prime] [hc : CharP (HE.Cl K) p]

omit hp hc in
theorem apply_mem_iff_of_act_eq₂ {g : HE.GK K} {w : ValuationSubring (HE.Cl K)} (h : HE.act g w = w) (a : HE.Cl K) :
    g a ∈ w ↔ a ∈ w := by
  have h1 : ∀ b, g.symm b ∈ w ↔ b ∈ w := fun b => by
    conv_rhs => rw [← h]
    rfl
  have := h1 (g a)
  simp only [AlgEquiv.symm_apply_apply] at this
  exact this.symm

omit hp hc in
theorem valuation_apply_lt_one_of_act_eq {g : HE.GK K} {w : ValuationSubring (HE.Cl K)} (h : HE.act g w = w) {m : HE.Cl K}
    (hm : w.valuation m < 1) : w.valuation (g m) < 1 := by
  by_cases h0 : m = 0
  · rw [h0, map_zero, map_zero]; exact zero_lt_one
  have h0' : g m ≠ 0 := by simpa using h0
  rw [valuation_lt_one_iff_inv_not_mem w h0] at hm
  rw [valuation_lt_one_iff_inv_not_mem w h0', ← map_inv₀, apply_mem_iff_of_act_eq₂ h]
  exact hm

theorem inertia_and_frobenius_on_constants (w : ValuationSubring (HE.Cl K))
    (hres : ∀ x ∈ w, ∃ c ∈ HE.kSet (K := K) p, w.valuation (x - c) < 1)
    (hin : ∀ g : HE.GK K, HE.InertAt g w ↔ HE.act g w = w ∧ ∀ c ∈ HE.kSet (K := K) p, g c = c) :
    ∀ g, HE.act g w = w → (g ∈ HE.barPart (K := K) p ⊤ ↔ HE.InertAt g w) ∧ ∀ n, 1 ≤ n →
      ((∀ c ∈ HE.kSet (K := K) p, g c = c ^ p ^ n) ↔ HE.Fr p g w n) := by
  intro g hg
  refine ⟨?_, ?_⟩
  · rw [hin g]
    exact ⟨fun h => ⟨hg, h.2⟩, fun h => ⟨Subgroup.mem_top g, h.2⟩⟩
  intro n hn
  constructor
  · intro hcst
    refine ⟨hn, apply_mem_iff_of_act_eq₂ hg, ?_⟩
    intro a ha
    obtain ⟨c, hcs, hv⟩ := hres a ha
    have e : g a - a ^ p ^ n = g (a - c) - (a - c) ^ p ^ n := by
      have h1 : (a - c) ^ p ^ n = a ^ p ^ n - c ^ p ^ n := sub_pow_char_pow a c n
      rw [h1, map_sub, hcst c hcs]; ring
    rw [e]
    refine valuation_sub_lt_one₂ w (valuation_apply_lt_one_of_act_eq hg hv) ?_
    rw [map_pow]
    exact pow_lt_one₀ zero_le hv (pow_ne_zero _ hp.out.ne_zero)
  · intro hF c hcs
    have h1 := hF.2.2 c (constant_mem_valuationSubring₃ w hcs)
    exact constant_eq_of_valuation_sub_lt_one₂ w (HE.absoluteGalois_apply_mem_kSet p g hcs) (ConstantSetClosure.kSet_pow hcs _) h1

omit hp hc in
theorem act_valuation_lt_one_iff (τ : HE.GK K) (w₀ : ValuationSubring (HE.Cl K)) (y : HE.Cl K) :
    (HE.act τ w₀).valuation y < 1 ↔ w₀.valuation (τ.symm y) < 1 := by
  by_cases hy : y = 0
  · simp [hy]
  have hy' : τ.symm y ≠ 0 := by simpa using hy
  rw [valuation_lt_one_iff_inv_not_mem _ hy, valuation_lt_one_iff_inv_not_mem _ hy']
  simp [HE.act, ValuationSubring.mem_comap, map_inv₀]

omit hp hc in
theorem frobenius_congr_conj_act {g τ : HE.GK K} {w₀ : ValuationSubring (HE.Cl K)} {N : ℕ}
    (hg1 : ∀ b, g b ∈ w₀ ↔ b ∈ w₀) (hg2 : ∀ b ∈ w₀, w₀.valuation (g b - b ^ N) < 1) :
    (∀ b, (τ * g * τ⁻¹) b ∈ HE.act τ w₀ ↔ b ∈ HE.act τ w₀) ∧
      ∀ b ∈ HE.act τ w₀, (HE.act τ w₀).valuation ((τ * g * τ⁻¹) b - b ^ N) < 1 := by
  have hs : ∀ b, τ.symm ((τ * g * τ⁻¹) b) = g (τ.symm b) := fun b => by
    rw [AlgEquiv.aut_inv]; simp [AlgEquiv.mul_apply]
  have hm : ∀ b, b ∈ HE.act τ w₀ ↔ τ.symm b ∈ w₀ := fun b => Iff.rfl
  refine ⟨fun b => ?_, fun b hb => ?_⟩
  · rw [hm, hm, hs, hg1]
  · rw [act_valuation_lt_one_iff, map_sub, map_pow, hs]
    exact hg2 _ ((hm b).mp hb)

end AffineCurveCorrespondences
end G
end PadicSections
