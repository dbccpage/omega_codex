import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolFiltration.DualNumbersMap
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.NormalForm.Inversions

namespace PadicSections
namespace MagnusRankThree

open MagnusFiltration MagnusFiltration.SurfaceWeightFiltration MagnusFiltration.SurfaceMagnusMaps TrivSqZeroExt

noncomputable def AbelianizationLinearForm (p : ℕ) [Fact p.Prime] {g : ℕ} {F : Type} [Group F]
    (ab : F → (SL g → ℤ_[p])) (hadd : ∀ a b, ab (a * b) = ab a + ab b) (K : ℕ)
    (σ : SL g → ZMod (p ^ K)) : F →* Multiplicative (ZMod (p ^ K)) where
  toFun f := Multiplicative.ofAdd (∑ i, σ i * PadicInt.toZModPow K (ab f i))
  map_one' := by
    have h1 : ab 1 = 0 := by
      have := hadd 1 1
      rw [mul_one] at this
      exact (left_eq_add).mp this
    simp [h1]
  map_mul' a b := by
    simp only [hadd, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib, ofAdd_add]

theorem isOpen_ker_abelianizationLinearForm (p : ℕ) [Fact p.Prime] {g : ℕ} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] (ab : F → (SL g → ℤ_[p])) (hc : Continuous ab)
    (hadd : ∀ a b, ab (a * b) = ab a + ab b) (K : ℕ) (σ : SL g → ZMod (p ^ K)) :
    IsOpen ((AbelianizationLinearForm p ab hadd K σ).ker : Set F) := by
  have h1 : ab 1 = 0 := by
    have := hadd 1 1
    rw [mul_one] at this
    exact (left_eq_add).mp this
  have hr : ((p : ℝ) ^ (-(K : ℤ))) ≠ 0 := by
    have := (Fact.out : p.Prime).pos
    positivity
  set S : Set F := ⋂ i, (fun f => ab f i) ⁻¹' Metric.closedBall 0 ((p : ℝ) ^ (-(K : ℤ)))
  have hS : IsOpen S := isOpen_iInter_of_finite fun i =>
    (IsUltrametricDist.isOpen_closedBall 0 hr).preimage ((continuous_apply i).comp hc)
  have h1S : (1 : F) ∈ S := by
    simp only [S, Set.mem_iInter, Set.mem_preimage, h1, Pi.zero_apply, Metric.mem_closedBall,
      dist_self]
    intro i; positivity
  have hsub : S ⊆ ((AbelianizationLinearForm p ab hadd K σ).ker : Set F) := by
    intro f hf
    simp only [S, Set.mem_iInter, Set.mem_preimage, mem_closedBall_zero_iff] at hf
    have h0 : ∀ i, PadicInt.toZModPow K (ab f i) = 0 := by
      intro i
      have := (PadicInt.norm_le_pow_iff_mem_span_pow (ab f i) K).mp (hf i)
      rw [← PadicInt.ker_toZModPow] at this
      exact this
    show AbelianizationLinearForm p ab hadd K σ f = 1
    simp [AbelianizationLinearForm, h0]
  exact Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (hS.mem_nhds h1S) hsub)

theorem cast_padicIntRepresentative_of_le (p : ℕ) [Fact p.Prime] {K N : ℕ} (h : K ≤ N) (z : ℤ_[p]) :
    ((padicIntRepresentative p N z : ℤ) : ZMod (p ^ K)) = PadicInt.toZModPow K z := by
  unfold padicIntRepresentative
  rw [Int.cast_natCast, ZMod.natCast_val, PadicInt.cast_toZModPow K N h]

theorem linearEquiv_apply_eq_sum_single (p : ℕ) [Fact p.Prime] {g : ℕ}
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (v : SL g → ℤ_[p]) (a : SL g) :
    κ v a = ∑ i, v i * κ (Pi.single i 1) a := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (Pi.single i (v i) : SL g → ℤ_[p]) = v i • Pi.single i 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, Pi.smul_apply, smul_eq_mul]

end MagnusRankThree
end PadicSections
