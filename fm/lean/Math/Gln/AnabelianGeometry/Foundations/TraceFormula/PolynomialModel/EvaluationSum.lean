import Gln.AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.TeichmullerPowerSums

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace RootsOfUnityEvalSum

open Polynomial KummerReductionSourceData TeichmullerPowerSums
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

local notation "𝕂" => PadicAlgCl p

theorem filter_dvd (N A : ℕ) (hN : 0 < N) :
    (Finset.range (N * A + 1)).filter (fun i => N ∣ i) =
      (Finset.range (A + 1)).map ⟨fun j => N * j, mul_right_injective₀ (by omega)⟩ := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨hi, t, rfl⟩
    refine ⟨t, ?_, rfl⟩
    have : N * t ≤ N * A := by omega
    have := Nat.le_of_mul_le_mul_left this hN
    omega
  · rintro ⟨t, ht, rfl⟩
    refine ⟨?_, t, rfl⟩
    have : N * t ≤ N * A := Nat.mul_le_mul_left N (by omega)
    omega

theorem sum_eval [CharP k p] (om : TeichmullerMapData k p) {Q : ℕ} (hQ : 1 < Q) (hpQ : p ∣ Q) (g : 𝕂[X])
    (A : ℕ) (hdeg : g.natDegree ≤ (Q - 1) * A) :
    ∑ y ∈ NonzeroFrobeniusFixedRoots k Q, g.eval (om.om y) =
      ((Q - 1 : ℕ) : 𝕂) * ∑ j ∈ Finset.range (A + 1), g.coeff ((Q - 1) * j) := by
  have hN : 0 < Q - 1 := by omega
  have hlt : g.natDegree < (Q - 1) * A + 1 := by omega
  simp_rw [eval_eq_sum_range' hlt]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_teichmuller_pow om hQ hpQ]
  have e1 : ∑ i ∈ Finset.range ((Q - 1) * A + 1),
      g.coeff i * (if (Q - 1) ∣ i then ((Q - 1 : ℕ) : 𝕂) else 0) =
      ∑ i ∈ (Finset.range ((Q - 1) * A + 1)).filter (fun i => (Q - 1) ∣ i),
        g.coeff i * ((Q - 1 : ℕ) : 𝕂) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [e1, filter_dvd _ _ hN, Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.Embedding.coeFn_mk]
  ring

end RootsOfUnityEvalSum
end Hzk
end G
end PadicSections
