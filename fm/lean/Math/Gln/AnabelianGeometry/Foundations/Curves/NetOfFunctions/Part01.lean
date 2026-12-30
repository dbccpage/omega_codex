import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.TangentUnique
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.ConstantResidues

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem valuation_mul_inv_uniformizer_le_one {x : HPlace k F} {t : F} (ht : IsUnif x t) {a : F}
    (ha : x.1.valuation a < 1) : x.1.valuation (a * t⁻¹) ≤ 1 := by
  have h0 := Voc_unif_ne_zero x ht
  rw [map_mul, map_inv₀]
  calc x.1.valuation a * (x.1.valuation t)⁻¹ ≤ x.1.valuation t * (x.1.valuation t)⁻¹ :=
        mul_le_mul_left (ht.2 a ha) _
    _ = 1 := mul_inv_cancel₀ h0

theorem key_net_linear_combination {t y g : F} (ht0 : t ≠ 0) (n : ℤ) (s c d : Fin 3 → k)
    (hc : algebraMap k F (c 0 * s 0 + c 1 * s 1 + c 2 * s 2) = 0)
    (hd : algebraMap k F (d 0 * s 0 + d 1 * s 1 + d 2 * s 2) = 0) :
    (algebraMap k F (s 0) + algebraMap k F (s 1) * y + algebraMap k F (s 2) * g) * t ^ n =
      t * (algebraMap k F (s 0) * ((1 * t ^ n - algebraMap k F (c 0)) * t⁻¹ - algebraMap k F (d 0)) +
        algebraMap k F (s 1) * ((y * t ^ n - algebraMap k F (c 1)) * t⁻¹ - algebraMap k F (d 1)) +
        algebraMap k F (s 2) * ((g * t ^ n - algebraMap k F (c 2)) * t⁻¹ - algebraMap k F (d 2))) := by
  have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
  simp only [map_add, map_mul] at hc hd
  linear_combination (-(algebraMap k F (s 0) * (1 * t ^ n - algebraMap k F (c 0)) +
    algebraMap k F (s 1) * (y * t ^ n - algebraMap k F (c 1)) +
    algebraMap k F (s 2) * (g * t ^ n - algebraMap k F (c 2)))) * htt + hc + t * hd

end G
end PadicSections

namespace PadicSections
namespace G

open PadicSections.B

theorem tangentMemberExists_holds (k F : Type) [Field k] [Field F] [Algebra k F] (p : ℕ) :
    TangentMemberExists k F p := by
  intro y g Z B0 W H hG x
  have hk : IsAlgClosed k := H.2.1
  obtain ⟨t, ht⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ H.1 x
  have ht0 : t ≠ 0 := fun h => Voc_unif_ne_zero x ht (by rw [h, map_zero])
  have hvt0 : x.1.valuation t ≠ 0 := Voc_unif_ne_zero x ht
  set n := (B0 + W) x with hn
  let b : Fin 3 → F := ![1, y, g]
  have hb : ∀ i, InL (B0 + W) (b i) := by
    have h0 : 0 ≤ B0 + W := add_nonneg H.2.2.2.2.2.2.2.2.1.1 hG.1.1
    intro i
    fin_cases i
    · exact inL_one_of_nonneg₂ h0
    · exact fst_mem_riemannRochSpace H hG
    · exact snd_mem_riemannRochSpace H hG
  have hO : ∀ i, b i * t ^ n ∈ x.1 := by
    intro i
    rw [← x.1.valuation_le_one_iff, map_mul, map_zpow₀]
    calc x.1.valuation (b i) * x.1.valuation t ^ n ≤ x.1.valuation t ^ (-n) * x.1.valuation t ^ n :=
          mul_le_mul_left (hb i x t ht) _
      _ = 1 := by rw [← zpow_add₀ hvt0]; simp
  have hd1 := PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ H.1 x
  choose c hc using fun i => degreeOnePlace_res x hd1 _ (hO i)
  choose d hd using fun i => degreeOnePlace_res x hd1 _
    ((x.1.valuation_le_one_iff _).1 (valuation_mul_inv_uniformizer_le_one ht (hc i)))
  let M : Matrix (Fin 3) (Fin 3) k := Matrix.of ![c, d, 0]
  have hM : M.det = 0 := Matrix.det_eq_zero_of_row_eq_zero (2 : Fin 3) (fun j => by simp [M])
  obtain ⟨s, hs0, hs⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hM
  have r0 := congrFun hs 0
  have r1 := congrFun hs 1
  simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.zero_apply] at r0 r1
  have key := key_net_linear_combination (y := y) (g := g) ht0 n s c d (by rw [r0, map_zero]) (by rw [r1, map_zero])
  have hS : x.1.valuation (algebraMap k F (s 0) * ((1 * t ^ n - algebraMap k F (c 0)) * t⁻¹ - algebraMap k F (d 0)) +
        algebraMap k F (s 1) * ((y * t ^ n - algebraMap k F (c 1)) * t⁻¹ - algebraMap k F (d 1)) +
        algebraMap k F (s 2) * ((g * t ^ n - algebraMap k F (c 2)) * t⁻¹ - algebraMap k F (d 2)))
        ≤ x.1.valuation t := by
    have e : ∀ i, x.1.valuation (algebraMap k F (s i) * ((b i * t ^ n - algebraMap k F (c i)) * t⁻¹ -
        algebraMap k F (d i))) ≤ x.1.valuation t := fun i => by
      rw [map_mul]
      exact (mul_le_of_le_one_left' ((x.1.valuation_le_one_iff _).2 (x.2.1 _))).trans (ht.2 _ (hd i))
    exact (x.1.valuation.map_add _ _).trans (max_le ((x.1.valuation.map_add _ _).trans
      (max_le (e 0) (e 1))) (e 2))
  have hf : x.1.valuation (NetLinearMap y g s) ≤ x.1.valuation t ^ (2 - n) := by
    have h2 : x.1.valuation (NetLinearMap y g s) * x.1.valuation t ^ n ≤ x.1.valuation t ^ (2 : ℤ) := by
      rw [← map_zpow₀, ← map_mul, netLinearMap_apply, key, map_mul, zpow_two]
      exact mul_le_mul_right hS _
    calc x.1.valuation (NetLinearMap y g s)
        = x.1.valuation (NetLinearMap y g s) * x.1.valuation t ^ n * x.1.valuation t ^ (-n) := by
          rw [mul_assoc, ← zpow_add₀ hvt0]; simp
      _ ≤ x.1.valuation t ^ (2 : ℤ) * x.1.valuation t ^ (-n) := mul_le_mul_left h2 _
      _ = x.1.valuation t ^ (2 - n) := by rw [← zpow_add₀ hvt0]; ring_nf
  obtain ⟨E, hE⟩ := PadicSections.K.exists_isDivOf_of_ne_zero₃ H.1 (netFunction_ne_zero H hG hs0)
  have hm : IsNetMember y g (B0 + W) s (E + (B0 + W)) := by
    unfold IsNetMember; rw [add_sub_cancel_right]; exact hE
  exact ⟨s, hs0, E + (B0 + W), hm, (le_netMember_apply_iff_valuation_le ht 2 hm).2 hf⟩

end G
end PadicSections
