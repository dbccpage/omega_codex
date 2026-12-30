import Gln.AbelianVarieties.MumfordTate.ThetaModels.ThetaSectionProperties
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.EntireFunctions.DenseNonvanishing
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaFrames.Defs

open Complex Matrix

namespace MumfordTateTateForms.AH

variable {g : ℕ}

open Abc.ThetaFunction Bridge

theorem thetaChar_eq_expPiI_mul_riemannTheta {Z : Mat ℂ g} (h : Sieg Z) (y v) : hth Z y v =
    expPiI (rc (fs y) ⬝ᵥ (periodPoint Z (sp y) + (2 : ℂ) • v)) *
      riemannTheta Z (v + periodPoint Z (sp y)) := by
  rw [hth, riemannTheta, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [← expPiI_add, expPiI]
  congr 2
  have s : rc (fs y) ⬝ᵥ Z *ᵥ zc l = zc l ⬝ᵥ Z *ᵥ rc (fs y) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, h.1.eq, dotProduct_comm]
  change _ = rc (fs y) ⬝ᵥ (Z *ᵥ rc (fs y) + rc (sn y) + (2 : ℂ) • v) +
    zc l ⬝ᵥ (Z *ᵥ zc l + 2 • (v + (Z *ᵥ rc (fs y) + rc (sn y))))
  simp only [mulVec_add, add_dotProduct, dotProduct_add, two_smul, s]
  ring

theorem thetaChar_characteristic_eq_theta {Z : Mat ℂ g} (h : Sieg Z) (β) : hth Z (ch β) = Bridge.th Z (sp β) := by
  funext v
  rw [thetaChar_eq_expPiI_mul_riemannTheta h, Bridge.th, holomorphicCoordinate, smul_smul, smul_smul, splitVector_characteristic_eq_realCharacteristic]
  norm_num
  left
  rfl

theorem facts2 (g : ℕ) : Facts2 g where
  toFacts := facts g
  serve Z h := by
    obtain ⟨o, ho⟩ := th_nz h 0
    obtain ⟨o, rfl⟩ := splitVector_surjective o
    rw [← thetaChar_characteristic_eq_theta h] at ho
    obtain ⟨t, ht⟩ := exists_rows_det_ne_zero₂ (fun β i => (hth Z (ch o) 0 * pd i (hth Z (ch β)) 0 -
      hth Z (ch β) 0 * pd i (hth Z (ch o)) 0) / hth Z (ch o) 0 ^ 2) fun v hv => by
      refine theta_map_immersion h (z := 0) (c := fderiv ℂ (hth Z (ch o)) 0 v / hth Z (ch o) 0) fun β => ?_
      obtain ⟨β, rfl⟩ := splitVector_surjective β
      have := hv β
      rw [← thetaChar_characteristic_eq_theta h, fderiv_eq_partialDeriv_dotProduct, fderiv_eq_partialDeriv_dotProduct]
      simp only [dotProduct, div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, mul_assoc,
        Finset.sum_sub_distrib, ← Finset.mul_sum, div_eq_zero_iff, pow_eq_zero_iff two_ne_zero,
        ho, or_false] at this ⊢
      rw [eq_div_iff ho]
      linear_combination this
    refine ⟨fun j => j.elim o t, fun j => ?_, ho, ht⟩
    simp only [thetaChar_characteristic_eq_theta h]
    exact fun z => (function_is_analytic h _ z trivial).differentiableAt
  span Z F M h hM M0 hF k := by
    classical
    obtain ⟨G, rfl⟩ := exists_eq_pairFunctionOnSingleVector F
    obtain ⟨c, rfl⟩ := IsPeriodMatrix.exists_eq_sum_levelTranslate h hM M0 (isSection_pairFunctionOnSingleVector_iff.1 hF)
      fun l => by
        obtain ⟨l, rfl⟩ := splitVector_surjective l
        have := k l
        rw [translate_pairFunctionOnSingleVector] at this
        convert pairFunctionOnSingleVector_injective this using 2
        ext i <;> simp [sp, zr, latticeVector]
    let φ : LevelIndex (Fin g) M → Fin (g + g) → ℤ := fun b =>
      Fin.append (fun i => (b.1 i : ℕ)) fun i => (b.2 i : ℕ)
    have e : ∀ b, tr (rr M (φ b)) (thetaConstantWithChar Z) =
        pairFunctionOnSingleVector (levelTranslate 1 (realCharacteristic b) (realTheta Z)) := fun b => by
      rw [theta_eq_pairFunctionOnSingleVector_realTheta h, translate_pairFunctionOnSingleVector]
      congr 2
      ext i <;> simp [sp, rr, φ, realCharacteristic, -Fin.natAdd_eq_addNat]
    refine ⟨Finset.univ.image φ, fun m => ∑ b with φ b = m, c b, ?_⟩
    rw [Finset.sum_image' fun b => c b • tr (rr M (φ b)) (thetaConstantWithChar Z)]
    · funext x
      simp [e, pairFunctionOnSingleVector]
    · intro b _
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]

end MumfordTateTateForms.AH
