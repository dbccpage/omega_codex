import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.NearIdentityAutomorphisms.Bound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Main

noncomputable section

namespace AbsoluteGrothendieck.W80.NearIdentityAutomorphisms

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.L0

theorem smallMoveExtendsNearIdentity_holds (p : ℕ) [Fact p.Prime] : SmallMoveExtendsNearIdentity p := by
  intro n ε hε
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hc : 0 < (p : ℝ) ^ (-(3 * (n : ℝ))) := Real.rpow_pos_of_pos hp0 _
  have hδ : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  refine ⟨min ε (1 / 2) * ((p : ℝ) ^ (-(3 * (n : ℝ)))) ^ 2, by positivity, ?_⟩
  intro g G L x0 F hL hn j0 t htL ht
  obtain ⟨x, F1, hG, hdeg, hb⟩ := AbsoluteGrothendieck.GaussFieldAbelConverse.KummerKrasner.exists_genOver_le_norm_derivative_eval AbsoluteGrothendieck.GaussFieldAbelConverse.integralGeneratorDifferentBound_holds (G.ext hL)
  have hG' : GaussFieldAbelConverse.GenOver G.FF L x F1 := hG
  have hdeg' : F1.natDegree = F.natDegree := hdeg
  have hde : (p : ℝ) ^ (-(3 * (n : ℝ))) ≤ ‖(G.ext hG').de‖ := by
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hp1 ?_) hb
    have : (F1.natDegree : ℝ) ≤ n := by rw [hdeg']; exact_mod_cast hn
    linarith
  have hle : min ε (1 / 2) * ((p : ℝ) ^ (-(3 * (n : ℝ)))) ^ 2 ≤
      min ε (1 / 2) * ‖(G.ext hG').de‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hde 2) hδ.le
  obtain ⟨ph, h1, h2, h3⟩ := exists_near_identity_automorphism (G.ext hG') (fun j : Fin g => if j = j0 then t else G.θ j)
    hδ.le (min_le_right _ _) (fun j : Fin g => by
      change ‖(if j = j0 then t else G.θ j) - G.θ j‖ ≤ _
      split_ifs with h
      · rw [h]; exact ht.trans hle
      · rw [sub_self, norm_zero]; positivity)
    (fun j : Fin g => by
      change (if j = j0 then t else G.θ j) ∈ L
      split_ifs with h
      · exact htL
      · exact mem_FF_of_mem_FF0 (G.ext hG') _
          (mem_FF0_of_mem_gaussRationalFunctionField (G.ext hG') _ (gaussVariable_mem_gaussRationalFunctionField (G.ext hG') j)))
  exact ⟨ph, fun f => (h1 f).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)),
    h2, h3⟩

end AbsoluteGrothendieck.W80.NearIdentityAutomorphisms
