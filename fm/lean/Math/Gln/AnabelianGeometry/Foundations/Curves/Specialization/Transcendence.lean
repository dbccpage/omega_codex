import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisor
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.ProductInverse
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.DivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisorDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace RiemannRochSpaceProducts₂

open B UltralimitFunctionField

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem inRiemannRoch_mul {D E : HDiv K F} {a b : F} (ha : InL D a) (hb : InL E b) :
    InL (D + E) (a * b) := by
  intro V t ht
  have h0 : V.1.valuation t ≠ 0 := B.Voc_unif_ne_zero V ht
  rw [map_mul, Finsupp.add_apply, neg_add, zpow_add₀ h0]
  exact mul_le_mul' (ha V t ht) (hb V t ht)

theorem inRiemannRoch_zero_one : InL (0 : HDiv K F) 1 := by
  intro V t ht
  simp

theorem inL_pow {D : HDiv K F} {a : F} (ha : InL D a) (n : ℕ) : InL (n • D) (a ^ n) := by
  induction n with
  | zero => simpa using (inRiemannRoch_zero_one (K := K) (F := F))
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact inRiemannRoch_mul ih ha

theorem inRiemannRoch_of_le {D E : HDiv K F} {a : F} (ha : InL D a) (h : ∀ V, D V ≤ E V) : InL E a := by
  intro V t ht
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)
  exact (ha V t ht).trans ((zpow_right_strictAnti₀ h0 ht.1).antitone (neg_le_neg (h V)))

theorem pole {g : ℤ} (hK : IsAlgClosed K) (hF : IsFunField K F) (hG : IsGenus K F g)
    {f : F} {N : ℕ} (hf : functionDegree₂ K F f ≤ N) :
    ∃ E : HDiv K F, (∀ V, 0 ≤ E V) ∧ E.deg ≤ (N : ℤ) ∧ InL E f := by
  have := hK
  obtain ⟨-, hunif, hdiv, hL0, -, hdeg, -⟩ := PadicSections.V.CBaseT_base K F hF
  by_cases halg : IsAlgebraic K f
  · obtain ⟨c, rfl⟩ := hF.2.2 f halg
    refine ⟨0, fun V => le_refl _, by simp [HDiv.deg], ?_⟩
    intro V t ht
    simpa using (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  · have hf0 : f ≠ 0 := fun h => halg (h ▸ isAlgebraic_zero)
    obtain ⟨D, hD⟩ := hdiv f hf0
    have hp : ∀ W, (poleDiv D) W = max 0 (-(D W)) := fun W => by simp [poleDiv]
    refine ⟨poleDiv D, fun W => by rw [hp]; exact le_max_left _ _, ?_, ?_⟩
    · obtain ⟨V, hV⟩ := exists_pole_of_not_isAlgebraic hL0 halg
      obtain ⟨t, ht⟩ := hunif V
      have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)
      have hDV : D V < 0 := by
        by_contra hc
        push Not at hc
        rw [hD V t ht] at hV
        have h2 : V.1.valuation t ^ D V ≤ V.1.valuation t ^ (0 : ℤ) :=
          (zpow_right_strictAnti₀ h0 ht.1).antitone hc
        rw [zpow_zero] at h2
        exact absurd hV (not_lt.2 h2)
      have h1 : 1 ≤ (poleDiv D).deg := by
        have h3 := divisor_deg_mono (D1 := Finsupp.single V 1) (D2 := poleDiv D) (fun W => by
          rw [hp]
          by_cases hW : W = V
          · subst hW
            rw [Finsupp.single_eq_same]
            exact le_max_of_le_right (by omega)
          · classical
            rw [Finsupp.single_apply, if_neg (Ne.symm hW)]
            exact le_max_left _ _)
        rw [divisor_deg_single₇, hdeg V] at h3
        simpa using h3
      have e := fdeg_eq_deg_poleDivisor (K := K) (F := F) g hK hF hG f (poleDiv D) hf0 ⟨D, hD, rfl⟩ h1
      unfold functionDegree₂ at hf
      omega
    · intro V t ht
      have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)
      rw [hD V t ht]
      refine (zpow_right_strictAnti₀ h0 ht.1).antitone ?_
      rw [hp]
      exact neg_le.2 (le_max_right 0 (-(D V)))

theorem transc (hF : IsFunField K F) {t : F} (ht : 1 ≤ functionDegree₂ K F t) : Transcendental K t := by
  intro h
  have := functionDegree_eq_zero_of_isAlgebraic₂ hF h
  omega

end RiemannRochSpaceProducts₂
end G
end PadicSections
