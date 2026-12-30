import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierGenerators.Regularity
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.TelescopedPower

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem specialGeneratorInLevelSpan_of_pp_n0a (hPp : MultiplicationByIntegerProperty) (h0 : N0a) : SpecialGeneratorInLevelSpan := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ S U hS hGd h8 n hn L Ψ hΨ
  obtain ⟨hCl, hG2, a, D, e₁, e₂, c₁, c₂, B, t, hgen, hFa, hFB, hk₁, hk₂, hFL, htU, htL, hsum, hform⟩ := hΨ
  obtain ⟨e₁', e₂', hk₁', hk₂', hFL'⟩ := telescopedSectionsRational_holds p K k Ω hp hU h T hT C₁ C₂ S U hS hGd L hCl hG2 a D
    e₁ e₂ c₁ c₂ hgen hFa hk₁ hk₂ hFL
  have hgen' : T.Gen h (k0 K k Ω) (p • a) := PadicSections.G.DegreeGenericProof.degreeGenericPoint_of hPp p K k Ω hp hU h T hT a hgen
  have hpn : 1 ≤ p * n := Nat.mul_pos hp.pos hn
  have hG : S.IsGenericFamilyDatum h (k0 K k Ω) U (p * n) L Ψ := by
    refine ⟨hCl, hG2, p • a, p • D, e₁', e₂', fun V y => c₁ V y ^ p, fun V y => c₂ V y ^ p,
      fun j => B (finProdFinEquiv.symm j).2, t, hgen', fixedPoint_nsmul T L a p hFa,
      fun j => hFB _, hk₁', hk₂', hFL', htU, htL, ?_, ?_⟩
    · rw [sum_finProdFinEquiv_snd, hsum, smul_sub, smul_smul, smul_comm p S.m a]
    · intro x y₁ y₂ h₁ h₂ h₁₂
      rw [hform x y₁ y₂ h₁ h₂ h₁₂]
      have hD : T.ThetaTranslateProduct (fun j : Fin (p * n) => B (finProdFinEquiv.symm j).2) (S.rep x) =
          T.ThetaTranslateProduct B (S.rep x) ^ p := prod_finProdFinEquiv_snd p n (fun j => T.ϑ (S.rep x + B j))
      show _ = S.ev t / (((c₁ S.P₁ y₁ ^ p : Ωˣ) : Ω) * ((c₂ S.P₂ y₂ ^ p : Ωˣ) : Ω)) *
        T.ThetaTranslateProduct (fun j : Fin (p * n) => B (finProdFinEquiv.symm j).2) (S.rep x) / T.ϑ (S.rep x + S.b₀) ^ (p * n)
      rw [hD, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, pow_mul', div_pow, mul_pow, mul_pow]
      ring
  exact (h0 p K k Ω hp hU h T hT C₁ C₂ S U hS hGd (p * n) hpn).1.2 L Ψ hG

end PadicSections.G.Mv
