import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SectionCount.IndependentMonomials

noncomputable section

open Classical

namespace PadicSections.G.ThetaSectionLowerBound

open PadicSections.G.ThetaVarieties PadicSections.G.Statements₅ PadicSections.G.IndependentSectionsStatement PadicSections.G.ThetaSectionProducts PadicSections.G.MonomialLinearIndependence

theorem low_of : PLowOf := by
  intro hS0a hI p K k Ω _ _ _ _ _ _ _ hp hUm h T hT
  have hcl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hUm).1
  obtain ⟨q, X, φ0, φ, hq, h0, hφ, hX, hind⟩ := hI p K k Ω hp hUm h T hT
  refine ⟨(2 * q * h) ^ h, fun n hn => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (n - 2) / q := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = d * q := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = d / h := ⟨_, rfl⟩
  have hDle : D ≤ n - 2 := by rw [hD, hd]; exact Nat.div_mul_le_self _ _
  have he : 2 ≤ n - D := by omega
  have hne : n = D + (n - D) := by omega
  have hS0 := hS0a p K k Ω hp hUm h T hT (k0 K k Ω) hcl
  obtain ⟨B, hBF, hBs, hBX⟩ := hS0.2.2.2 (n - D) 0 {X} he (PadicSections.G.Squeeze₂.thetaVariety_fx_zero T _)
  have hDn : T.ThetaTranslateProduct B ∈ T.Sec (k0 K k Ω) (n - D) 0 := by
    have := hS0.1 (n - D) B he hBF; rwa [hBs] at this
  have hDX : T.ThetaTranslateProduct B X ≠ 0 := hBX X (Finset.mem_singleton_self X)
  have hSle : ∀ α : Fin h → Fin (t + 1), ∑ i, (α i : ℕ) ≤ d := by
    intro α
    calc ∑ i, (α i : ℕ) ≤ ∑ _i : Fin h, t := Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (α i).2
      _ = h * t := by simp
      _ ≤ d := by rw [ht]; exact Nat.mul_div_le d h
  let f : (Fin h → Fin (t + 1)) → T.M → Ω := fun α Y =>
    φ0 Y ^ (d - ∑ i, (α i : ℕ)) * ((∏ i, φ i Y ^ (α i : ℕ)) * T.ThetaTranslateProduct B Y)
  have hmem : ∀ α, f α ∈ T.Sec (k0 K k Ω) n 0 := by
    intro α
    have h1 := sec_prod hS0a hp hUm hT hq he hφ hDn (fun i => (α i : ℕ)) Finset.univ
    have h2 := sec_pow_mul hS0a hp hUm hT hq (le_trans he (Nat.le_add_left _ _)) h0 h1 (d - ∑ i, (α i : ℕ))
    have e1 : (d - ∑ i, (α i : ℕ)) * q + ((∑ i, (α i : ℕ)) * q + (n - D)) = n := by
      rw [← add_assoc, ← Nat.add_mul, Nat.sub_add_cancel (hSle α), ← hD]; omega
    rw [e1] at h2
    exact h2
  have hc : φ0 X ^ d * T.ThetaTranslateProduct B X ≠ 0 := mul_ne_zero (pow_ne_zero _ hX) hDX
  have hv : LinearIndependent (k0 K k Ω) (fun α => f α X) := by
    have hl := (linearIndependent_monomials_of_algebraicIndependent (R := k0 K k Ω) t hind).map' (LinearMap.mulLeft (k0 K k Ω) (φ0 X ^ d * T.ThetaTranslateProduct B X))
      (LinearMap.ker_eq_bot.2 (mul_right_injective₀ hc))
    have e : (fun α => f α X) = ⇑(LinearMap.mulLeft (k0 K k Ω) (φ0 X ^ d * T.ThetaTranslateProduct B X)) ∘
        (fun α : Fin h → Fin (t + 1) => ∏ i, (φ i X / φ0 X) ^ (α i : ℕ)) := by
      funext α
      simp only [Function.comp_apply, LinearMap.mulLeft_apply, f]
      have hpw : φ0 X ^ d = φ0 X ^ (d - ∑ i, (α i : ℕ)) * φ0 X ^ (∑ i, (α i : ℕ)) := by
        rw [← pow_add, Nat.sub_add_cancel (hSle α)]
      simp only [div_pow]
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hpw]
      field_simp
    rw [e]; exact hl
  have hf : LinearIndependent (k0 K k Ω) f :=
    LinearIndependent.of_comp (LinearMap.proj (R := k0 K k Ω) (φ := fun _ : T.M => Ω) X) hv
  let g : (Fin h → Fin (t + 1)) → Submodule.span (k0 K k Ω) (T.Sec (k0 K k Ω) n 0) :=
    fun α => ⟨f α, Submodule.subset_span (hmem α)⟩
  have hg : LinearIndependent (k0 K k Ω) g :=
    LinearIndependent.of_comp (Submodule.span (k0 K k Ω) (T.Sec (k0 K k Ω) n 0)).subtype hf
  obtain ⟨C, hC⟩ := hT.o13
  have hfin := (hC (k0 K k Ω) n 0 hcl (PadicSections.G.Squeeze₂.thetaVariety_fx_zero T _) hn).1
  have hcard : (t + 1) ^ h ≤ dd T (k0 K k Ω) n := by
    have := hg.fintype_card_le_finrank
    unfold dd
    simpa using this
  by_cases hh : h = 0
  · rw [hh] at hcard ⊢; simpa using hcard
  · have hq0 : 0 < q := by omega
    have hh0 : 0 < h := Nat.pos_of_ne_zero hh
    have a1 : n - 2 < q * (d + 1) := by rw [hd]; exact Nat.lt_mul_div_succ _ hq0
    have a2 : d < h * (t + 1) := by rw [ht]; exact Nat.lt_mul_div_succ _ hh0
    have a3 : q * (d + 1) ≤ q * (h * (t + 1)) := Nat.mul_le_mul_left _ a2
    have a4 : n ≤ 2 * q * h * (t + 1) := by
      have : 2 * q * h * (t + 1) = 2 * (q * (h * (t + 1))) := by ring
      rw [this]; omega
    calc n ^ h ≤ (2 * q * h * (t + 1)) ^ h := Nat.pow_le_pow_left a4 h
      _ = (2 * q * h) ^ h * (t + 1) ^ h := by rw [← mul_pow]
      _ ≤ (2 * q * h) ^ h * dd T (k0 K k Ω) n := Nat.mul_le_mul_left _ hcard

end PadicSections.G.ThetaSectionLowerBound
