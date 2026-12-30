import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EigenSectionExistence.Statements
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.SymmetricSections

noncomputable section

open Classical

namespace PadicSections.G.Assembly₃

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.EigenSymmetricSections

theorem f1_of_parts (hC0 : C0) (hS0c : S0c) (hE : EigenSectionWithThetaNormalForm) (hS : EigenSectionSymmetricAfterTranslation) : F1 := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT l m W hl hlp hm hW
  obtain ⟨f₀, r, N, ζ, d, q, hf₀S, hf₀0, hf₀W, hpN, hζ, hqd, hd, hrep⟩ :=
    hE p K k Ω hp hU h T hT l m W hl hlp hm hW
  obtain ⟨β, hβF, hβT, hsim⟩ := hS p K k Ω hp hU h T hT l m W hl hlp hm hW f₀ hf₀S hf₀0 hf₀W
  have hL : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (hC0 p K k Ω hp hU).1
  have hν : 2 ≤ l ^ (2 * m) := le_trans hl.two_le (Nat.le_self_pow (by omega) l)
  have hF0 : T.IsFixedOverSubfield (k0 K k Ω) 0 := fun σ _ => smul_zero σ
  refine ⟨β, fun X => f₀ (X + β), ⟨hβF, hβT, ?_, ?_, ?_, hsim⟩, ?_⟩
  · have := ((hS0c p K k Ω hp hU h T hT _ hL).1 (l ^ (2 * m)) 0 β f₀ hν hF0 hβF hf₀S).1
    simpa using this
  · intro h0
    apply hf₀0
    funext X
    have := congrFun h0 (X - β)
    simpa using this
  · intro w hw
    obtain ⟨a, ha⟩ := hf₀W w hw
    have hwΛ : l ^ (2 * m) • w ∈ T.Λ := ((hW.1 w).1 hw).1
    refine ⟨a * T.χx (l ^ (2 * m) • w) β, ?_⟩
    funext X
    have h1 := congrFun ha (X + β)
    simp only [ThetaVarietyData.Tr, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    rw [div_eq_iff (χx_ne T _ _)] at h1 ⊢
    rw [add_right_comm, h1, χx_add_right T hwΛ]
    ring
  · intro X q0 hq0
    refine ⟨r, fun i => l ^ m • (X + β) + d i,
      fun i => q0 ^ ((l ^ m) ^ 2) * q i * T.χx (l ^ m • d i) (X + β) / ζ i, ?_, ?_⟩
    · intro i
      exact isNormalisingRoot_div_rootOfUnity hT hp (PadicSections.G.CharacterMembership.isNormalisingRoot_smul_add hT hp (l ^ m) (X + β) (d i) q0 (q i) hq0 (hqd i) (hd i))
        hpN (hζ i)
    · simp only
      rw [hrep, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (l ^ m) ^ 2 = l ^ (2 * m) by rw [← pow_mul, mul_comm], div_div_eq_mul_div, div_div]
      ring

end PadicSections.G.Assembly₃
