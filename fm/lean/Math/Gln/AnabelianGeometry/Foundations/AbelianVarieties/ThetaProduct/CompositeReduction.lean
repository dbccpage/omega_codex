import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.PlaceExtension.CompositeSpecialization
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace SpecializationChain

open SpecializationComposition

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
variable {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h : ℕ}

theorem exists_m (hp : p.Prime) : ∃ m ∈ ({2, 3} : Finset ℕ), ¬ p ∣ m ∧ 2 ≤ m := by
  by_cases h2 : p = 2
  · subst h2
    exact ⟨3, by simp, by decide, by norm_num⟩
  · refine ⟨2, by simp, fun hd => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd), le_rfl⟩

theorem chain3 (hPs : ThetaFunctionFourthStatement) (hS0a : S0a) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (sa sb sc : Sp Ω) (ha : sa.IsSpecializationOver (k0 K k Ω)) (hb : sb.IsSpecializationOver (k0 K k Ω)) (hc : sc.IsSpecializationOver (k0 K k Ω)) (P0 : T.M) :
    T.red (comp (comp sa sb) sc) P0 - T.red sc (T.red sb (T.red sa P0)) ∈ T.Λ := by
  obtain ⟨m, hm, hpm, hm2⟩ := exists_m hp
  obtain ⟨N, ψ, hψ, -, hinj⟩ := hPs p K k Ω hp hU h T hT m hm hpm
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  set P1 := T.red sa P0
  set P2 := T.red sb P1
  set P3 := T.red sc P2
  set s := comp (comp sa sb) sc
  set Q := T.red s P0
  have hs : s.IsSpecializationOver (k0 K k Ω) := specializationOver_comp (specializationOver_comp ha hb) hc
  obtain ⟨-, -, -, c4⟩ := hS0a p K k Ω hp hU h T hT (k0 K k Ω) hk0
  have h0 : T.IsFixedOverSubfield (k0 K k Ω) 0 := fun σ _ => smul_zero σ
  have hm2' : 2 ≤ m ^ 2 := le_trans hm2 (Nat.le_self_pow (by norm_num) m)
  obtain ⟨B, hBf, hBs, hBnz⟩ := c4 (m ^ 2) 0 {P1, P2, P3, Q} hm2' h0
  have d1 : T.ThetaTranslateProduct B P1 ≠ 0 := hBnz P1 (by simp)
  have d2 : T.ThetaTranslateProduct B P2 ≠ 0 := hBnz P2 (by simp)
  have d3 : T.ThetaTranslateProduct B P3 ≠ 0 := hBnz P3 (by simp)
  have dQ : T.ThetaTranslateProduct B Q ≠ 0 := hBnz Q (by simp)
  have key : ∀ j, ψ j Q = (T.ThetaTranslateProduct B Q / T.ThetaTranslateProduct B P3) * ψ j P3 := by
    intro j
    have hR := (hψ j B hBf hBs).2
    have t1 := hR sa P0 ha d1
    have t2 := hR sb P1 hb d2
    have t3 := hR sc P2 hc d3
    have tQ := hR s P0 hs dQ
    have e := to_unique s tQ (to_comp (to_comp t1 t2) t3)
    change ψ j Q / T.ThetaTranslateProduct B Q = ψ j P3 / T.ThetaTranslateProduct B P3 at e
    rw [div_eq_div_iff dQ d3] at e
    rw [div_mul_eq_mul_div, eq_div_iff d3]
    linear_combination e
  exact hinj P3 Q _ key

end SpecializationChain

end PadicSections.G.ThetaVarieties
