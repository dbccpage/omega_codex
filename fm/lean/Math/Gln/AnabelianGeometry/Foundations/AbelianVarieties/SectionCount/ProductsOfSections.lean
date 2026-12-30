import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SectionCount.IndependentSectionsStatement

noncomputable section

open Classical

namespace PadicSections.G.ThetaSectionProducts

open PadicSections.G.ThetaVarieties PadicSections.G.Statements₅

section

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem sec_mul (hS0a : S0a) (hp : p.Prime) (hUm : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) {q e : ℕ} {f g : T.M → Ω} (hq : 2 ≤ q) (he : 2 ≤ e)
    (hf : f ∈ T.Sec (k0 K k Ω) q 0) (hg : g ∈ T.Sec (k0 K k Ω) e 0) :
    (fun Y => f Y * g Y) ∈ T.Sec (k0 K k Ω) (q + e) 0 := by
  have hcl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hUm).1
  have := (hS0a p K k Ω hp hUm h T hT (k0 K k Ω) hcl).2.1 q e 0 0 f g hq he
    (PadicSections.G.Squeeze₂.thetaVariety_fx_zero T _) (PadicSections.G.Squeeze₂.thetaVariety_fx_zero T _) hf hg
  rw [add_zero] at this
  exact this

theorem sec_pow_mul (hS0a : S0a) (hp : p.Prime) (hUm : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) {q e : ℕ} {f g : T.M → Ω} (hq : 2 ≤ q) (he : 2 ≤ e)
    (hf : f ∈ T.Sec (k0 K k Ω) q 0) (hg : g ∈ T.Sec (k0 K k Ω) e 0) (a : ℕ) :
    (fun Y => f Y ^ a * g Y) ∈ T.Sec (k0 K k Ω) (a * q + e) 0 := by
  induction a with
  | zero => simpa using hg
  | succ a ih =>
    have h1 := sec_mul hS0a hp hUm hT hq (le_trans he (Nat.le_add_left _ _)) hf ih
    have e1 : q + (a * q + e) = (a + 1) * q + e := by ring
    rw [e1] at h1
    convert h1 using 2 with Y
    ring

theorem sec_prod (hS0a : S0a) (hp : p.Prime) (hUm : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) {q e r : ℕ} {φ : Fin r → T.M → Ω} {g : T.M → Ω} (hq : 2 ≤ q) (he : 2 ≤ e)
    (hφ : ∀ i, φ i ∈ T.Sec (k0 K k Ω) q 0) (hg : g ∈ T.Sec (k0 K k Ω) e 0) (α : Fin r → ℕ) :
    ∀ S : Finset (Fin r), (fun Y => (∏ i ∈ S, φ i Y ^ α i) * g Y) ∈
      T.Sec (k0 K k Ω) ((∑ i ∈ S, α i) * q + e) 0 := by
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using hg
  | insert i S hi ih =>
    have h1 := sec_pow_mul hS0a hp hUm hT hq (le_trans he (Nat.le_add_left _ _)) (hφ i) ih (α i)
    have e1 : α i * q + ((∑ j ∈ S, α j) * q + e) = (∑ j ∈ insert i S, α j) * q + e := by
      rw [Finset.sum_insert hi]; ring
    rw [e1] at h1
    convert h1 using 2 with Y
    rw [Finset.prod_insert hi]; ring

end

end PadicSections.G.ThetaSectionProducts
