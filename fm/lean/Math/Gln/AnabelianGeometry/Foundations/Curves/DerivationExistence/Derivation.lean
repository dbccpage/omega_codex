import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.FrobeniusEvaluation

noncomputable section

open Classical Polynomial

namespace PadicSections.G
namespace PBasisDerivationConstruction

open PthPowerPolynomialEval

variable {F : Type} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p] {τ : F}
  (hPb : ∀ f : F, ∃! a : Fin p → F, f = ∑ i, a i ^ p * τ ^ (i : ℕ))
include hPb

theorem ev_surj (f : F) : ∃ P : F[X], ev p τ P = f := by
  obtain ⟨a, ha, -⟩ := hPb f
  exact ⟨_, (ev_fin p τ a).trans ha.symm⟩

theorem ev_der_eq {P Q : F[X]} (h : ev p τ P = ev p τ Q) :
    ev p τ (derivative P) = ev p τ (derivative Q) := by
  obtain ⟨S, hS⟩ := dvd_of_ev hPb (P - Q) (by rw [map_sub, h, sub_self])
  have hd : derivative (X ^ p - C τ : F[X]) = 0 := by
    rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero]
    simp [CharP.cast_eq_zero]
  have h2 : derivative (P - Q) = (X ^ p - C τ) * derivative S := by
    rw [hS, derivative_mul, hd, zero_mul, zero_add]
  rw [← sub_eq_zero, ← map_sub, ← derivative_sub, h2, map_mul, ev_M, zero_mul]

def D (f : F) : F := ev p τ (derivative (Classical.choose (ev_surj hPb f)))

theorem D_ev (P : F[X]) : D hPb (ev p τ P) = ev p τ (derivative P) :=
  ev_der_eq hPb (Classical.choose_spec (ev_surj hPb (ev p τ P)))

theorem D_add (f g : F) : D hPb (f + g) = D hPb f + D hPb g := by
  obtain ⟨P, rfl⟩ := ev_surj hPb f
  obtain ⟨Q, rfl⟩ := ev_surj hPb g
  rw [← map_add, D_ev, D_ev, D_ev, derivative_add, map_add]

theorem D_mul (f g : F) : D hPb (f * g) = f * D hPb g + g * D hPb f := by
  obtain ⟨P, rfl⟩ := ev_surj hPb f
  obtain ⟨Q, rfl⟩ := ev_surj hPb g
  rw [← map_mul, D_ev, D_ev, D_ev, derivative_mul, map_add, map_mul, map_mul]
  ring

theorem D_tau : D hPb τ = 1 := by
  have h : ev p τ X = τ := by simp [ev]
  have h2 := D_ev hPb X
  rw [h, derivative_X, map_one] at h2
  exact h2

theorem D_pow (e : F) : D hPb (e ^ p) = 0 := by
  have h : ev p τ (C e) = e ^ p := by simp [ev, frobenius_def]
  rw [← h, D_ev, derivative_C, map_zero]

def der {Ω : Type} [Field Ω] [Algebra Ω F] (hc : ∀ c : Ω, ∃ b : F, algebraMap Ω F c = b ^ p) :
    Derivation Ω F F :=
  Derivation.mk'
    { toFun := D hPb
      map_add' := D_add hPb
      map_smul' := fun c f => by
        obtain ⟨b, hb⟩ := hc c
        simp only [Algebra.smul_def, RingHom.id_apply]
        rw [D_mul, hb, D_pow, mul_zero, add_zero] }
    (fun a b => by rw [LinearMap.coe_mk, AddHom.coe_mk, D_mul, smul_eq_mul, smul_eq_mul])

theorem der_apply {Ω : Type} [Field Ω] [Algebra Ω F] (hc : ∀ c : Ω, ∃ b : F, algebraMap Ω F c = b ^ p)
    (f : F) : der hPb hc f = D hPb f := rfl

theorem der_tau {Ω : Type} [Field Ω] [Algebra Ω F] (hc : ∀ c : Ω, ∃ b : F, algebraMap Ω F c = b ^ p) :
    der hPb hc τ = 1 := D_tau hPb

end PBasisDerivationConstruction
end PadicSections.G
