import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.ResidueFieldAction
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

set_option maxHeartbeats 800000 in
theorem commutator_eq_g_mul_unit (hN1 : N1) (hW2 : W2) {l f : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ : Type} [NormedCommRing R] [Field Ω]
    [Field κ] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} (E : El P b a ε) (α β γ0 i' : Au l) (m₂ m₃ : ℕ)
    (w₂ w₃ gE : (Module.End ℚ_[l] E.toSv.Z)ˣ) (hγ0 : ∀ z, ‖γ0 z‖ = ‖z‖) (hi'n : ∀ z, ‖i' z‖ = ‖z‖)
    (hα : IsInverseFrobeniusPowerLift k α m₂) (hβ : IsInverseFrobeniusPowerLift k β m₃) (hgrp : i' * γ0 * β * α = α * β)
    (hL₂ : E.C.LiftsCoefficientMap E.C (fun c => α c ^ l ^ m₂) ρ w₂.1.toAddMonoidHom) (hL₃ : E.C.LiftsCoefficientMap E.C (fun c => β c ^ l ^ m₃) ρ w₃.1.toAddMonoidHom)
    (hL0 : E.C.LiftsCoefficientMap E.C ⇑γ0 ρ gE.1.toAddMonoidHom) (hLi : E.C.LiftsCoefficientMap E.C ⇑i' ρ (E.V.g i').toAddMonoidHom) :
    (w₂ * w₃ * w₂⁻¹ * w₃⁻¹).1 = E.V.g i' * gE.1 := by
  have key : ∀ (Z : Type) [AddCommMonoid Z] [Module ℚ_[l] Z] (w₂ w₃ gE : (Module.End ℚ_[l] Z)ˣ) (g : Module.End ℚ_[l] Z),
      w₂.1.toAddMonoidHom.comp w₃.1.toAddMonoidHom =
        g.toAddMonoidHom.comp (gE.1.toAddMonoidHom.comp (w₃.1.toAddMonoidHom.comp w₂.1.toAddMonoidHom)) →
      (w₂ * w₃ * w₂⁻¹ * w₃⁻¹).1 = g * gE.1 := by
    intro Z _ _ w₂ w₃ gE g hAB
    have hx : ∀ x, w₂.1 (w₃.1 x) = g (gE.1 (w₃.1 (w₂.1 x))) := fun x => DFunLike.congr_fun hAB x
    have hW : (w₂ * w₃).1 = g * gE.1 * (w₃ * w₂).1 := LinearMap.ext hx
    have e : w₂ * w₃ * w₂⁻¹ * w₃⁻¹ = (w₂ * w₃) * (w₃ * w₂)⁻¹ := by group
    rw [e, Units.val_mul, hW, mul_assoc (g * gE.1), Units.mul_inv, mul_one]
  have hl0 : (0 : ℝ) < (l : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (Fact.out : l.Prime).pos)
  have hρ0 : 0 < ρ := lt_of_lt_of_le hl0 P.ul.2.2.1
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hlρ : ‖(l : ℂ_[l])‖ ≤ ρ := by rw [norm_prime_padicComplex₂]; exact P.ul.2.2.1
  have hl1 : ‖(l : ℂ_[l])‖ < 1 := lt_of_le_of_lt hlρ hρ1
  have hαi : ∀ z, ‖α z‖ = ‖z‖ := hα.1
  have hβi : ∀ z, ‖β z‖ = ‖z‖ := hβ.1
  have hβα : ∀ z, ‖(β * α) z‖ = ‖z‖ := fun z => by
    show ‖β (α z)‖ = ‖z‖; rw [hβi, hαi]
  have hγβα : ∀ z, ‖(γ0 * β * α) z‖ = ‖z‖ := fun z => by
    show ‖γ0 ((β * α) z)‖ = ‖z‖; rw [hγ0, hβα]
  have hαβ : ∀ z, ‖(α * β) z‖ = ‖z‖ := fun z => by
    show ‖α (β z)‖ = ‖z‖; rw [hαi, hβi]
  have hA0 := lifts_comp₂ hN1 E.C E.C E.C (fun c => β c ^ l ^ m₃) (fun c => α c ^ l ^ m₂) hρ0 hρ1
    (nearHom_isometry_pow β hβi m₃ hρ0.le hlρ) (nearHom_isometry_pow α hαi m₂ hρ0.le hlρ) _ _ hL₃ hL₂
  have hA := lifts_congr_of_close E.C E.C _ (fun c => (α * β) c ^ l ^ (m₂ + m₃)) (fun c _ => by
      have e : ((fun c => α c ^ l ^ m₂) ∘ (fun c => β c ^ l ^ m₃)) c = (α * β) c ^ l ^ (m₂ + m₃) := by
        show α (β c ^ l ^ m₃) ^ l ^ m₂ = α (β c) ^ l ^ (m₂ + m₃)
        rw [map_pow, ← pow_mul, pow_add, mul_comm]
      rw [e, sub_self, norm_zero]; exact hρ0.le) _ hA0
  have hB1 := lifts_comp₂ hN1 E.C E.C E.C (fun c => α c ^ l ^ m₂) (fun c => β c ^ l ^ m₃) hρ0 hρ1
    (nearHom_isometry_pow α hαi m₂ hρ0.le hlρ) (nearHom_isometry_pow β hβi m₃ hρ0.le hlρ) _ _ hL₂ hL₃
  have hB1' := lifts_congr_of_close E.C E.C _ (fun c => (β * α) c ^ l ^ (m₂ + m₃)) (fun c _ => by
      have e : ((fun c => β c ^ l ^ m₃) ∘ (fun c => α c ^ l ^ m₂)) c = (β * α) c ^ l ^ (m₂ + m₃) := by
        show β (α c ^ l ^ m₂) ^ l ^ m₃ = β (α c) ^ l ^ (m₂ + m₃)
        rw [map_pow, ← pow_mul, pow_add]
      rw [e, sub_self, norm_zero]; exact hρ0.le) _ hB1
  have hB2 := lifts_comp₂ hN1 E.C E.C E.C (fun c => (β * α) c ^ l ^ (m₂ + m₃)) ⇑γ0 hρ0 hρ1
    (nearHom_isometry_pow (β * α) hβα (m₂ + m₃) hρ0.le hlρ) (nearHom_of_isometry γ0 hγ0 hρ0.le) _ _ hB1' hL0
  have hB2' := lifts_congr_of_close E.C E.C _ (fun c => (γ0 * β * α) c ^ l ^ (m₂ + m₃)) (fun c _ => by
      have e : (⇑γ0 ∘ (fun c => (β * α) c ^ l ^ (m₂ + m₃))) c = (γ0 * β * α) c ^ l ^ (m₂ + m₃) := by
        show γ0 ((β * α) c ^ l ^ (m₂ + m₃)) = γ0 ((β * α) c) ^ l ^ (m₂ + m₃)
        rw [map_pow]
      rw [e, sub_self, norm_zero]; exact hρ0.le) _ hB2
  have hB3 := lifts_comp₂ hN1 E.C E.C E.C (fun c => (γ0 * β * α) c ^ l ^ (m₂ + m₃)) ⇑i' hρ0 hρ1
    (nearHom_isometry_pow (γ0 * β * α) hγβα (m₂ + m₃) hρ0.le hlρ) (nearHom_of_isometry i' hi'n hρ0.le) _ _ hB2' hLi
  have hB := lifts_congr_of_close E.C E.C _ (fun c => (α * β) c ^ l ^ (m₂ + m₃)) (fun c _ => by
      have e : (⇑i' ∘ (fun c => (γ0 * β * α) c ^ l ^ (m₂ + m₃))) c = (α * β) c ^ l ^ (m₂ + m₃) := by
        show i' ((γ0 * β * α) c ^ l ^ (m₂ + m₃)) = (α * β) c ^ l ^ (m₂ + m₃)
        rw [map_pow]
        have := congrArg (fun x : Au l => x c) hgrp
        exact congrArg (· ^ l ^ (m₂ + m₃)) this
      rw [e, sub_self, norm_zero]; exact hρ0.le) _ hB3
  have hNt := nearHom_isometry_pow (α * β) hαβ (m₂ + m₃) hρ0.le hlρ
  have hcoef : ∀ c : IntegerSubring₃ k, ‖c‖ ≤ 1 → ‖(fun c => (α * β) c ^ l ^ (m₂ + m₃)) (E.C.ι c) - E.C.ι c‖ ≤ ρ := by
    intro c _
    have hι : E.C.ι c = c.1 := by rw [E.V.md.1]; rfl
    rw [hι]
    obtain ⟨hck, hcn⟩ := Ob_mem_and_norm_le_one c
    have hk : (α * β) c.1 ^ l ^ (m₂ + m₃) - c.1 ∈ k.1 :=
      sub_mem (pow_mem ((mul_apply_mem_iff hα.2.1 hβ.2.1 c.1).2 hck) _) hck
    exact (P.cs ⟨_, hk⟩).2.2.2.1 (norm_mul_apply_pow_sub_lt_one hα hβ c.1 hcn)
  have hU := hW2 l 0 (IntegerSubring₃ k) ℂ_[l] E.K ℂ_[l] E.K E.D E.C E.C _ ρ (Fact.out) hl1 hl1 hρ0 hρ1 hNt hcoef
  refine Exists.elim hU (fun ψ hψ => ?_)
  have huniq := hψ.2
  have hAB := (huniq _ hA).trans (huniq _ hB).symm
  exact key E.toSv.Z w₂ w₃ gE (E.V.g i') hAB

end PadicSections.G.LocalCurveModels
