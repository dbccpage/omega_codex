import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.Genus.DimensionLowerBound

noncomputable section

namespace PadicSections
namespace H

open B V

variable {E FE : Type} [Field E] [Field FE] [Algebra E FE]

theorem riemann_deg_sub_finrank_bddAbove (hF : IsFunField E FE) (hP : PlacesDiscretePosDegree E FE) (hZ : HasZeroDegreeBound E FE) :
    ∃ γ : ℤ, ∀ A : HDiv E FE,
      HDiv.deg A + 1 - (Module.finrank E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ A) : ℤ) ≤ γ := by
  obtain ⟨x, hx, -⟩ := hF.2.1
  have hx0 : x ≠ 0 := by rintro rfl; exact hx isAlgebraic_zero
  obtain ⟨Dx, hDx⟩ := exists_isDivOf_of_zeroDegreeBound hF hP hZ hx0
  set P := DivisorPosPart₃ (-Dx) with hPdef
  have hP0 : 0 ≤ P := divisorPosPart₃_nonneg _
  have hxP : InL P x := mem_riemannRochSpace_poleDivisor hDx
  have hfin : FiniteDimensional (IntermediateField.adjoin E ({x} : Set FE)) FE :=
    (finrank_adjoin_le_deg_poleDivisor hF hP hZ hx hDx).1
  have hdegP := deg_poleDivisor_eq_finrank hF hP hZ hx hDx
  set n := Module.finrank (IntermediateField.adjoin E ({x} : Set FE)) FE with hn
  have hn1 : 0 < n := Module.finrank_pos
  let bs := Module.finBasis (IntermediateField.adjoin E ({x} : Set FE)) FE
  have hbs : LinearIndependent (IntermediateField.adjoin E ({x} : Set FE)) (bs : Fin n → FE) :=
    bs.linearIndependent
  obtain ⟨C, hC0, hC⟩ := exists_effective_common_pole_bound hF hP hZ (bs : Fin n → FE) (fun i => bs.ne_zero i)
  have hlow : ∀ l : ℕ, ((l : ℤ) + 1) * n - HDiv.deg C ≤
      (Module.finrank E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ (l • P)) : ℤ) := by
    intro l
    have h1 := succ_mul_card_le_finrank hF hP hx hP0 hxP hbs hC l
    rw [Fintype.card_fin] at h1
    have hle : l • P ≤ l • P + C := le_add_of_nonneg_right hC0
    have h2 := (finrank_le_add_deg_sub_deg hP hle (finiteDimensional_riemannRochSpace hF hP _)).2
    rw [CPMove_deg_add] at h2
    have h1' : (((l + 1) * n : ℕ) : ℤ) ≤
        (Module.finrank E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ (l • P + C)) : ℤ) := by exact_mod_cast h1
    push_cast at h1'
    linarith
  refine ⟨1 - n + HDiv.deg C, fun A => ?_⟩
  set A1 := DivisorPosPart₃ A with hyp82
  have hA1 : 0 ≤ A1 := divisorPosPart₃_nonneg A
  have hAA1 : A ≤ A1 := Finsupp.le_def.2 fun V => by simp [A1, divisorPosPart₃_apply]
  have s1 := (finrank_le_add_deg_sub_deg hP hAA1 (finiteDimensional_riemannRochSpace hF hP A)).2
  set l : ℕ := (HDiv.deg C + HDiv.deg A1).toNat with hldef
  have hl : HDiv.deg C + HDiv.deg A1 ≤ l := Int.self_le_toNat _
  have hle2 : l • P - A1 ≤ l • P := sub_le_self _ hA1
  have s2 := (finrank_le_add_deg_sub_deg hP hle2 (finiteDimensional_riemannRochSpace hF hP _)).2
  rw [CPMove_deg_sub] at s2
  have s3 := hlow l
  have hln : ((l : ℤ) + 1) * n = l * n + n := by ring
  have hn1' : (1 : ℤ) ≤ n := by exact_mod_cast hn1
  have hlnl : (l : ℤ) * 1 ≤ l * n := mul_le_mul_of_nonneg_left hn1' (by positivity)
  have hpos : 0 < Module.finrank E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ (l • P - A1)) := by
    have : (0 : ℤ) < (Module.finrank E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ (l • P - A1)) : ℤ) := by linarith
    exact_mod_cast this
  obtain ⟨z, hzL, hz0⟩ : ∃ z ∈ PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ (l • P - A1), z ≠ 0 := by
    rw [← Submodule.ne_bot_iff]
    intro h; rw [h, finrank_bot] at hpos; exact lt_irrefl 0 hpos
  obtain ⟨Dz, hDz⟩ := exists_isDivOf_of_zeroDegreeBound hF hP hZ hz0
  have hu : ∀ V : HPlace E FE, ∃ t : FE, IsUnif V t := fun V => (hP V).1.imp fun _ h => h.1
  have h0 := le_of_InL hu hDz hzL
  set A2 := A1 - Dz with hyp83
  have hA2 : A2 ≤ l • P := Finsupp.le_def.2 fun V => by
    have := Finsupp.le_def.1 h0 V
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_sub,
      Pi.sub_apply] at this
    simp only [A2, Finsupp.coe_sub, Pi.sub_apply]
    linarith
  have s4 := (finrank_le_add_deg_sub_deg hP hA2 (finiteDimensional_riemannRochSpace hF hP _)).2
  have hdA2 : HDiv.deg A2 = HDiv.deg A1 := by
    rw [hyp83, CPMove_deg_sub, deg_principal_eq_zero_of_zeroDegreeBound hF hP hZ hz0 hDz, sub_zero]
  have hzi : InL Dz z⁻¹ := InL_of_le (isDivOf_inv₁₄ hDz) (by simp)
  have hmap : ∀ g ∈ PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ A2, z⁻¹ * g ∈ PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ A1 := by
    intro g hg
    have h5 := CPMove_mul_mem hzi hg
    have e : A2 + Dz = A1 := by rw [hyp83, sub_add_cancel]
    rw [e] at h5
    exact h5
  let φ : PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ A2 →ₗ[E] PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ A1 :=
    { toFun := fun g => ⟨z⁻¹ * g.1, hmap g.1 g.2⟩
      map_add' := fun a b => Subtype.ext (mul_add _ _ _)
      map_smul' := fun c a => Subtype.ext (mul_smul_comm c z⁻¹ a.1) }
  have hφ : Function.Injective φ := by
    intro a b h
    have h' : (φ a).1 = (φ b).1 := by rw [h]
    exact Subtype.ext (mul_left_cancel₀ (inv_ne_zero hz0) h')
  have := finiteDimensional_riemannRochSpace hF hP A1
  have s5 := LinearMap.finrank_le_finrank_of_injective hφ
  have s5' : (Module.finrank E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ A2) : ℤ) ≤
      (Module.finrank E (PadicSections.K.RiemannRochSubspace₂.RiemannRochSpace₃ A1) : ℤ) := by exact_mod_cast s5
  rw [divisor_deg_nsmul₄, hdegP] at s2 s4
  linarith

end H
end PadicSections
