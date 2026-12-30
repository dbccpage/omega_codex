import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.FiniteQuotientData
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.GroupRingAction

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section A

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem divisor_push_push {C : Cv k Ω} (a b : C.F ≃ₐ[Ω] C.F) (D : C.Dv) :
    B.HDiv.push (ka a) (B.HDiv.push (ka b) D) = B.HDiv.push (ka (a * b)) D := by
  have h : B.HPlace.push (ka a) ∘ B.HPlace.push (ka b) = B.HPlace.push (ka (a * b)) :=
    funext fun V => place_push_push a b V
  simp only [B.HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, ← Finsupp.mapDomain_comp, h]

theorem jacobian_action_mul {C₀ : Cv k Ω} {T₀ : ThetaVarietyData k Ω} (i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω C₀.F)) {G : Type} [Group G]
    (ρ : G →* (C₀.F ≃ₐ[Ω] C₀.F)) (u : G → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀)
    (hu : ∀ (x : G) (X X₁ : T₀.M), (i X₁ : C₀.Dv) = B.HDiv.push (ka (ρ x)) (i X : C₀.Dv) →
      u x (ZarhinThetaJacobians.cl T₀ X) = ZarhinThetaJacobians.cl T₀ X₁) (x y : G) (z : ZarhinThetaJacobians.ThetaQuotientGroup T₀) : u (x * y) z = u x (u y z) := by
  obtain ⟨X, rfl⟩ := QuotientAddGroup.mk_surjective z
  have e1 := hu y X _ (degreeZeroDivisorPushHom_spec i (ka (ρ y)) X)
  have e2 := hu x _ _ (degreeZeroDivisorPushHom_spec i (ka (ρ x)) (DegreeZeroDivisorPushHom i (ka (ρ y)) X))
  have e3 := hu (x * y) X (DegreeZeroDivisorPushHom i (ka (ρ x)) (DegreeZeroDivisorPushHom i (ka (ρ y)) X)) (by
    rw [degreeZeroDivisorPushHom_spec, degreeZeroDivisorPushHom_spec, divisor_push_push, map_mul])
  change u (x * y) (ZarhinThetaJacobians.cl T₀ X) = u x (u y (ZarhinThetaJacobians.cl T₀ X))
  rw [e3, e1, e2]

theorem sum_smul_place_push_sub_eq_map_sub {T₀ : ThetaVarietyData k Ω} {C' : Cv k Ω} {G : Type} [Group G] [Fintype G]
    (ρ' : G →* (C'.F ≃ₐ[Ω] C'.F)) (u : G → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀)
    (hum : ∀ x y z, u (x * y) z = u x (u y z)) (ε : G → ℤ) (hε : ∀ g g', ε (g * g') = ε (g' * g))
    (w : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T₀)
    (hw : ∀ g V V', w (B.HPlace.push (ka (ρ' g)) V) - w (B.HPlace.push (ka (ρ' g)) V') = u g (w V - w V'))
    (g : G) (V V' : C'.CurvePlace₂) :
    (∑ x, ε x • u x (w (B.HPlace.push (ka (ρ' g)) V))) - (∑ x, ε x • u x (w (B.HPlace.push (ka (ρ' g)) V'))) =
      u g ((∑ x, ε x • u x (w V)) - (∑ x, ε x • u x (w V'))) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, map_sum]
  simp only [← smul_sub, ← map_sub, hw, map_zsmul, ← hum]
  refine Fintype.sum_equiv (MulAut.conj g⁻¹).toEquiv _ _ (fun x => ?_)
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply, inv_inv]
  have e : ε (g⁻¹ * x * g) = ε x := by
    rw [mul_assoc, hε, mul_inv_cancel_right]
  rw [e, show g * (g⁻¹ * x * g) = x * g by group]

theorem sum_smul_apply_sum_smul_eq_card_smul {T₀ : ThetaVarietyData k Ω} {G : Type} [Group G] [Fintype G] (u : G → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀)
    (hum : ∀ x y z, u (x * y) z = u x (u y z)) (ε : G → ℤ)
    (hc : ∀ g : G, ∑ g' : G, ε g' * ε (g'⁻¹ * g) = Fintype.card G * ε g) (d : ZarhinThetaJacobians.ThetaQuotientGroup T₀) :
    ∑ g, ε g • u g (∑ x, ε x • u x d) = Fintype.card G • ∑ x, ε x • u x d := by
  simp only [map_sum, map_zsmul, ← hum, Finset.smul_sum, smul_smul]
  have : ∀ g : G, ∑ x, (ε g * ε x) • u (g * x) d = ∑ y, (ε g * ε (g⁻¹ * y)) • u y d := fun g =>
    Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun x => by simp)
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [← Finset.sum_smul, hc y, mul_smul, natCast_zsmul]

end A

end PadicSections.G.Mv
