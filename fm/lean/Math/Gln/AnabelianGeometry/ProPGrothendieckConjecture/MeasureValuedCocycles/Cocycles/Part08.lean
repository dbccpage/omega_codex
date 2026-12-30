import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.GaloisInertia

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField

private theorem w2_abs (he : LocallyConstantContinuousLift) (it : CocycleIntegration) (mi : ScalingInvariantMeasures) {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (χ : G →* ℤ_[p]ˣ) (J : W → Subgroup G) (hA : ArithmeticCharacterCondition χ J) (U : Subgroup G) (hU : IsOpen (U : Set G)) (u : ℤ_[p]ˣ) (hu : ¬ IsOfFinOrder u)
    (hi : ∀ w, ∃ g ∈ U, g ∈ J w ∧ χ g = u) (w₀ : W) (j : ℕ) (m : U → ∀ k, LC p j k → ZMod (p ^ k)) (hm : IsMeasureCocycle₂ (χ.comp U.subtype) m)
    (h0 : ∀ w (x : U), x.1 ∈ J w → χ x = 1 → ∀ k φ, m x k φ = 0) (x : U) (hx : χ x = 1) (k : ℕ) (φ : LC p j k) : m x k φ = 0 := by
  obtain ⟨γ, hγ⟩ : ∃ γ : U, χ γ = u := by
    obtain ⟨g, h1, -, h2⟩ := hi w₀
    exact ⟨⟨g, h1⟩, h2⟩
  have hcj : ∀ a b : U, χ (a * b * a⁻¹ : U) = χ b := fun a b => by simp
  suffices H : ∀ k φ, φ 0 = 0 → m x k φ = 0 by
    have : φ = (φ - LocallyConstant.const _ (φ 0)) + LocallyConstant.const _ (φ 0) := by simp
    rw [congrArg (m x k) this, (hm.1 x).1, hm.2.1, H k (φ - LocallyConstant.const _ (φ 0)) (sub_self (φ 0)), add_zero]
  refine mi p j j (m x) u (hm.1 x) hu fun k φ ψ hφ hψ => ?_
  have e1 : m (γ * x * γ⁻¹) k φ = m x k ψ := by
    have a1 := hm.2.2.2 γ x k φ ψ (fun t => by
      change ψ t = PadicInt.toZModPow k (χ γ : ℤ_[p]) ^ j * φ (fun i => χ γ * t i)
      rw [hγ, hψ])
    have a2 := hm.2.2.2 (γ * x * γ⁻¹) γ k φ φ (fun t => by
      change φ t = PadicInt.toZModPow k (χ (γ * x * γ⁻¹ : U) : ℤ_[p]) ^ j * φ (fun i => χ (γ * x * γ⁻¹ : U) * t i)
      rw [hcj, hx]
      simp)
    rw [inv_mul_cancel_right, a1, add_comm] at a2
    exact (add_right_cancel a2).symm
  rw [← e1]
  obtain ⟨n, Φ, hΦ, h1, h2⟩ := he p j k j φ hφ
  obtain ⟨hun, hκ⟩ := it p U (χ.comp U.subtype) j Φ hΦ
  obtain ⟨κ, hc, hI, hκ⟩ := hκ m hm
  let θ : G →* ZMod (p ^ n) := (PadicInt.toZModPow n).toMonoidHom.comp ((Units.coeHom _).comp χ)
  have hθ : ∀ g, θ g = PadicInt.toZModPow n (χ g : ℤ_[p]) := fun g => rfl
  have hadd : ∀ g h : U, θ g = 1 → κ (g * h) = κ g + κ h := fun g h hg => by
    rw [hκ g h 1 fun t => by rw [one_mul]; exact h2 _ hg t, one_mul]
  have hθc : ∀ a b : U, θ (a * b * a⁻¹ : U) = θ b := fun a b => by rw [hθ, hcj, hθ]
  have hθ1 : ∀ a : G, χ a = 1 → θ a = 1 := fun a h => by simp [hθ, h]
  let V : OpenSubgroup G := ⟨U ⊓ θ.ker, hU.inter (((isLocallyConstant_toZModPow₉ n).comp_continuous (Units.continuous_val.comp hA.1)).isOpen_fiber 1)⟩
  let ι : V → U := fun g => ⟨g.1, g.2.1⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  let δ : V →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun g => ofAdd (κ (γ * ι g * γ⁻¹) - κ (ι g))) fun a b => by
    have : γ * ι (a * b) * γ⁻¹ = (γ * ι a * γ⁻¹) * (γ * ι b * γ⁻¹) := by
      change γ * (ι a * ι b) * γ⁻¹ = _
      group
    have h' : ι (a * b) = ι a * ι b := rfl
    rw [this, h', hadd _ _ ((hθc γ (ι a)).trans a.2.2), hadd (ι a) _ a.2.2, ← ofAdd_add]
    congr 1
    ring
  have hδ := hA.2.2 V δ (continuous_ofAdd.comp (by fun_prop : Continuous fun g => κ (γ * ι g * γ⁻¹) - κ (ι g))) (by
    intro w g hg
    change ofAdd (κ (γ * ι g * γ⁻¹) - κ (ι g)) = ofAdd 0
    congr 1
    obtain ⟨i, hiU, hiJ, hiu⟩ := hi w
    obtain ⟨i, rfl⟩ : ∃ i' : U, i'.1 = i := ⟨⟨i, hiU⟩, rfl⟩
    have hcm : χ (i * ι g * i⁻¹ * (ι g)⁻¹ : U) = 1 := by simp
    have b1 : κ (i * ι g * i⁻¹ * (ι g)⁻¹) = 0 := (hun _ (hm.1 _)).unique (hI _) fun k φ _ => by
      rw [map_zero]
      exact h0 w _ (mul_mem (mul_mem (mul_mem hiJ hg) (inv_mem hiJ)) (inv_mem hg)) hcm k φ
    have b2 := hadd _ (ι g) (hθ1 _ hcm)
    have b3 := hadd (γ * i⁻¹) (i * ι g * i⁻¹) (hθ1 _ (by simp [hγ, hiu]))
    have b4 := hadd (γ * ι g * γ⁻¹) (γ * i⁻¹) ((hθc _ _).trans g.2.2)
    rw [inv_mul_cancel_right, b1] at b2
    rw [show γ * ι g * γ⁻¹ * (γ * i⁻¹) = γ * i⁻¹ * (i * ι g * i⁻¹) by group] at b4
    linear_combination b2 + b3 - b4)
  have h3 : κ (γ * x * γ⁻¹) - κ x = 0 := congrArg toAdd (DFunLike.congr_fun hδ ⟨x.1, x.2, hθ1 _ hx⟩)
  rw [hI _ k φ fun t => (h1 t).symm, hI _ k φ fun t => (h1 t).symm, sub_eq_zero.1 h3]

theorem thW2 : LocallyConstantContinuousLift → CocycleIntegration → CyclotomicArithmeticCondition → OpenSubgroupCocycleLemma → ScalingInvariantMeasures → W2 := by
  intro he it ar ga mi p _ K Ω _ _ _ _ _ U j m hU hm h0 x hx k φ
  obtain ⟨u, hu, hi⟩ := ga p K Ω ⟨U, hU⟩
  obtain ⟨v, hv, hp⟩ := gal_place K p
  obtain ⟨w, hw, rfl⟩ := gal_over K Ω v
  exact w2_abs he it mi _ _ (ar p K Ω) U hU u hu (fun w => hi w.1 w.2.1 w.2.2) ⟨w, hw, by simpa using hp⟩ j m hm
    (fun w => h0 w.1 w.2.1 w.2.2) x hx k φ
end ProPGrothendieck.MeasureValuedCocycles
