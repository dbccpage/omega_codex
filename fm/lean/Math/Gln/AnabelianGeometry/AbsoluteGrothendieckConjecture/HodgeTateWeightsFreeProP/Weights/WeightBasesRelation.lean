import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.TateVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.InertiaAction

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime] {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F]
  [TopologicalSpace F] (ρ : H0 →* MulAut F) (V : Subgroup F) (ψ : V →* ℂ_[p]ˣ)

theorem twisted_difference_eq_mul_smul_char_sub_one (σ : H0) (hkeep : ∀ u : F, ρ σ u ∈ V ↔ u ∈ V)
    (hchar : ∀ v : V, ∀ h : ρ σ (v : F) ∈ V,
      (ψ ⟨ρ σ (v : F), h⟩ : ℂ_[p]) = (σ : padicInertiaSubgroup p) • (ψ v : ℂ_[p]))
    (φ : V → ℂ_[p]) (hφ : φ ∈ crossedHomSubmodule p V ψ) (k : ℤ)
    (hB : twistedEquivarianceDefect p ρ V σ k φ ∈ coboundarySubmodule p V ψ) :
    ∃ c : ℂ_[p], ∀ v : V, ∀ h : ρ σ (v : F) ∈ V,
      φ ⟨ρ σ (v : F), h⟩ - cyclotomicCharPow p (σ : padicInertiaSubgroup p) k * ((σ : padicInertiaSubgroup p) • φ v) =
        c * ((σ : padicInertiaSubgroup p) • (ψ v : ℂ_[p]) - 1) := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hB
  set t : V → ℂ_[p] := fun v => φ ⟨ρ σ (v : F), (hkeep _).2 v.2⟩ -
    cyclotomicCharPow p (σ : padicInertiaSubgroup p) k * ((σ : padicInertiaSubgroup p) • φ v) with htdef
  have ht : ∀ v, t v = c * ((ψ v : ℂ_[p]) - 1) := by
    intro v
    have := congrFun hc v
    simp only [Pi.smul_apply, smul_eq_mul, twistedEquivarianceDefect, dif_pos ((hkeep _).2 v.2)] at this
    rw [htdef]
    exact this.symm
  have hcr : ∀ v w : V, t (v * w) = t v + (σ : padicInertiaSubgroup p) • (ψ v : ℂ_[p]) * t w := by
    intro v w
    have hm : (⟨ρ σ ((v * w : V) : F), (hkeep _).2 (v * w).2⟩ : V) =
        ⟨ρ σ (v : F), (hkeep _).2 v.2⟩ * ⟨ρ σ (w : F), (hkeep _).2 w.2⟩ :=
      Subtype.ext (by simp [map_mul])
    simp only [htdef, hm, hφ.2, hchar, inertia_smul_add, padicInertia_smul_mul]
    ring
  by_cases hall : ∀ w : V, (ψ w : ℂ_[p]) = 1
  · refine ⟨0, fun v h => ?_⟩
    have := ht v
    rw [hall v, sub_self, mul_zero] at this
    rw [zero_mul]
    exact this
  · push Not at hall
    obtain ⟨w0, hw0⟩ := hall
    refine ⟨c, fun v h => ?_⟩
    have e1 := hcr v w0
    rw [ht, ht, ht, map_mul, Units.val_mul] at e1
    have e2 : (c * (ψ v : ℂ_[p])) * ((ψ w0 : ℂ_[p]) - 1) =
        (c * ((σ : padicInertiaSubgroup p) • (ψ v : ℂ_[p]))) * ((ψ w0 : ℂ_[p]) - 1) := by
      linear_combination e1
    have e3 := mul_right_cancel₀ (sub_ne_zero.2 hw0) e2
    have := ht v
    rw [htdef] at this
    simp only at this
    rw [this]
    linear_combination e3

theorem weight_basis_coeff_relation (σ : H0) (hkeep : ∀ u : F, ρ σ u ∈ V ↔ u ∈ V)
    (hchar : ∀ v : V, ∀ h : ρ σ (v : F) ∈ V,
      (ψ ⟨ρ σ (v : F), h⟩ : ℂ_[p]) = (σ : padicInertiaSubgroup p) • (ψ v : ℂ_[p]))
    {d : ℕ} (x : Fin d → V → ℂ_[p])
    (hind : ∀ c : Fin d → ℂ_[p], (∑ i, c i • x i) ∈ coboundarySubmodule p V ψ → c = 0)
    (k : Fin d → ℤ) (c : Fin d → ℂ_[p])
    (hxc : ∀ l, ∀ v : V, ∀ h : ρ σ (v : F) ∈ V,
      x l ⟨ρ σ (v : F), h⟩ - cyclotomicCharPow p (σ : padicInertiaSubgroup p) (k l) * ((σ : padicInertiaSubgroup p) • x l v) =
        c l * ((σ : padicInertiaSubgroup p) • (ψ v : ℂ_[p]) - 1))
    (y : V → ℂ_[p]) (k' : ℤ) (c' : ℂ_[p])
    (hyc : ∀ v : V, ∀ h : ρ σ (v : F) ∈ V,
      y ⟨ρ σ (v : F), h⟩ - cyclotomicCharPow p (σ : padicInertiaSubgroup p) k' * ((σ : padicInertiaSubgroup p) • y v) =
        c' * ((σ : padicInertiaSubgroup p) • (ψ v : ℂ_[p]) - 1))
    (C : Fin d → ℂ_[p]) (b : ℂ_[p])
    (hyC : y - ∑ l, C l • x l = b • fun v => (ψ v : ℂ_[p]) - 1) :
    ∀ l, cyclotomicCharPow p (σ : padicInertiaSubgroup p) (k l) * C l =
      cyclotomicCharPow p (σ : padicInertiaSubgroup p) k' * ((σ : padicInertiaSubgroup p) • C l) := by
  set s : padicInertiaSubgroup p := (σ : padicInertiaSubgroup p) with hs
  set χ' := cyclotomicCharPow p s k' with hχ'
  set A : Fin d → ℂ_[p] := fun l => cyclotomicCharPow p s (k l) * C l - χ' * (s • C l) with hA
  set β : ℂ_[p] := χ' * (s • b) + c' - (∑ l, C l * c l) - b with hβ
  have key : ∀ v : V, (∑ l, A l * (s • x l v)) = β * (s • (ψ v : ℂ_[p]) - 1) := by
    intro v
    set w : V := ⟨ρ σ (v : F), (hkeep _).2 v.2⟩ with hw
    set X := s • (ψ v : ℂ_[p]) - 1 with hX
    have hxw : ∀ l, x l w = cyclotomicCharPow p s (k l) * (s • x l v) + c l * X := fun l => by
      have := hxc l v ((hkeep _).2 v.2)
      change x l w - _ = c l * X at this
      linear_combination this
    have h1 : (∑ l, C l * x l w) =
        (∑ l, C l * (cyclotomicCharPow p s (k l) * (s • x l v))) + (∑ l, C l * c l) * X := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by rw [hxw]; ring
    have h2 : (∑ l, A l * (s • x l v)) =
        (∑ l, C l * (cyclotomicCharPow p s (k l) * (s • x l v))) -
          χ' * ∑ l, (s • C l) * (s • x l v) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by rw [hA]; ring
    have h3 : y w = (∑ l, C l * x l w) + b * X := by
      have := congrFun hyC w
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [hX, ← hchar v ((hkeep _).2 v.2)]
      linear_combination this
    have h4 : s • y v = (∑ l, (s • C l) * (s • x l v)) + (s • b) * X := by
      have := congrFun hyC v
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [eq_add_of_sub_eq this, inertia_smul_add, padicInertia_smul_sum, padicInertia_smul_mul, padicInertia_smul_sub, inertia_smul_one, hX,
        add_comm]
      simp only [padicInertia_smul_mul]
    have h5 : y w - χ' * (s • y v) = c' * X := hyc v _
    rw [hβ]
    linear_combination h2 - h1 - h3 + h5 + χ' * h4
  have hfun : (∑ l, (s⁻¹ • A l) • x l) = (s⁻¹ • β) • fun v => (ψ v : ℂ_[p]) - 1 := by
    funext v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply padicInertia_smul_injective s
    simp only [padicInertia_smul_sum, padicInertia_smul_mul, padicInertia_smul_inv_smul, padicInertia_smul_sub, inertia_smul_one]
    exact key v
  have hz := hind _ (by rw [hfun]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  intro l
  have := congrFun hz l
  simp only [Pi.zero_apply, hA] at this
  exact sub_eq_zero.1 (eq_zero_of_padicInertia_smul_eq_zero s⁻¹ this)

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
