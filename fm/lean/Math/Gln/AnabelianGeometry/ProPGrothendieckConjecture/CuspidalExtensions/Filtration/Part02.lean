import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FilledCusp

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles

theorem filtration_CB_of_FY_WB : FilteredGroupLemma1 → ProfiniteActionLemma4 → FilteredGroupLemma2 := by
  intro hFY hWB p _ B F _ _ _ _ la ac Γ G W _ _ _ J ρ ρ' w₀ hA h1 hc hfix hlc hw h0
  have key : ∀ j x, ρ' x * (ρ x)⁻¹ ∈ Γ.H (j + 1) := by
    intro j
    induction j with
    | zero => exact h1
    | succ j ih =>
      have hno := Γ.no (j + 1)
      let _ : MulAction G (Fin (j + 1) → F) :=
        { smul := fun x t => ac (ρ x) ∘ t
          one_smul := fun t => by change ac (ρ 1) ∘ t = t; simp
          mul_smul := fun x y t => by change ac (ρ (x * y)) ∘ t = ac (ρ x) ∘ ac (ρ y) ∘ t; rw [map_mul, map_mul]; rfl }
      have : ContinuousSMul G (Fin (j + 1) → F) := ⟨continuous_pi fun i =>
        hc.comp (f := fun z : G × (Fin (j + 1) → F) => (z.1, z.2 i)) (by fun_prop)⟩
      have hH := hWB p G (Fin (j + 1) → F) (la.comp ρ) W J w₀ (j + 1) (fun x => Γ.pr (j + 1) (ρ' x * (ρ x)⁻¹)) {1} hA isClosed_singleton
        (by rintro x _ rfl; funext i; exact map_one (ac (ρ x)))
        (fun x t ht h => by
          obtain ⟨i, hi⟩ := Function.ne_iff.1 ht
          exact hfix x (t i) hi (congrFun h i))
        ⟨fun x => Γ.ms _ _ (ih x), hlc _ ih, by
          intro x y k φ ψ hT
          have : ρ' (x * y) * (ρ (x * y))⁻¹ = ρ' x * (ρ x)⁻¹ * (ρ x * (ρ' y * (ρ y)⁻¹) * (ρ x)⁻¹) := by
            simp only [map_mul]; group
          simp only
          rw [this, Γ.mul _ _ _ _ (ih x) _ (hno.conj_mem _ (ih y) _), Γ.cj _ _ _ (ih y) k φ ψ hT]⟩
        (by
          intro w
          obtain ⟨a, ha, H⟩ := hw w
          obtain ⟨u, hu, hu'⟩ := hA.2.1 w
          have haF : a ∈ Γ.H (j + 1) := hFY p B F la ac Γ a (ρ u) j ha hu' (by
            convert mul_mem (inv_mem (H u hu (j + 1))) (ih u) using 1
            group)
          refine ⟨Γ.pr (j + 1) a⁻¹, Γ.ms _ _ (inv_mem haF), fun x hx k φ ψ hT => ?_⟩
          have e : ρ' x * (ρ x)⁻¹ = ρ' x * (a * ρ x * a⁻¹)⁻¹ * (a * (ρ x * a⁻¹ * (ρ x)⁻¹)) := by group
          have h2 := Γ.mul (j + 1) k φ a haF a⁻¹ (inv_mem haF)
          rw [mul_inv_cancel, (Γ.ker (j + 1) 1 (one_mem _)).1 (one_mem _)] at h2
          have h3 := hno.conj_mem _ (inv_mem haF) (ρ x)
          rw [e, Γ.mul _ _ _ _ (H x hx _) _ (mul_mem haF h3), (Γ.ker _ _ (H x hx _)).1 (H x hx _), Γ.mul _ _ _ _ haF _ h3,
            Γ.cj _ _ _ (inv_mem haF) k φ ψ hT]
          linear_combination -h2)
        fun x hx => (Γ.ker _ _ (h0 x hx _)).1 (h0 x hx _)
      intro x
      refine (Γ.ker _ _ (ih x)).2 fun k φ => ?_
      have h2 := hH x k (φ - LocallyConstant.const _ (φ 1)) (by rintro _ rfl; exact sub_self (φ 1))
      have h3 := (Γ.ms _ _ (ih x)).1 k (φ - LocallyConstant.const _ (φ 1)) (LocallyConstant.const _ (φ 1))
      rw [sub_add_cancel, Γ.co _ _ (ih x), add_zero] at h3
      exact h3.trans h2
  exact fun x j => Γ.anti j (key j x)
end ProPGrothendieck.CuspidalExtension
