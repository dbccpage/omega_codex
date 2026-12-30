import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles

theorem measureFilteredCocycleLemma_of_hypothesis : FX → MeasureFilteredCocycleLemma := by
  intro hFX p _ B _ la Γ G W _ _ J ρ ρ' w₀ hA hla hlc hw h0
  have key : ∀ j g, ρ' g * (ρ g)⁻¹ ∈ Γ.F (j + 1) := by
    intro j
    induction j with
    | zero => intro g; rw [zero_add, Γ.one, MonoidHom.mem_ker]; simp [hla]
    | succ j ih =>
      have hno := Γ.no (j + 1)
      have hinv : ∀ a ∈ Γ.F (j + 1), ∀ k φ, Γ.pr (j + 1) a⁻¹ k φ = - Γ.pr (j + 1) a k φ := by
        intro a ha k φ
        have h1 := Γ.mul (j + 1) k φ a ha a⁻¹ (inv_mem ha)
        rw [mul_inv_cancel, (Γ.ker (j + 1) 1 (one_mem _)).1 (one_mem _)] at h1
        linear_combination -h1
      have hH := hA.2 (j + 1) (fun g => Γ.pr (j + 1) (ρ' g * (ρ g)⁻¹)) ⟨fun g => Γ.ms _ _ (ih g), fun g => Γ.co _ _ (ih g), hlc _ ih, by
        intro g h k φ ψ hT
        have : ρ' (g * h) * (ρ (g * h))⁻¹ = ρ' g * (ρ g)⁻¹ * (ρ g * (ρ' h * (ρ h)⁻¹) * (ρ g)⁻¹) := by
          simp only [map_mul]; group
        simp only
        rw [this, Γ.mul _ _ _ _ (ih g) _ (hno.conj_mem _ (ih h) _), Γ.cj _ _ _ (ih h) k φ ψ hT]⟩ (by
        intro w
        obtain ⟨a, ha, H⟩ := hw w
        obtain ⟨u, hu, hu'⟩ := hA.1 w
        have haF : a ∈ Γ.F (j + 1) := hFX p B la Γ a (ρ u) j ha hu' (H u hu ▸ ih u)
        refine ⟨Γ.pr (j + 1) a, Γ.ms _ _ haF, fun g hg k φ ψ hT => ?_⟩
        have : ρ' g * (ρ g)⁻¹ = a * (ρ g * a⁻¹ * (ρ g)⁻¹) := by rw [H g hg]; group
        rw [this, Γ.mul _ _ _ _ haF _ (hno.conj_mem _ (inv_mem haF) _), Γ.cj _ _ _ (inv_mem haF) k φ ψ hT, hinv a haF, sub_eq_add_neg])
      intro g
      obtain ⟨u, hu, hu'⟩ := hA.1 w₀
      have h1 := (Γ.ker (j + 1) _ (ih (g * u * g⁻¹ * u⁻¹))).2 (hH _ (by
        simp only [map_mul, map_inv]
        rw [mul_comm (la.comp ρ g), mul_inv_cancel_right, mul_inv_cancel]))
      have h2 := hFX p B la Γ ((ρ g)⁻¹ * ρ' g) (ρ u) (j + 1) (by simp [hla]) hu' (by
        convert (Γ.no _).conj_mem _ h1 (ρ g)⁻¹ using 1
        simp only [map_mul, map_inv, h0 u hu]; group)
      convert (Γ.no _).conj_mem _ h2 (ρ g) using 1
      group
  ext g
  exact mul_inv_eq_one.1 (Γ.sep _ fun j => Γ.anti j (key j g))
end ProPGrothendieck.MeasureValuedCocycles
