import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6Rest
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

theorem measurable_DL (hW : W.Ax c) (ρ ρ' : B.Form) (hρ : B.rank ρ ≤ c.R) (hρ' : B.rank ρ' ≤ c.R) (L : X → ℂ)
    (hL : Continuous L) (hre : ∀ x, -c.ϑ ≤ (L x).re) : Measurable fun x => W.DL ρ ρ' (L x) := by
  have hc : Continuous fun x => W.DD ρ ρ' (L x) :=
    (hW.a4.hol ρ ρ' hρ hρ').continuousOn.comp_continuous hL hre
  unfold DL
  split_ifs
  · exact (hc.measurable.mul ((hL.measurable.add_const 1))).div hL.measurable
  · exact hc.measurable

theorem rank_star (hW : W.Ax c) (ρ : B.Form) : B.rank (B.star ρ) = B.rank ρ := (hW.a4.star ρ).2.1

theorem meas_pairFactor (hW : W.Ax c) (γ : ℂ) (π π₁ : B.Form) (hπ : B.rank π ≤ c.R) (hπ₁ : B.rank π₁ ≤ c.R)
    (s s₁ : X → ℂ) (hs : Continuous s) (hs₁ : Continuous s₁)
    (hre : ∀ x, -c.ϑ ≤ γ.re - |(s x).re| - |(s₁ x).re|) :
    Measurable fun x => W.pf γ (π, s x) (π₁, s₁ x) := by
  have a1 : ∀ x, -c.ϑ ≤ (γ - s x - s₁ x).re := fun x => by
    have := hre x; simp only [sub_re]; linarith [le_abs_self (s x).re, le_abs_self (s₁ x).re]
  have a2 : ∀ x, -c.ϑ ≤ (γ + s x + s₁ x).re := fun x => by
    have := hre x; simp only [add_re]; linarith [neg_abs_le (s x).re, neg_abs_le (s₁ x).re]
  have a3 : ∀ x, -c.ϑ ≤ (γ + s x - s₁ x).re := fun x => by
    have := hre x; simp only [add_re, sub_re]; linarith [neg_abs_le (s x).re, le_abs_self (s₁ x).re]
  have a4 : ∀ x, -c.ϑ ≤ (γ + s₁ x - s x).re := fun x => by
    have := hre x; simp only [add_re, sub_re]; linarith [le_abs_self (s x).re, neg_abs_le (s₁ x).re]
  have r1 := rank_star W c hW π
  have r2 := rank_star W c hW π₁
  unfold pf
  simp only
  refine ((Measurable.mul ?_ ?_).mul ?_).mul ?_
  · exact measurable_DL W c hW _ _ (by rw [r1]; exact hπ) hπ₁ _ (by fun_prop) a1
  · exact measurable_DL W c hW _ _ hπ (by rw [r2]; exact hπ₁) _ (by fun_prop) a2
  · exact (measurable_DL W c hW _ _ hπ hπ₁ _ (by fun_prop) a3).inv
  · exact (measurable_DL W c hW _ _ hπ₁ hπ _ (by fun_prop) a4).inv

theorem meas_pfG (hW : W.Ax c) (γ : ℂ) (κ κ₁ : Kind B) (s s₁ : X → ℂ) (hs : Continuous s) (hs₁ : Continuous s₁) (x₀ : ℝ)
    (hm : ∀ x, ∀ a ∈ kindPointMembers (κ, s x), B.rank a.1 ≤ c.R ∧ |a.2.re| ≤ x₀)
    (hm₁ : ∀ x, ∀ a ∈ kindPointMembers (κ₁, s₁ x), B.rank a.1 ≤ c.R ∧ |a.2.re| ≤ x₀) (hγ : -c.ϑ ≤ γ.re - 2 * x₀) :
    Measurable fun x => pfG W γ (κ, s x) (κ₁, s₁ x) := by
  have key : ∀ (π π₁ : B.Form) (f f₁ : X → ℂ), B.rank π ≤ c.R → B.rank π₁ ≤ c.R → Continuous f → Continuous f₁ →
      (∀ x, |(f x).re| ≤ x₀) → (∀ x, |(f₁ x).re| ≤ x₀) → Measurable fun x => W.pf γ (π, f x) (π₁, f₁ x) :=
    fun π π₁ f f₁ hπ hπ₁ hf hf₁ h h₁ => meas_pairFactor W c hW γ π π₁ hπ hπ₁ f f₁ hf hf₁ fun x => by
      linarith [h x, h₁ x]
  rcases isEmpty_or_nonempty X with hX | hX
  · exact Subsingleton.measurable
  obtain ⟨x1⟩ := hX
  rcases κ with π | ⟨π, π', z⟩ <;> rcases κ₁ with π₁ | ⟨π₁, π₁', z₁⟩ <;>
    simp only [pfG, kindPointMembers, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hm hm₁ ⊢ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hm hm₁
  · exact key _ _ _ _ (hm x1).1 (hm₁ x1).1 hs hs₁ (fun x => (hm x).2) (fun x => (hm₁ x).2)
  · refine Measurable.mul ?_ ?_
    · exact key _ _ _ _ (hm x1).1 (hm₁ x1).1.1 hs hs₁ (fun x => (hm x).2) (fun x => (hm₁ x).1.2)
    · exact key _ _ _ _ (hm x1).1 (hm₁ x1).2.1 hs (hs₁.sub continuous_const) (fun x => (hm x).2) (fun x => (hm₁ x).2.2)
  · refine Measurable.mul ?_ ?_
    · exact key _ _ _ _ (hm x1).1.1 (hm₁ x1).1 hs hs₁ (fun x => (hm x).1.2) (fun x => (hm₁ x).2)
    · exact key _ _ _ _ (hm x1).2.1 (hm₁ x1).1 (hs.sub continuous_const) hs₁ (fun x => (hm x).2.2) (fun x => (hm₁ x).2)
  · refine Measurable.mul (Measurable.mul ?_ ?_) (Measurable.mul ?_ ?_)
    · exact key _ _ _ _ (hm x1).1.1 (hm₁ x1).1.1 hs hs₁ (fun x => (hm x).1.2) (fun x => (hm₁ x).1.2)
    · exact key _ _ _ _ (hm x1).1.1 (hm₁ x1).2.1 hs (hs₁.sub continuous_const) (fun x => (hm x).1.2) (fun x => (hm₁ x).2.2)
    · exact key _ _ _ _ (hm x1).2.1 (hm₁ x1).1.1 (hs.sub continuous_const) hs₁ (fun x => (hm x).2.2) (fun x => (hm₁ x).1.2)
    · exact key _ _ _ _ (hm x1).2.1 (hm₁ x1).2.1 (hs.sub continuous_const) (hs₁.sub continuous_const)
        (fun x => (hm x).2.2) (fun x => (hm₁ x).2.2)
end ArtinGaloisProofs.A6Rest
