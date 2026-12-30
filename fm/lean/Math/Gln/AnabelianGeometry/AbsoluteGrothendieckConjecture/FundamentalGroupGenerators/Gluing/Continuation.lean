import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Gluing.SectionsAroundPoint

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.GeneratorGluing
open Polynomial AbsoluteGrothendieck.CurveFundamentalGroupGenerators
noncomputable section

def glCl {R : Type} [CommRing R] [Algebra ℂ R] {G : Type} [Group G] (ρ : G →* (R ≃ₐ[ℂ] R)) (x : R)
    (D : Finset ℂ) (b : ℝ) : Prop :=
  ∃ (g : ℂ → G) (s σ : ℂ → (R →ₐ[ℂ] ℂ)), (∀ e ∈ D, e.re < b → Loop ρ x e (g e)) ∧
    IsHolomorphicSectionModSubgroup ρ x (Subgroup.closure (g '' {e | e ∈ D ∧ e.re < b})) ((D : Set ℂ)ᶜ ∩ glW D b) s ∧
    Sec x (glL D b) σ ∧ ∀ u ∈ glL D b, s u = σ u

def glV (D : Finset ℂ) (d : ℂ) : Set ℂ :=
  {u : ℂ | ∀ e ∈ D, (e.re < d.re → e.re < u.re) ∧ (d.re < e.re → u.re < e.re)}

def glS {α : Type} (d : ℂ) (s σR τp τm : ℂ → α) (u : ℂ) : α :=
  if u.re < d.re then s u else if d.re < u.re then σR u else if d.im < u.im then τp u else τm u

section
variable {α : Type} {d u : ℂ} {s σR τp τm : ℂ → α}
theorem gluedSection_of_re_lt (hr : u.re < d.re) : glS d s σR τp τm u = s u := if_pos hr
theorem gluedSection_of_re_gt (hr : d.re < u.re) : glS d s σR τp τm u = σR u := by
  unfold glS
  rw [if_neg (not_lt.2 hr.le), if_pos hr]
theorem gluedSection_of_re_eq_of_im_gt (hr : u.re = d.re) (hi : d.im < u.im) : glS d s σR τp τm u = τp u := by
  unfold glS
  rw [if_neg (by rw [hr]; exact lt_irrefl _), if_neg (by rw [hr]; exact lt_irrefl _), if_pos hi]
theorem gluedSection_of_re_eq_of_im_lt (hr : u.re = d.re) (hi : u.im < d.im) : glS d s σR τp τm u = τm u := by
  unfold glS
  rw [if_neg (by rw [hr]; exact lt_irrefl _), if_neg (by rw [hr]; exact lt_irrefl _), if_neg (not_lt.2 hi.le)]
end

theorem glCl_base {R : Type} [CommRing R] [Algebra ℂ R] {G : Type} [Group G] [Fintype G]
    {ρ : G →* (R ≃ₐ[ℂ] R)} {x : R} {D : Finset ℂ} (h : Setup ρ x D) (hC : Conv_Cut) (b : ℝ)
    (hno : ∀ e ∈ D, ¬ e.re < b) : glCl ρ x D b := by
  have hu0 : (⟨b - 1, 0⟩ : ℂ) ∈ glL D b := by
    intro e he
    exact ⟨fun h' => absurd h' (hno e he), fun h' => by show b - 1 < e.re; linarith⟩
  obtain ⟨P, hP⟩ := h.ex _ (glL_avoid D b _ hu0)
  obtain ⟨σ, hσ, -⟩ := hC _ _ ρ x D h (glL D b) P (leftHalfPlane_isOpen_and_convex D b).1 (leftHalfPlane_isOpen_and_convex D b).2 (glL_avoid D b)
    (by rw [hP]; exact hu0)
  have hWL : ∀ u ∈ glW D b, u ∈ glL D b := by
    intro u hu e he
    exact ⟨fun h' => absurd h' (hno e he), hu e he⟩
  refine ⟨fun _ => 1, σ, σ, fun e he h' => absurd h' (hno e he),
    ⟨fun u hu => hσ.1 u (hWL u hu.2), fun u0 hu0' => ?_⟩, hσ, fun u _ => rfl⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (leftHalfPlane_isOpen_and_convex D b).1 u0 (hWL u0 hu0'.2)
  exact ⟨ε, σ, hε, sec_mono hσ hb, fun u _ _ => ⟨1, one_mem _, rel_one ρ rfl⟩⟩

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.GeneratorGluing
