import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Defs

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.GeneratorGluing
open Polynomial AbsoluteGrothendieck.CurveFundamentalGroupGenerators
noncomputable section

theorem sec_mono {R : Type} [CommRing R] [Algebra ℂ R] {x : R} {B B' : Set ℂ} {s : ℂ → (R →ₐ[ℂ] ℂ)}
    (h : Sec x B s) (hB : B' ⊆ B) : Sec x B' s :=
  ⟨fun u hu => h.1 u (hB hu), fun f => (h.2 f).mono hB⟩

theorem mem_ball_mk (d : ℂ) (a b ε : ℝ) (h : |a| + |b| < ε) :
    (⟨d.re + a, d.im + b⟩ : ℂ) ∈ Metric.ball d ε := by
  rw [Metric.mem_ball, dist_eq_norm]
  refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
  simpa using h

theorem ball_re {u0 u : ℂ} {r : ℝ} (hu : u ∈ Metric.ball u0 r) : u0.re - r < u.re ∧ u.re < u0.re + r := by
  rw [Metric.mem_ball, dist_eq_norm] at hu
  have h1 := abs_lt.1 (lt_of_le_of_lt (Complex.abs_re_le_norm (u - u0)) hu)
  rw [Complex.sub_re] at h1
  constructor <;> linarith [h1.1, h1.2]

theorem isOpen_convex_conditional_halfPlane (r : ℝ) (P : Prop) :
    (IsOpen {u : ℂ | P → r < u.re} ∧ Convex ℝ {u : ℂ | P → r < u.re}) ∧
      (IsOpen {u : ℂ | P → u.re < r} ∧ Convex ℝ {u : ℂ | P → u.re < r}) := by
  by_cases hP : P
  · simp only [hP, true_implies]
    exact ⟨⟨isOpen_lt continuous_const Complex.continuous_re, convex_halfSpace_re_gt r⟩,
      ⟨isOpen_lt Complex.continuous_re continuous_const, convex_halfSpace_re_lt r⟩⟩
  · simp only [hP, false_implies, Set.ofPred_true]
    exact ⟨⟨isOpen_univ, convex_univ⟩, ⟨isOpen_univ, convex_univ⟩⟩

theorem isOpen_convex_vertical_strip (D : Finset ℂ) (p q : ℂ → Prop) :
    IsOpen {u : ℂ | ∀ e ∈ D, (p e → e.re < u.re) ∧ (q e → u.re < e.re)} ∧
      Convex ℝ {u : ℂ | ∀ e ∈ D, (p e → e.re < u.re) ∧ (q e → u.re < e.re)} := by
  have e : {u : ℂ | ∀ e ∈ D, (p e → e.re < u.re) ∧ (q e → u.re < e.re)} =
      ⋂ e ∈ D, ({u : ℂ | p e → e.re < u.re} ∩ {u : ℂ | q e → u.re < e.re}) := by
    ext u
    simp only [Set.mem_iInter, Set.mem_inter_iff]
    rfl
  rw [e]
  exact ⟨isOpen_biInter_finset fun e _ => (isOpen_convex_conditional_halfPlane e.re (p e)).1.1.inter (isOpen_convex_conditional_halfPlane e.re (q e)).2.1,
    convex_iInter₂ fun e _ => (isOpen_convex_conditional_halfPlane e.re (p e)).1.2.inter (isOpen_convex_conditional_halfPlane e.re (q e)).2.2⟩

theorem rel_one {R : Type} [CommRing R] [Algebra ℂ R] {G : Type} [Group G] (ρ : G →* (R ≃ₐ[ℂ] R))
    {P Q : R →ₐ[ℂ] ℂ} (h : P = Q) : Rel ρ 1 P Q := fun f => by rw [map_one, AlgEquiv.one_apply, h]

theorem rel_inv {R : Type} [CommRing R] [Algebra ℂ R] {G : Type} [Group G] {ρ : G →* (R ≃ₐ[ℂ] R)}
    {g : G} {P Q : R →ₐ[ℂ] ℂ} (h : Rel ρ g P Q) : Rel ρ g⁻¹ Q P := fun f => by
  rw [h (ρ g⁻¹ f), ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]

def glW (D : Finset ℂ) (b : ℝ) : Set ℂ := {u : ℂ | ∀ e ∈ D, b ≤ e.re → u.re < e.re}
def glL (D : Finset ℂ) (b : ℝ) : Set ℂ := {u : ℂ | ∀ e ∈ D, (e.re < b → e.re < u.re) ∧ (b ≤ e.re → u.re < e.re)}

theorem leftHalfPlane_isOpen_and_convex (D : Finset ℂ) (b : ℝ) : IsOpen (glL D b) ∧ Convex ℝ (glL D b) :=
  isOpen_convex_vertical_strip D (fun e => e.re < b) (fun e => b ≤ e.re)

theorem glL_avoid (D : Finset ℂ) (b : ℝ) : ∀ u ∈ glL D b, u ∉ D := by
  intro u hu hD
  have h := hu u hD
  by_cases hb : u.re < b
  · exact lt_irrefl _ (h.1 hb)
  · exact lt_irrefl _ (h.2 (not_lt.1 hb))

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.GeneratorGluing
