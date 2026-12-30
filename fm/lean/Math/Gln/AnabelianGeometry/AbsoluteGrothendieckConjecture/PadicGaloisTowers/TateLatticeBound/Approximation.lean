import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.TateLatticeBound.Statement

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.TateBoundApproximation

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_inertia_smul₂ (σ : padicInertiaSubgroup p) (x : ℂ_[p]) : ‖σ • x‖ = ‖x‖ :=
  norm_padicAbsGalois_smul (σ : padicAbsGaloisGroup p) x

variable (p) in
theorem axApproximationFiniteExtension_holds : axApproximationFiniteExtension p := by
  intro hconj hax F hF o ε hε h
  obtain ⟨o1, halg, ho1⟩ := completedMaxUnramified_dense o ε hε
  have hint : IsIntegral F o1 := halg.isIntegral.tower_top
  have hroots : ∀ z : ℂ_[p], Polynomial.aeval z (minpoly F o1) = 0 → ‖z - o1‖ ≤ ε := by
    intro z hz
    obtain ⟨σ, hσF, rfl⟩ := hconj F hF o1 z hint hz
    have e : σ • o1 - o1 = (σ • (o1 - o) + (σ • o - o)) + (o - o1) := by
      have hs : σ • (o1 - o) = σ • o1 - σ • o := smul_sub σ o1 o
      rw [hs]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (h σ hσF))) ho1.le)
    rw [norm_inertia_smul₂, norm_sub_rev]
    exact ho1.le
  obtain ⟨x, hx, hx'⟩ := hax (completedMaxUnramified p) (completedMaxUnramified_closed p) F hF o1 ε hint hroots
  refine ⟨x, hx, ?_⟩
  have e : o - x = (o - o1) + (o1 - x) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hx')
  have h1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hp.out.one_lt.le)
  nlinarith [ho1.le]

end AbsoluteGrothendieck.PadicGaloisTowers.TateBoundApproximation
