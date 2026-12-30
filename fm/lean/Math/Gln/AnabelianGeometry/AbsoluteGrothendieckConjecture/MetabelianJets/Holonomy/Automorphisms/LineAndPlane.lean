import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.Automorphisms.LastLevelPoint

namespace AbsoluteGrothendieck.TM.HolonomyTower.Iso
open AbsoluteGrothendieck.HolonomyTower
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.TM.HolonomyTower.Lat AbsoluteGrothendieck.TM.HolonomyTower.HolonomyLevels Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : AbsoluteGrothendieck.TM.Ctx p} {T : Tow X} {i : ℕ} {M : AbsoluteGrothendieck.TM.Mod X} (Λ : Lat T i M) (n : ℕ → ℕ)

theorem is_beta (G : GaussField₂ p Λ.g) {v : X.F} (hv : v ∈ T.V) {σ : X.H0} (hσ : σ ∈ T.H) (γ : G.CC ≃+* G.CC)
    (N : Matrix (Fin Λ.g) (Fin Λ.g) ℂ_[p]) (hN0 : ∀ l j, Λ.lv l ≠ Λ.lv j → N l j = 0)
    (hNC : ∀ l, ∀ y ∈ T.W i, Λ.C l (v * X.ρ σ y * v⁻¹) = ch σ * ∑ j, N l j * ga σ (Λ.C j y))
    (hio : ∀ a, γ (G.io a) = G.io (ga σ a)) (hθ : ∀ k, γ (G.θ k) = ∑ l, G.θ l * G.io (N l k))
    {y : X.F} (hy : y ∈ T.W i) :
    ∑ l, G.θ l * G.io (form (pt Λ.lv Λ.c n i l) (M.ab (v * X.ρ σ y * v⁻¹))) =
      G.io (ch σ) * γ (∑ l, G.θ l * G.io (form (pt Λ.lv Λ.c n i l) (M.ab y))) := by
  have hy' : v * X.ρ σ y * v⁻¹ ∈ T.W i := (T.keep i v hv σ hσ y).2 hy
  simp only [is_form_top Λ n _ hy, is_form_top Λ n _ hy', hNC _ y hy]
  rw [map_sum γ]
  simp only [map_mul γ, hθ, hio, galoisAct_mul, galoisAct_prime_pow, Finset.mul_sum, Finset.sum_mul, map_sum G.io, map_mul G.io]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases h : Λ.lv l = Λ.lv j
  · rw [h]; ring
  · rw [hN0 l j h]; simp

theorem is_pair (hT : AbsoluteGrothendieck.TM.TwistedConjugationAction p) (G : GaussField₂ p Λ.g) {v : X.F} (hv : v ∈ T.V) {σ : X.H0} (hσ : σ ∈ T.H)
    (γ : G.CC ≃+* G.CC) (N : Matrix (Fin Λ.g) (Fin Λ.g) ℂ_[p]) (hN0 : ∀ l j, Λ.lv l ≠ Λ.lv j → N l j = 0)
    (hNC : ∀ l, ∀ y ∈ T.W i, Λ.C l (v * X.ρ σ y * v⁻¹) = ch σ * ∑ j, N l j * ga σ (Λ.C j y))
    (hn : ∀ a, ‖γ a‖ = ‖a‖)
    (hio : ∀ a, γ (G.io a) = G.io (ga σ a)) (hθ : ∀ k, γ (G.θ k) = ∑ l, G.θ l * G.io (N l k))
    (α : Fin Λ.g → ℂ_[p]) (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hα : ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H → τ ∈ T.H ∧ X.ρ τ v * v⁻¹ ∈ T.W i ∧
      ∀ l, Λ.C l (X.ρ τ v * v⁻¹) = ch τ * ga τ (α l) - α l) :
    ∃ (j : (M.at' G (pt Λ.lv Λ.c n i) ![Λ.z] ![-(T.b : ℤ)]).Iso) (j0 : (M.ln G (pt Λ.lv Λ.c n i)).Iso),
      (∀ x, j0.map x = j.map x) ∧ j.γ = γ ∧ j.u 0 = G.io (ch σ) ∧ j.u 1 = G.io (ch σ ^ (-(T.b : ℤ))) ∧
      j.a 0 = -∑ l, G.θ l * G.io ((p : ℂ_[p]) ^ n (Λ.lv l) * α l) ∧ j.a 1 = (T.b : G.CC) * G.io (T.ζ v) := by
  have k1 : ∀ y, v * X.ρ σ y * v⁻¹ ∈ M.V ↔ y ∈ M.V := fun y => by
    rw [Λ.hV]; exact T.keep i v hv σ hσ y
  have k2 : ∀ y, v * y * v⁻¹ ∈ M.V ↔ y ∈ M.V := fun y => by
    rw [Λ.hV]; simpa using T.keep i v hv 1 T.H.one_mem y
  have k3 : ∀ y ∈ M.V, ∑ l, G.θ l * G.io (form (pt Λ.lv Λ.c n i l) (M.ab (v * X.ρ σ y * v⁻¹))) =
      G.io (ch σ) ^ (1 : ℤ) * γ (∑ l, G.θ l * G.io (form (pt Λ.lv Λ.c n i l) (M.ab y))) := fun y hy => by
    rw [zpow_one]
    exact is_beta Λ n G hv hσ γ N hN0 hNC hio hθ (Λ.hV ▸ hy)
  have k4 : ∀ y ∈ M.V, G.io (form Λ.z (M.ab (v * X.ρ σ y * v⁻¹))) =
      G.io (ch σ) ^ (-(T.b : ℤ)) * γ (G.io (form Λ.z (M.ab y))) := fun y hy => by
    have hy1 : y ∈ T.W i := Λ.hV ▸ hy
    have hy2 := is_le T i hy1
    rw [Λ.z_eq _ ((T.keep i v hv σ hσ y).2 hy1), Λ.z_eq _ hy1, lt_conj (is_add T) hv (is_rho T hσ hy2),
      T.eig σ hσ y hy2, map_mul, map_zpow₀, hio]
  have k5 : ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H → X.ρ τ v * v⁻¹ ∈ M.V := fun τ hτ => by
    rw [Λ.hV]; exact (hα τ hτ).2.1
  have k6 : ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H → ∀ l, form (pt Λ.lv Λ.c n i l) (M.ab (X.ρ τ v * v⁻¹)) =
      ch τ * ga τ ((p : ℂ_[p]) ^ n (Λ.lv l) * α l) - (p : ℂ_[p]) ^ n (Λ.lv l) * α l := fun τ hτ l => by
    rw [is_form_top Λ n l (hα τ hτ).2.1, (hα τ hτ).2.2 l, galoisAct_mul, galoisAct_prime_pow]
    ring
  have k7 : ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H → form Λ.z (M.ab (X.ρ τ v * v⁻¹)) =
      ch τ ^ (-(T.b : ℤ)) * ga τ (T.ζ v) - T.ζ v := fun τ hτ => by
    have h1 := is_rho T (hα τ hτ).1 hv
    have h2 := is_add T _ (T.V.mul_mem h1 (T.V.inv_mem hv)) v hv
    rw [inv_mul_cancel_right] at h2
    rw [Λ.z_eq _ (hα τ hτ).2.1, ← T.eig τ (hα τ hτ).1 v hv, h2, add_sub_cancel_right]
  obtain ⟨j, a1, a2, a3⟩ := hT X M Λ.g 1 G _ _ _ (is_plane Λ n) v σ γ
    (fun l => (p : ℂ_[p]) ^ n (Λ.lv l) * α l) ![T.ζ v] H k1 k2 hn hio
    (fun t y hy => by
      fin_cases t
      · exact k3 y hy
      · exact k4 y hy) hH
    (fun τ hτ => ⟨k5 τ hτ, k6 τ hτ, fun t => by
      fin_cases t
      exact k7 τ hτ⟩)
  obtain ⟨j0, b1, b2, b3⟩ := hT X M Λ.g 0 G _ _ _ (is_line Λ n) v σ γ
    (fun l => (p : ℂ_[p]) ^ n (Λ.lv l) * α l) Fin.elim0 H k1 k2 hn hio
    (fun t y hy => by
      fin_cases t
      exact k3 y hy) hH
    (fun τ hτ => ⟨k5 τ hτ, k6 τ hτ, fun t => t.elim0⟩)
  have u0 : j.u 0 = G.io (ch σ) := (a2 0).trans (zpow_one _)
  have u0' : j0.u 0 = G.io (ch σ) := (b2 0).trans (zpow_one _)
  have c0 : j.a 0 = -∑ l, G.θ l * G.io ((p : ℂ_[p]) ^ n (Λ.lv l) * α l) := congrFun a3 0
  have c0' : j0.a 0 = -∑ l, G.θ l * G.io ((p : ℂ_[p]) ^ n (Λ.lv l) * α l) := congrFun b3 0
  refine ⟨j, j0, fun x => ?_, a1, u0, (a2 1).trans (map_zpow₀ G.io _ _).symm, c0, ?_⟩
  · show j0.u 0 * j0.γ x + j0.a 0 = j.u 0 * j.γ x + j.a 0
    rw [u0, u0', c0, c0', a1, b1]
  · have c1 : j.a 1 = -((((-(T.b : ℤ)) : ℤ) : G.CC) * G.io (T.ζ v)) := congrFun a3 1
    rw [c1]; push_cast; ring

end
end AbsoluteGrothendieck.TM.HolonomyTower.Iso
