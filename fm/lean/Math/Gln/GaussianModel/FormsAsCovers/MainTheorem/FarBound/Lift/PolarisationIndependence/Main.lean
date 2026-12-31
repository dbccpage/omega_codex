import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.PolarisationIndependence.SharpConditions

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Lift
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Transport.Frame

theorem Same.Comes.agree {r} {i : Frame.Case r} {h g : i.G} {c : ℚ} {σ σ' y X} (u : Same.Comes i h σ) (v : Same.Comes i (h + (c : ℝ) • g) σ') (nef : g ∈ i.A.nef)
    (m : IsIso (Shear.sec y g X)) (θ) : (σ'.below θ X ↔ σ.below θ X) ∧ (σ'.above θ X ↔ σ.above θ X) := by
  obtain ⟨𝔸, A, s, rfl, n, τ, b, rfl⟩ := u
  obtain ⟨𝔸', A', s', e, n', τ', b', rfl⟩ := v
  have : Transport.Same 𝔸 𝔸 := .refl
  have : Transport.Same 𝔸 𝔸' := ⟨fun j => Hall.Angles.Ordinary.pow_mem_of_noZero (𝔸.central j) (s.2 j) s'.1,
    fun j => Hall.Angles.Ordinary.pow_mem_of_noZero (𝔸'.central j) (s'.2 j) s.1⟩
  have iso (𝔹 : Axes i.𝒜 r) [Transport.Same 𝔸 𝔹] [Transport.Same i.𝔸 𝔹] : (switch 𝔹).obj ((switch 𝔸).obj X) ≅ (switch 𝔹).obj X :=
    ObjectProperty.isoMk _ ((((Transport.Same.model 𝔸).comp (Transport.Same.model 𝔹)).liftIso (Transport.Same.model 𝔹) (.refl _)).app X.obj)
  have k := Same.agree A A' A (d := 0) e (by simp) (n' ▸ nef) (n ▸ nef) b' b (Same.inverts_switch.2 (Robustness.Ranks.isIso_sec.1 m)) (θ - 2 * (r + 1) * Real.pi)
  rwa [Slicing.below_congr (iso 𝔸), Slicing.below_congr (iso 𝔸'), Slicing.above_congr (iso 𝔸), Slicing.above_congr (iso 𝔸')] at k

theorem exists_same (r : ℕ) [NeZero r] : ∃ (C : ℝ) (z : Fin (r + 1) → ℂ) (σ : ∀ i : Frame.Case r, i.G → Stability (i.𝔸.Mod i.c.R)), ∑ n, z n = 1 ∧
    ((∀ (i : Frame.Case r) (X : i.s.D), IsZero X) ∨ ∃ ρ : ℕ, ∀ (i : Frame.Case r) h, IsAmple i.A h → Same.Comes i ((ρ : ℝ)⁻¹ • h) (σ i h)) ∧
    (∀ (i : Frame.Case r) h, IsAmple i.A h → Same.Uniform i h fun c => σ ⟨i.A, c⟩ h) ∧ ∀ i : Frame.Case r,
    (∀ h, IsAmple i.A h → IsSharp i.A h C z (σ i h)) ∧ ∀ ⦃h g⦄ (y : Subring.center i.B) ⦃X⦄, IsAmple i.A h → g ∈ i.A.nef → y.1 ∈ i.𝒜 g → IsIso (Shear.sec y g X) →
      ∀ θ, ((σ i (h + g)).below θ X ↔ (σ i h).below θ X) ∧ ((σ i (h + g)).above θ X ↔ (σ i h).above θ X) := by
  obtain ⟨C, z, -, sum, main⟩ := exists_sharp r
  have (i : Frame.Case r) := (main i _ .polar).nonempty
  obtain zero | ⟨C, z, ρ, -, sum, main⟩ := Same.exists_comes r
  · choose! σ sharp using main
    refine ⟨C, z, σ, sum, .inl zero, fun i h _ θ ε _ _ _ _ => ⟨[], 1, fun c => ⟨⟨[], 1, one_pos, by simp, nofun, fun X J => ?_⟩, rfl, rfl⟩⟩,
      fun i => ⟨sharp i, fun _ _ _ X _ _ _ _ _ => ⟨iff_of_true (.zero (zero i X)) (.zero (zero i X)), iff_of_true (.zero (zero i X)) (.zero (zero i X))⟩⟩⟩
    refine (Finset.sum_eq_zero fun n _ => ?_).trans_le (mul_nonneg (by positivity) (Stability.mass_nonneg ..))
    rw [Large.isZero_iff.1 (FinPart.isZero_iff.1 (zero ⟨i.A, c⟩ (GenericFibreTheory.Rational.Ordinary.apply [] X))), Stability.rk_of_above _ (.zero (zero ⟨i.A, c⟩ X)) le_rfl]; simp
  have (i : Frame.Case r) : Nonempty (∀ c : Hall.Angles.Ordinary.Coeffs, Stability (i.𝔸.Mod c.R)) := ⟨fun c => (this ⟨i.A, c⟩).some⟩
  choose! σ uniform k using main
  let base (i : Frame.Case r) : Frame.Case r := ⟨i.A, Classical.choice ⟨i.c⟩⟩
  exact ⟨C, z, fun i h => σ (base i) h i.c, sum, .inr ⟨ρ, fun i h a => (k (base i) h a i.c).1⟩, fun i => uniform (base i),
    fun i => ⟨fun h a => (k (base i) h a i.c).2, fun h g y X ample nef _ m =>
    Same.Comes.agree (i := i) (k (base i) h ample i.c).1 (c := (ρ : ℚ)⁻¹) (by simpa [smul_add] using! (k (base i) _ (ample.add nef) i.c).1) nef m⟩⟩

end FormsAsCovers.Summit.Far.Lift
