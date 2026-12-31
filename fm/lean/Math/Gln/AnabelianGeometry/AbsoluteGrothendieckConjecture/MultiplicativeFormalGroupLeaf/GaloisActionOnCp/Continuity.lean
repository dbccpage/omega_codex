import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.Action
import Mathlib.FieldTheory.Galois.Infinite

noncomputable section

open Filter Topology

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem padicComplex_norm_prime₄ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap', Padic.norm_p]

theorem padicComplex_norm_algebraMap (a : ℚ_[p]) : ‖algebraMap ℚ_[p] ℂ_[p] a‖ = ‖a‖ :=
  norm_algebraMap' ℂ_[p] a

theorem dist_padicAbsGalois_smul (σ : padicAbsGaloisGroup p) (x y : ℂ_[p]) : dist (σ • x) (σ • y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, padicAbsGalois_smul_def, padicAbsGalois_smul_def, ← map_sub, galoisExtendCompletion_norm]

instance continuousSMul_padicAbsGalois_padicComplex : ContinuousSMul (padicAbsGaloisGroup p) ℂ_[p] := by
  refine ⟨continuous_iff_continuousAt.2 fun q₀ => ?_⟩
  obtain ⟨σ₀, x₀⟩ := q₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have t1 : Tendsto (fun q : padicAbsGaloisGroup p × ℂ_[p] => q.1 • x₀) (𝓝 (σ₀, x₀)) (𝓝 (σ₀ • x₀)) :=
    ((continuous_padicAbsGalois_orbit x₀).comp continuous_fst).tendsto (σ₀, x₀)
  have t2 : Tendsto (fun q : padicAbsGaloisGroup p × ℂ_[p] => q.2) (𝓝 (σ₀, x₀)) (𝓝 x₀) :=
    continuous_snd.tendsto _
  filter_upwards [Metric.tendsto_nhds.1 t1 _ (half_pos hε), Metric.tendsto_nhds.1 t2 _ (half_pos hε)]
    with q h1 h2
  show dist (q.1 • q.2) (σ₀ • x₀) < ε
  calc dist (q.1 • q.2) (σ₀ • x₀)
      ≤ dist (q.1 • q.2) (q.1 • x₀) + dist (q.1 • x₀) (σ₀ • x₀) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by rw [dist_padicAbsGalois_smul]; exact add_lt_add h2 h1
    _ = ε := add_halves ε

theorem fix_bar (a : PadicAlgCl p) (ha : ∀ σ : padicAbsGaloisGroup p, σ a = a) :
    a ∈ Set.range (algebraMap ℚ_[p] (PadicAlgCl p)) := by
  have h := InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))
  have hmem : a ∈ IntermediateField.fixedField
      (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)).fixingSubgroup := by
    intro σ
    exact ha σ
  rw [h] at hmem
  exact IntermediateField.mem_bot.1 hmem

section Closed

variable (H : Subgroup (padicAbsGaloisGroup p))

theorem padicAbsGalois_subgroup_smul_def (h : H) (x : ℂ_[p]) : h • x = (h : padicAbsGaloisGroup p) • x := rfl

theorem compactSpace_padicAbsGalois_subgroup_of_isClosed (hH : IsClosed (H : Set (padicAbsGaloisGroup p))) : CompactSpace H :=
  isCompact_iff_compactSpace.1 hH.isCompact

theorem sub_isom (h : H) (x : ℂ_[p]) : ‖h • x‖ = ‖x‖ :=
  norm_padicAbsGalois_smul (h : padicAbsGaloisGroup p) x

theorem sub_orbit_cont (x : ℂ_[p]) : Continuous fun h : H => h • x :=
  (continuous_padicAbsGalois_orbit x).comp continuous_subtype_val

theorem padicAbsGalois_subgroup_smul_algebraMap (h : H) (q : ℚ_[p]) :
    h • (algebraMap ℚ_[p] ℂ_[p] q) = algebraMap ℚ_[p] ℂ_[p] q :=
  padicAbsGalois_smul_algebraMap (h : padicAbsGaloisGroup p) q

example : IsTopologicalGroup H := inferInstance

end Closed

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
