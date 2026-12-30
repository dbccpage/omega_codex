import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Runge.Cauchy
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RetractionTameTwist.ContAux
open ArtinSoluble ArtinSoluble.L Filter Topology ArtinAllFields.EF.An ArtinAllFields.EF.An.Runge

variable {p : ℕ} [Fact p.Prime] {G C V Y : Type} [CommGroup G] [TopologicalSpace G] [NormedField C]
  [NormedAddCommGroup V] [NormedSpace C V] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist V] [CompleteSpace V]

variable (p) in
include p in
theorem series_unif {U : Set (Chars G C)} {f : Chars G C → V} {F : ℕ → (G → C) →L[C] V} {M : ℝ}
    (u : TendstoUniformlyOn (fun j χ => F j (fn χ)) f atTop U) (bd : ∀ j, ∀ χ ∈ U, ‖F j (fn χ)‖ ≤ M)
    {N : Set Y} {φ : Y → ℕ → G → C} {Ψ : Y → C → Chars G C}
    (mem : ∀ y ∈ N, ∀ s : C, ‖s‖ ≤ 1 → Ψ y s ∈ U)
    (hs : ∀ y ∈ N, ∀ s : C, ‖s‖ ≤ 1 → HasSum (fun n => s ^ n • φ y n) (fn (Ψ y s))) :
    ∃ A : Y → ℕ → V, (∀ n, TendstoUniformlyOn (fun j y => F j (φ y n)) (A · n) atTop N) ∧
      ∀ y ∈ N, ∀ s : C, ‖s‖ < 1 → HasSum (fun n => s ^ n • A y n) (f (Ψ y s)) := by
  have c (L : (G → C) →L[C] V) {M' : ℝ} (le : ∀ χ ∈ U, ‖L (fn χ)‖ ≤ M') : ∀ y ∈ N, ∀ n, ‖L (φ y n)‖ ≤ M' := fun y hy n =>
    cauchy p (fun x e => by simpa only [map_smul] using L.hasSum (hs y hy (algebraMap (PadicAlgCl p) C x) (by simp [e]))) (C := C)
      (fun x e => le _ (mem y hy (algebraMap (PadicAlgCl p) C x) (by simp [e]))) n
  have uc (n : ℕ) : UniformCauchySeqOn (fun j y => F j (φ y n)) atTop N := by
    refine Metric.uniformCauchySeqOn_iff.2 fun ε e => ?_
    refine (Metric.uniformCauchySeqOn_iff.1 u.uniformCauchySeqOn _ (half_pos e)).imp fun N₀ h i a j b y hy => ?_
    simp only [dist_eq_norm] at h ⊢
    exact (c (F i - F j) (fun χ m => (h i a j b χ m).le) y hy n).trans_lt (half_lt_self e)
  have ha (y) (hy : y ∈ N) (n : ℕ) : Tendsto (fun j => F j (φ y n)) atTop (𝓝 (limUnder atTop fun j => F j (φ y n))) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ((uc n).cauchySeq hy))
  refine ⟨fun y n => limUnder atTop fun j => F j (φ y n), fun n => (uc n).tendstoUniformlyOn_of_tendsto fun y hy => ha y hy n,
    fun y hy s lt => ?_⟩
  have sm := (summable_geometric_of_lt_one (norm_nonneg _) lt).mul_right M
  have le (j n) : ‖s ^ n • F j (φ y n)‖ ≤ ‖s‖ ^ n * M := by rw [norm_smul, norm_pow]; gcongr; exact c _ (bd j) y hy n
  have li (n) := (ha y hy n).const_smul (s ^ n)
  have := tendsto_tsum_of_dominated_convergence sm li (.of_forall le)
  simp only [← map_smul, fun j => ((F j).hasSum (hs y hy s lt.le)).tsum_eq] at this
  exact (sm.of_norm_bounded fun n => le_of_tendsto' (li n).norm (le · n)).hasSum_iff.2
    (tendsto_nhds_unique this (u.tendsto_at (mem y hy s lt.le)))

end ArtinAllFieldsProofs.RetractionTameTwist.ContAux
