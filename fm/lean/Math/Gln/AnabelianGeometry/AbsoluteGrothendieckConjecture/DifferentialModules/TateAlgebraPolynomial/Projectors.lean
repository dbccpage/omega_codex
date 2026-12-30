import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.TateAlgebraPolynomial.GrowthVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.GaussField.TateCompleteness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.GaussFieldLattice

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Matrix
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r : ℕ}

theorem edge_iota_injective (y : Point CC μ0 r) (E : Edge y) : Function.Injective E.ι :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.inj_iota E.ι E.ι_norm

theorem norm_edge_iota_sub_eq_gaussNorm (y : Point CC μ0 r) (E : Edge y) (f g : T1 E.K) :
    ‖E.ι f - E.ι g‖ = polyradiusGaussNorm (fun _ => (1 : ℝ)) ((f : MvPowerSeries (Fin 1) E.K) - (g : MvPowerSeries (Fin 1) E.K)) := by
  rw [← map_sub, E.ι_norm]; rfl

theorem isClosed_range_edge_iota (y : Point CC μ0 r) (E : Edge y) : IsClosed (Set.range E.ι) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  have hseq : ∀ k : ℕ, ∃ f : T1 E.K, ‖z - E.ι f‖ < 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨_, ⟨f, rfl⟩, hf⟩ := Metric.mem_closure_iff.1 hz (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨f, by rwa [dist_eq_norm] at hf⟩
  choose f hf using hseq
  have hmono : ∀ N p : ℕ, N ≤ p → 1 / ((p : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := fun N p h =>
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
  have hC : ∀ ε > 0, ∃ N, ∀ p ≥ N, ∀ q ≥ N,
      polyradiusGaussNorm (fun _ => (1 : ℝ)) ((f p : MvPowerSeries (Fin 1) E.K) - (f q : MvPowerSeries (Fin 1) E.K)) ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨N, fun p hp q hq => ?_⟩
    rw [← norm_edge_iota_sub_eq_gaussNorm]
    have h1 := norm_sub_le_norm_sub_add_norm_sub (E.ι (f p)) z (E.ι (f q))
    rw [norm_sub_rev (E.ι (f p)) z] at h1
    have := hf p; have := hf q; have := hmono N p hp; have := hmono N q hq
    linarith
  obtain ⟨h, hhR, hconv⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.tateGaussNormComplete_thm E.K 1 (fun n => (f n : MvPowerSeries (Fin 1) E.K))
    (fun n => (f n).2) hC
  let hT : T1 E.K := ⟨h, hhR⟩
  refine ⟨hT, ?_⟩
  refine (eq_of_forall_dist_le fun ε hε => ?_).symm
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨N1, hN1⟩ := hconv (ε / 2) (half_pos hε)
  have hp := hN1 (max N N1) (le_max_right _ _)
  have h2 : ‖E.ι (f (max N N1)) - E.ι hT‖ ≤ ε / 2 := by rw [norm_edge_iota_sub_eq_gaussNorm]; exact hp
  have h3 := hf (max N N1)
  have h4 := hmono N (max N N1) (le_max_left _ _)
  rw [dist_eq_norm]
  have h1 := norm_sub_le_norm_sub_add_norm_sub z (E.ι (f (max N N1))) (E.ι hT)
  linarith

theorem isClosed_range_vm_edge_iota (y : Point CC μ0 r) (E : Edge y) :
    IsClosed {u : Fin r → y.Ψ | ∃ w : Fin r → T1 E.K, u = vectorMapRingHom E.ι w} := by
  have : {u : Fin r → y.Ψ | ∃ w : Fin r → T1 E.K, u = vectorMapRingHom E.ι w} =
      ⋂ i, (fun u : Fin r → y.Ψ => u i) ⁻¹' Set.range E.ι := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_range]
    constructor
    · rintro ⟨w, rfl⟩ i; exact ⟨w i, rfl⟩
    · intro h; choose w hw using h; exact ⟨w, funext fun i => (hw i).symm⟩
  rw [this]
  exact isClosed_iInter fun i => (isClosed_range_edge_iota y E).preimage (continuous_apply i)

def tateGaugeSubmodule (y : Point CC μ0 r) (E : Edge y) (B : Matrix (Fin r) (Fin r) y.Ψ) :
    Submodule CC (Fin r → y.Ψ) where
  carrier := {v | ∃ w : Fin r → T1 E.K, B⁻¹ *ᵥ v = vectorMapRingHom E.ι w}
  add_mem' := by
    rintro a b ⟨w, hw⟩ ⟨w', hw'⟩
    exact ⟨w + w', by rw [Matrix.mulVec_add, hw, hw', vm_add₂]⟩
  zero_mem' := ⟨0, by rw [Matrix.mulVec_zero, vm_zero₂]⟩
  smul_mem' := by
    rintro c a ⟨w, hw⟩
    refine ⟨E.al c • w, ?_⟩
    rw [Matrix.mulVec_smul, hw, vm_smul, E.embeddingAlgebraMap, ← point_smul_eq_algebraMap_smul]

theorem isClosed_edge_Y (y : Point CC μ0 r) (E : Edge y) (B : Matrix (Fin r) (Fin r) y.Ψ) :
    IsClosed ((tateGaugeSubmodule y E B : Submodule CC (Fin r → y.Ψ)) : Set (Fin r → y.Ψ)) :=
  (isClosed_range_vm_edge_iota y E).preimage (continuous_const.matrix_mulVec continuous_id)

theorem mem_edge_Y_iff (y : Point CC μ0 r) (E : Edge y) (B : Matrix (Fin r) (Fin r) y.Ψ)
    (hB : IsUnit B.det) (v : Fin r → y.Ψ) : v ∈ tateGaugeSubmodule y E B ↔ ∃ w, v = B *ᵥ vectorMapRingHom E.ι w := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    rw [← hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB, Matrix.one_mulVec]
  · rintro ⟨w, rfl⟩
    exact ⟨w, by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB, Matrix.one_mulVec]⟩

theorem eq_sum_smul_single_one {R : Type} [CommRing R] (w : Fin r → R) : w = ∑ i, w i • Pi.single i 1 := by
  funext k; simp [Finset.sum_apply, Pi.single_apply]

end
end AbsoluteGrothendieck.DifferentialModuleFamily
