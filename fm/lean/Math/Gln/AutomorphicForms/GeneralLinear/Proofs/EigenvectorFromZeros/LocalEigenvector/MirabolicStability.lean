import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.LocalGodementJacquetIntegral
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.FourierCoefficients.Continuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalRayVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem act_def (μ : G k n →₀ ℂ) (φ : G k n → ℂ) (g : G k n) : act μ φ g = ∑ y ∈ μ.support, μ y * φ (g * y) := rfl

theorem off {v w : Pl k} (hw : w ≠ v) {y : G k n} (hy : IsTrivialOffPlaces {v} y) : gv w y = 1 :=
  hy.2 w (by simpa using hw)

theorem comm_on (hc : AdelicGLComponentProperties k n) {v w : Pl k} (hw : w ≠ v) {y : G k n} (hy : IsTrivialOffPlaces {v} y)
    (x : GL (Fin n) (w.adicCompletion k)) : finitePlaceEmbedding w x * y = y * finitePlaceEmbedding w x := by
  apply hc.ext
  · simp only [map_mul, (hc.jF w x).1, hy.1]
  · intro u
    simp only [map_mul]
    by_cases hu : u = w
    · subst hu; rw [off hw hy, mul_one, one_mul]
    · rw [(hc.jF w x).2.2 u hu, mul_one, one_mul]

theorem orbit_fin (hcos : St_cos) (w : Pl k) (i : ℕ) (ϖ : (w.adicCompletion k)ˣ) (hϖ : Unif w ϖ) (hi : i ≤ n) :
    (MulAction.orbit (KO w n) ((blockScalarDiagonal i ϖ : GL (Fin n) (w.adicCompletion k)) : _ ⧸ KO w n)).Finite := by
  obtain ⟨U, -, hbij⟩ := hcos k w n i ϖ hϖ hi
  rw [← hbij.image_eq]
  refine Set.Finite.image _ (Set.Finite.subset (Set.finite_iUnion fun I : Finset (Fin n) =>
    (Set.finite_singleton I).prod (U I).finite_toSet) fun p hp => Set.mem_iUnion.2 ⟨p.1, ⟨rfl, hp.2⟩⟩)

theorem sat_act (hc : AdelicGLComponentProperties k n) (hcos : St_cos) {v w : Pl k} (hw : w ≠ v) (μ : G k n →₀ ℂ)
    (hμ : ∀ y ∈ μ.support, IsTrivialOffPlaces {v} y) {φ : G k n → ℂ} {a : Multiset ℂ} (h : Sat w φ a) : Sat w (act μ φ) a := by
  refine ⟨h.1, fun κ hκ g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · rw [act_def, act_def]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [mul_assoc, comm_on hc hw (hμ y hy), ← mul_assoc, h.2.1 κ hκ]
  · have hf := orbit_fin hcos w i ϖ hϖ hi
    simp only [hecke, act_def]
    rw [finsum_mem_eq_finite_toFinset_sum _ hf, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have := h.2.2 ϖ hϖ i hi (g * y)
    simp only [hecke] at this
    rw [finsum_mem_eq_finite_toFinset_sum _ hf] at this
    rw [mul_left_comm, ← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_assoc g, comm_on hc hw (hμ y hy), ← mul_assoc]

theorem cont_act (μ : G k n →₀ ℂ) {φ : G k n → ℂ} (h : Continuous φ) : Continuous (act μ φ) := by
  show Continuous fun g => ∑ y ∈ μ.support, μ y * φ (g * y)
  exact continuous_finset_sum _ fun y _ => continuous_const.mul (h.comp (continuous_mul_const y))

theorem inv_act (μ : G k n →₀ ℂ) {p : ℕ} {φ : G k n → ℂ} (h : IsInvariantRationalUnipotentFromRow p φ) : IsInvariantRationalUnipotentFromRow p (act μ φ) := by
  intro γ g hγ
  rw [act_def, act_def]
  exact Finset.sum_congr rfl fun y _ => by rw [mul_assoc, h γ _ hγ]

theorem moderateGrowth_act₂ (Ht : AdelicHeightRules k n) (μ : G k n →₀ ℂ) {r : ℕ} {φ : G k n → ℂ} (h : HasModerateGrowthOfOrder r φ) : HasModerateGrowthOfOrder r (act μ φ) := by
  obtain ⟨hc, C, hC⟩ := h
  have C0 : 0 ≤ C := by
    have h1 := (norm_nonneg _).trans (hC 1)
    have h2 : 0 < hh (1 : G k n) ^ r := pow_pos (lt_of_lt_of_le one_pos (Ht.one 1).1) r
    by_contra hn
    push Not at hn
    nlinarith
  refine ⟨cont_act μ hc, ∑ y ∈ μ.support, ‖μ y‖ * (C * hh y ^ r), fun g => ?_⟩
  rw [act_def, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hC _).trans ?_) (norm_nonneg _)
  have h0 : 0 ≤ hh (g * y) := le_trans zero_le_one (Ht.one _).1
  have := pow_le_pow_left₀ h0 ((Ht.one g).2.2.2 y) r
  rw [mul_pow] at this
  calc C * hh (g * y) ^ r ≤ C * (hh g ^ r * hh y ^ r) := mul_le_mul_of_nonneg_left this C0
    _ = C * hh y ^ r * hh g ^ r := by ring

theorem centreMirabolic_mul {R : Type} [CommRing R] {x y : GL (Fin (m + 1)) R} (hx : HasLastRowZeroOffDiagonal x) (hy : HasLastRowZeroOffDiagonal y) : HasLastRowZeroOffDiagonal (x * y) := by
  intro b hb
  rw [Units.val_mul, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j.val < m
  · rw [hx j hj, zero_mul]
  · have : j = Fin.last m := Fin.ext (by have := j.2; simp only [Fin.val_last]; omega)
    rw [this, hy b hb, mul_zero]

theorem centreMirabolic_one {R : Type} [CommRing R] : HasLastRowZeroOffDiagonal (1 : GL (Fin (m + 1)) R) := by
  intro b hb
  rw [Units.val_one, Matrix.one_apply_ne]
  intro h; rw [← h] at hb; simp at hb

theorem mul_mem_centreMirabolicSet_of_supported {S : Finset (Pl k)} {v : Pl k} {g y : G k (m + 1)} (hg : g ∈ CentreMirabolicLocus S) (hy : IsTrivialOffPlaces {v} y) (hz : HasLastRowZeroOffDiagonal (gv v y)) :
    g * y ∈ CentreMirabolicLocus S := by
  refine ⟨by rw [map_mul, hy.1, mul_one]; exact hg.1, fun u hu => ?_⟩
  rw [map_mul]
  by_cases h : u = v
  · subst h; exact centreMirabolic_mul (hg.2 u hu) hz
  · rw [off h hy, mul_one]; exact hg.2 u hu

end GeneralLinearForms.Proofs₂.LocalRayVector
