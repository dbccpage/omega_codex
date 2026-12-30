import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.RankInduction
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.UnipotentIntegrals.ContinuityAndGrowth
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.BlockEmbedding

open Filter Complex Matrix MeasureTheory Set Function
open scoped Classical ComplexConjugate ENNReal Topology Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.TriangularIntegralIntegrability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.UnipotentIntegralContinuityGrowth

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

def hd (A : Mx n 𝕜) : ℝ := ∏ i, max ‖A i i‖ ‖A i i‖⁻¹

theorem genI {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (lam : Measure E) [lam.IsAddHaarMeasure]
    (W : GL (Fin n) 𝕜 → ℂ) (hW : Continuous W)
    (hdec : ∀ N : ℕ, ∃ (M : ℕ) (C : ℝ), ∀ (g X : GL (Fin n) 𝕜) (R : ℝ), 1 ≤ R → HasEntriesBoundedBy R g → IsLowerTriangularBlockSum X →
      ‖W (X * g)‖ * (1 + ‖(fun a b => X.val a b : Mx n 𝕜)‖) ^ N ≤ C * (R * ∏ i, max ‖X.val i i‖ ‖X.val i i‖⁻¹) ^ M)
    (A : E → Mx n 𝕜) (cA : Continuous A) (κ : E → ℂ) (S : Set E) (hS : IsOpen S) (uA : ∀ p ∈ S, IsUnit (of (A p))) (cκ : ContinuousOn κ S) (κ0 : ∀ p, p ∉ S → κ p = 0)
    (lq : ∀ p ∈ S, IsLowerTriangularBlockSum (gm (A p))) (nb : ∀ p, ‖p‖ ≤ ‖A p‖) (kb : ∀ M : ℕ, ∃ K, ∀ p ∈ S, ‖κ p‖ * hd (A p) ^ M ≤ K) (g : GL (Fin n) 𝕜) :
    Integrable (fun p => W (gm (A p) * g) * κ p) lam := by
  set N : ℕ := Module.finrank ℝ E + 1 with hN
  obtain ⟨M, C, h⟩ := hdec N
  obtain ⟨K, hK⟩ := kb M
  have ig : Integrable (fun p : E => |C| * rho g ^ M * |K| * (1 + ‖p‖) ^ (-(N : ℝ))) lam :=
    (integrable_one_add_norm (by rw [hN]; push_cast; linarith)).const_mul _
  have cf : ContinuousOn (fun p => W (gm (A p) * g) * κ p) S :=
    ((hW.comp_continuousOn ((gm_cont A cA S uA).mul continuousOn_const))).mul cκ
  have ef : (fun p => W (gm (A p) * g) * κ p) = S.indicator (fun p => W (gm (A p) * g) * κ p) := by
    funext p
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp]
    · rw [indicator_of_notMem hp, κ0 p hp, mul_zero]
  refine ig.mono' ?_ (Eventually.of_forall fun p => ?_)
  · rw [ef, aestronglyMeasurable_indicator_iff hS.measurableSet]
    exact cf.aestronglyMeasurable hS.measurableSet
  · have p1 : 0 < 1 + ‖p‖ := by positivity
    have r1 := one_le_rho g
    by_cases hp : p ∈ S
    · have h1 := h g (gm (A p)) (rho g) r1 (entryBound_of_rho_le g le_rfl) (lq p hp)
      have e1 : (fun a b => (gm (A p)).val a b : Mx n 𝕜) = A p := by funext a b; exact gm_val _ (uA p hp) a b
      have e2 : ∏ i, max ‖(gm (A p)).val i i‖ ‖(gm (A p)).val i i‖⁻¹ = hd (A p) := by
        unfold hd; refine Finset.prod_congr rfl fun i _ => ?_; rw [gm_val _ (uA p hp)]
      rw [e1, e2] at h1
      have hd0 : 0 ≤ hd (A p) := by unfold hd; exact Finset.prod_nonneg fun i _ => le_max_of_le_left (norm_nonneg _)
      rw [Real.rpow_neg p1.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), norm_mul]
      calc ‖W (gm (A p) * g)‖ * ‖κ p‖ * (1 + ‖p‖) ^ N ≤ ‖W (gm (A p) * g)‖ * ‖κ p‖ * (1 + ‖A p‖) ^ N := by
            gcongr; exact nb p
        _ = (‖W (gm (A p) * g)‖ * (1 + ‖A p‖) ^ N) * ‖κ p‖ := by ring
        _ ≤ (C * (rho g * hd (A p)) ^ M) * ‖κ p‖ := by gcongr
        _ ≤ (|C| * (rho g * hd (A p)) ^ M) * ‖κ p‖ := by gcongr; exact le_abs_self C
        _ = |C| * rho g ^ M * (‖κ p‖ * hd (A p) ^ M) := by rw [mul_pow]; ring
        _ ≤ |C| * rho g ^ M * |K| := by gcongr; exact (hK p hp).trans (le_abs_self K)
    · rw [κ0 p hp, mul_zero, norm_zero]; positivity

theorem unit_low (A : Mx n 𝕜) (h1 : ∀ a b, a < b → A a b = 0) (h2 : ∀ i, A i i ≠ 0) : IsUnit (of A) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_of_lowerTriangular (of A) (fun a b hab => h1 a b hab)]
  exact Finset.prod_ne_zero_iff.2 fun i _ => h2 i

theorem prod_castLE (h : r ≤ n) (F : Fin n → ℝ) (hF : ∀ i : Fin n, r ≤ i.val → F i = 1) : ∏ i, F i = ∏ i : Fin r, F (Fin.castLE h i) := by
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb h)))]
  · rw [Finset.prod_map]; rfl
  · intro i _ hi
    apply hF
    by_contra hlt
    exact hi (Finset.mem_map.mpr ⟨⟨i, not_le.mp hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)

def kp (k : Fin r → 𝕜ˣ → ℂ) (e : ℝ) (b : Tri r → 𝕜) : ℂ := ∏ i : Fin r, ka (k i) e (b (dgT i))
def NonzeroDiagonalSet (r : ℕ) : Set (Tri r → 𝕜) := {b | ∀ i, b (dgT i) ≠ 0}

theorem isOpen_nonzeroDiagonal : IsOpen (NonzeroDiagonalSet r : Set (Tri r → 𝕜)) := by
  have : (NonzeroDiagonalSet r : Set (Tri r → 𝕜)) = ⋂ i, {b | b (dgT i) ≠ 0} := by ext b; simp [NonzeroDiagonalSet]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_apply _) continuous_const

theorem continuousOn_diagonalKernel (k : Fin r → 𝕜ˣ → ℂ) (hk : ∀ i, Continuous (k i)) (e : ℝ) : ContinuousOn (kp k e) (NonzeroDiagonalSet r) := by
  unfold kp
  refine continuousOn_finset_prod _ fun i _ => ?_
  exact (continuousOn_twisted_kernel_ne_zero (k i) (hk i) e).comp (continuous_apply _).continuousOn fun b hb => hb i

theorem diagonalKernel_eq_zero_of_not_mem (k : Fin r → 𝕜ˣ → ℂ) (e : ℝ) (b : Tri r → 𝕜) (hb : b ∉ NonzeroDiagonalSet r) : kp k e b = 0 := by
  simp only [NonzeroDiagonalSet, mem_setOf_eq, not_forall, not_not] at hb
  obtain ⟨i, hi⟩ := hb
  unfold kp
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, ka0])

theorem exists_diagonalKernel_mul_pow_le (k : Fin r → 𝕜ˣ → ℂ) (hk : ∀ i, IsRapidDecayAtZeroAndInfinity (k i)) (e : ℝ) (M : ℕ) :
    ∃ K, ∀ b ∈ (NonzeroDiagonalSet r : Set (Tri r → 𝕜)), ‖kp k e b‖ * (∏ i : Fin r, max ‖b (dgT i)‖ ‖b (dgT i)‖⁻¹) ^ M ≤ K := by
  choose D hD using fun i => kab (k i) (hk i) e M
  refine ⟨∏ i, D i, fun b hb => ?_⟩
  unfold kp
  rw [norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => hD i _ (hb i)

end GeneralLinearForms.Proofs₂.TriangularIntegralIntegrability
