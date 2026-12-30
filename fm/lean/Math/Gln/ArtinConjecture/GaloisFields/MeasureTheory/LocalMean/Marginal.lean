import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.SidesOfPlace
import Mathlib.Analysis.CStarAlgebra.Matrix
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LocalTraceVariables
open ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.L6

theorem trace_unit_le {n : ℕ} {sp : Prop} (g : grp n sp) (m : ℕ) :
    ‖(g.val.val ^ m).trace‖ ≤ 2 * n + 1 := by
  have hU : g.val.val ^ m ∈ Matrix.unitaryGroup (Fin (2 * n + 1)) ℂ := by
    have := (g.val ^ m).2
    simpa using this
  unfold Matrix.trace
  calc ‖∑ i, Matrix.diag (g.val.val ^ m) i‖ ≤ ∑ i : Fin (2 * n + 1), ‖(g.val.val ^ m) i i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin (2 * n + 1), (1 : ℝ) := Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary hU i i
    _ = 2 * n + 1 := by simp

theorem norm_PLX_le (n : ℕ) (sp : Prop) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (s : PlaceSide sp) (m : ℕ+) (g : grp n sp) :
    ‖LocalSideVariable n sp ζ s m g‖ ≤ 2 * n + 2 := by
  have h1 : ‖((ζ • g.val.val) ^ (m : ℕ)).trace‖ ≤ 2 * n + 1 := by
    rw [smul_pow, Matrix.trace_smul, smul_eq_mul, norm_mul, norm_pow, hζ, one_pow, one_mul]
    exact trace_unit_le g m
  have ht : ‖(if sp then (if s.1 then conj (((ζ • g.val.val) ^ (m : ℕ)).trace) else ((ζ • g.val.val) ^ (m : ℕ)).trace)
      else (g.val.val ^ (m : ℕ)).trace)‖ ≤ 2 * n + 1 := by
    split_ifs
    · rw [Complex.norm_conj]; exact h1
    · exact h1
    · exact trace_unit_le g m
  have hμ : ‖(if ¬ sp ∧ Odd (m : ℕ) then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
  have hs : (1 : ℝ) ≤ Real.sqrt (m : ℕ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast m.pos
  unfold LocalSideVariable
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc _ ≤ ‖(if sp then (if s.1 then conj (((ζ • g.val.val) ^ (m : ℕ)).trace) else ((ζ • g.val.val) ^ (m : ℕ)).trace)
      else (g.val.val ^ (m : ℕ)).trace) - (if ¬ sp ∧ Odd (m : ℕ) then (1 : ℂ) else 0)‖ :=
        div_le_self (norm_nonneg _) hs
    _ ≤ _ := norm_sub_le _ _
    _ ≤ (2 * n + 1) + 1 := add_le_add ht hμ
    _ = 2 * n + 2 := by ring

theorem continuous_PLX₂ (n : ℕ) (sp : Prop) (ζ : ℂ) (s : PlaceSide sp) (m : ℕ+) : Continuous (LocalSideVariable n sp ζ s m) := by
  have hv : Continuous fun g : grp n sp => g.val.val := continuous_subtype_val.comp continuous_subtype_val
  have h1 : Continuous fun g : grp n sp => ((ζ • g.val.val) ^ (m : ℕ)).trace :=
    Continuous.matrix_trace ((hv.const_smul ζ).pow _)
  have h2 : Continuous fun g : grp n sp => (g.val.val ^ (m : ℕ)).trace := Continuous.matrix_trace (hv.pow _)
  unfold LocalSideVariable
  refine Continuous.div_const (Continuous.sub ?_ continuous_const) _
  split_ifs
  · exact continuous_conj.comp h1
  · exact h1
  · exact h2

theorem continuous_localFactorOnLocalGroup (n : ℕ) (sp : Prop) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (c : PlaceSide sp → ℕ+ → ℂ)
    (hc : Summable fun sk : PlaceSide sp × ℕ+ => ‖c sk.1 sk.2‖) : Continuous (LocalFactorOnLocalGroup n sp ζ c) := by
  unfold LocalFactorOnLocalGroup
  refine Complex.continuous_exp.comp (Continuous.sub ?_ continuous_const)
  refine continuous_tsum (u := fun sk : PlaceSide sp × ℕ+ => ‖c sk.1 sk.2‖ * (2 * n + 2)) (fun sk => ?_)
    (hc.mul_right _) (fun sk g => ?_)
  · exact continuous_const.mul (continuous_PLX₂ n sp ζ sk.1 sk.2)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_PLX_le n sp ζ hζ _ _ g) (norm_nonneg _)

theorem localMean_eq_marginal_integral {B : Base} (W : TowerWithFamilies B) (hp : ∀ v, IsProbabilityMeasure (W.hμ v)) (i : W.Fam) (v : B.V)
    (a : B.P → ℂ) (hc : Continuous fun y : grp W.n (B.split v) => LocalExponentialFactor₂ W i v a (Pi.mulSingle v y)) :
    LocalFactorMean W i v a = ∫ y, LocalExponentialFactor₂ W i v a (Pi.mulSingle v y) ∂W.hμ v := by
  have hx : ∀ (g : W.K) (p : {p : B.P // pl p = v}), W.x i p.1 g = W.x i p.1 (Pi.mulSingle v (g v)) := by
    rintro g ⟨p, hp⟩
    subst hp
    simp [TowerWithFamilies.x, TowerWithFamilies.tracePowerAtPrime, Pi.mulSingle_eq_same]
  have hloc : ∀ g : W.K, LocalExponentialFactor₂ W i v a g = LocalExponentialFactor₂ W i v a (Pi.mulSingle v (g v)) := by
    intro g
    unfold LocalExponentialFactor₂
    congr 2
    exact tsum_congr fun p => by rw [hx g p]
  have := hp
  have : BorelSpace (grp W.n (B.split v)) := ⟨rfl⟩
  calc LocalFactorMean W i v a = ∫ g, (fun y => LocalExponentialFactor₂ W i v a (Pi.mulSingle v y)) (g v) ∂W.μK := by
        unfold LocalFactorMean; exact integral_congr_ae (Eventually.of_forall hloc)
    _ = ∫ y, LocalExponentialFactor₂ W i v a (Pi.mulSingle v y) ∂(W.μK.map fun g => g v) :=
        (integral_map (μ := W.μK) (φ := fun g : W.K => g v)
          (f := fun y : grp W.n (B.split v) => LocalExponentialFactor₂ W i v a (Pi.mulSingle v y))
          (measurable_pi_apply v).aemeasurable hc.aestronglyMeasurable).symm
    _ = _ := by rw [TowerWithFamilies.μK, Measure.infinitePi_map_eval]
end ArtinGaloisProofs.LocalTraceVariables
