import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.Coefficients.OpenStabilizer

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteTemperedness_coef
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.AdelicAnalysis

set_option maxHeartbeats 800000 in
theorem core (co1 : MirabolicExpansion.St_co1) (co4 : MirabolicExpansion.CoefficientFourierRelation) (cusp : AdelicAnalysis.St_cusp) (bas : AdelicAnalysis.St_bas) (cmp : AdelicAnalysis.St_cmp) (levj : LocalZetaFunction.LevelIffLocalLevel) (clsp : LocalZetaFunction.ClassClosedUnderSpan) (vPt : IwahoriForms.St_vPt)
    (lcF : GodementJacquet.AdicCompletionProperMeasure) (lc2 : GodementJacquet.St_lc2) {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) (ψ : G k f.n → ℂ) (c : GL (Fin f.n) (v.adicCompletion k) → ℂ)
    (w : GL (Fin f.n) (v.adicCompletion k) → ℝ) (w0 : ∀ h, 0 ≤ w h) (hψ : InCuspidalClass f ψ)
    (hW : ∀ (ν : Measure (GL (Fin f.n) (v.adicCompletion k))) (y : G k f.n) Ω, ν.IsHaarMeasure → gv v y = 1 → IsCompact Ω →
      ∃ C : ℝ, ∀ g, ∫⁻ z in Ω, ‖AdaptedFunctions.lw v 1 ψ y (z * g)‖ₑ ∂ν ≤ ENNReal.ofReal (C * w g))
    (hc : ∀ μ : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ, LocalZetaFunction.aJ v μ ψ = 0 → μ.sum (fun x a => a * c x) = 0) (hU : {x | ∀ h, c (x * h) = c h} ∈ 𝓝 1) :
    ∃ C : ℝ, ∀ h, ‖c h‖ ≤ C * w h := by
  obtain ⟨_, -, -⟩ := lcF k v
  have C := cmp k f.n
  obtain ⟨t, ht⟩ := kl_small (lc2.2 k v).nt _ hU
  set J := RecurrencesAndSeparation_Lib_klS.KlS (bas k) C v t.val with hJ
  have oJ : IsOpen (J : Set (GL (Fin f.n) (v.adicCompletion k))) := RecurrencesAndSeparation_Lib_klS.isOpen_congruenceSubgroup₄ (bas k) C v t.ne_zero
  have cJ : IsCompact (J : Set (GL (Fin f.n) (v.adicCompletion k))) := (HarishChandraFunction_xi.isCompact_setOf_entryBound 1).of_isClosed_subset (J.isClosed_of_isOpen oJ) fun x hx => (C.ko v x).1 hx.1
  let R : GL (Fin f.n) (v.adicCompletion k) → G k f.n → ℂ := fun x g => ψ (g * finitePlaceEmbedding v x)
  have Rs : ∀ x, R x ∈ spn {v} ψ := fun x => Submodule.subset_span ⟨finitePlaceEmbedding v x, ⟨(C.jF v x).1, fun w hw => (C.jF v x).2.2 w (by simpa using hw)⟩, rfl⟩
  obtain ⟨l, hl⟩ := exists_linear_functional_of_relations R c fun μ h => hc μ (by
    rw [← h]
    funext g
    simp only [LocalZetaFunction.aJ, act]
    rw [Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ => add_mul _ _ _)]
    simp [Finsupp.sum, R])
  set V := Submodule.span ℂ {u | u ∈ spn {v} ψ ∧ LocalZetaFunction.HasLevelAlong v (finitePlaceEmbedding v) t.val u} with hV
  have : FiniteDimensional ℂ V := vPt k v f ψ t hψ
  have VS : V ≤ spn {v} ψ := Submodule.span_le.2 fun u hu => hu.1
  obtain ⟨a, ha⟩ := exists_finsupp_evaluation_sum ((WhittakerLinearMap clsp co1 v hψ).comp (Submodule.inclusion VS))
    (fun u hu => Wl_ne_zero_of_ne_zero clsp co1 co4 cusp hψ _ fun e => hu (Submodule.inclusion_injective VS (e.trans (map_zero _).symm))) (l.comp V.subtype)
  let ν : Measure (GL (Fin f.n) (v.adicCompletion k)) := Measure.haar
  have hy : ∀ y : G k f.n, gv v (y * (finitePlaceEmbedding v (gv v y))⁻¹) = 1 := fun y => by rw [map_mul, map_inv, (C.jF v _).2.1, mul_inv_cancel]
  choose B hB using fun y : G k f.n => hW ν _ _ inferInstance (hy y) (cJ.image (continuous_const_mul (gv v y)))
  have n0 : ν J ≠ 0 := (oJ.measure_pos ν ⟨1, J.one_mem⟩).ne'
  have n1 : ν J ≠ ⊤ := cJ.measure_lt_top.ne
  refine ⟨∑ y ∈ a.support, ‖a y‖ * (|B y| / (ν J).toReal), fun h => ?_⟩
  obtain ⟨H, oH, hH⟩ := stab bas cmp levj hψ h
  obtain ⟨ι, _, _, x, hx, hm⟩ := mean J H cJ oH
  have hR : ∀ z, ∀ s ∈ H, R (z * s * h) = R (z * h) := fun z s hs => funext (hH s hs z)
  have u1 : ∑ i, R (x i * h) ∈ V := Submodule.subset_span ⟨Submodule.sum_mem _ fun i _ => Rs _, fun κ hκ g => by
    rw [← (hm _ (fun z => R (z * h)) hR κ hκ).1]
    conv_lhs => rw [(hm _ (fun z => R (z * h)) hR κ hκ).1]
    simp only [Finset.sum_apply, R, map_mul, mul_assoc]⟩
  have e1 := ha ⟨_, u1⟩
  have e2 : ∀ y, (WhittakerLinearMap clsp co1 v hψ).comp (Submodule.inclusion VS) ⟨_, u1⟩ y = ∑ i, co 1 0 (R (x i * h)) y := fun y => by
    have : Submodule.inclusion VS ⟨_, u1⟩ = ∑ i, (⟨_, Rs (x i * h)⟩ : spn {v} ψ) := Subtype.ext (by simp)
    rw [LinearMap.comp_apply, this, map_sum, Finset.sum_apply]
    rfl
  have e3 : (l.comp V.subtype) ⟨_, u1⟩ = Fintype.card ι * c h := by
    have : ∀ i, c (x i * h) = c h := fun i => ht _ (hx i).2 h
    simp [hl, this]
  refine fin_bd a (c h) (fun y i => co 1 0 (R (x i * h)) y) _ _ ((e3.symm.trans e1).trans (Finset.sum_congr rfl fun y _ => congrArg _ (e2 y))) fun y => ?_
  refine mean_bd ν J H oJ.measurableSet oH n0 n1 x hx hm (fun z => co 1 0 (R (z * h)) y) (fun z => AdaptedFunctions.lw v 1 ψ (y * (finitePlaceEmbedding v (gv v y))⁻¹) (z * h))
    (fun z s hs => congrArg (co 1 0 · y) (hR z s hs)) (gv v y) (fun z => ?_) _ _ (w0 h) (hB y h)
  refine Eq.trans ?_ ((co1 k f.n 1).rt 0 ψ (finitePlaceEmbedding v (z * h)) y).symm
  refine congrArg (co 1 0 ψ) ?_
  rw [mul_assoc (gv v y), map_mul _ (gv v y), ← mul_assoc, inv_mul_cancel_right]

end GeneralLinearForms.Proofs₂.FiniteTemperedness_coef
