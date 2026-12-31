import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.InverseRoots
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.InertiaGroupMean
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.Uniqueness

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Pairs (Place Datum rankinSelbergData IsRatio HasFactors)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Place v} {n m : ℕ} {ι : Type}

namespace Lim
section
open Automorphic (IsChar isChar_iff)
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {d : ℕ} {U : Ultrafilter ι} {φ : ι → Γ → ℂ} {ψ : Γ → ℂ} {O : Set Γ}

theorem entry_le (u : unitaryGroup (Fin d) ℂ) (a b) : ‖(u.val - 1) a b‖ ≤ √(2 * d - 2 * u.val.trace.re) := by
  have e : ((u.val - 1) * (u.val - 1)ᴴ).trace.re = 2 * d - 2 * u.val.trace.re := by
    have : u.val * u.valᴴ = 1 := u.2.2
    simp [mul_sub, sub_mul, this, trace_conjTranspose]; ring
  refine Real.le_sqrt_of_sq_le (e ▸ ?_)
  simp only [trace, diag, mul_apply, conjTranspose_apply, star_def, mul_conj, normSq_eq_norm_sq, re_sum, ofReal_re]
  exact (Finset.single_le_sum (f := fun b => ‖(u.val - 1) a b‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ‖(u.val - 1) a b‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ a))
omit [IsTopologicalGroup Γ] in
theorem char_move (h : IsChar d ψ) (x y : Γ) : ‖ψ (x * y) - ψ x‖ ≤ d ^ 2 * √(2 * d - 2 * (ψ y).re) := by
  obtain ⟨ρ, -, e⟩ := isChar_iff.1 h
  have : ψ (x * y) - ψ x = ((ρ x).val * ((ρ y).val - 1)).trace := by simp [← e, mul_sub]
  rw [this, ← e, trace]
  simp only [diag, mul_apply]
  refine (norm_sum_le_of_le _ fun a _ => norm_sum_le_of_le _ fun b _ => (norm_mul_le _ _).trans
    (mul_le_mul (entry_norm_bound_of_unitary (ρ x).2 a b) (entry_le (ρ y) b a) (norm_nonneg _) zero_le_one)).trans_eq ?_
  simp; ring
omit [IsTopologicalGroup Γ] in
theorem gap_tendsto (h : IsChar d ψ) : Tendsto (fun y => √(2 * d - 2 * (ψ y).re)) (𝓝 1) (𝓝 0) := by
  have := h.continuous
  simpa [h.map_one] using (show Continuous fun y => √(2 * d - 2 * (ψ y).re) by fun_prop).tendsto 1

theorem exists_char (h : ∀ i, IsChar d (φ i)) (hψ : IsChar d ψ) (hO : O ∈ 𝓝 1) (e : ∀ᶠ i in U, O.EqOn (φ i) ψ) :
    ∃ χ, IsChar d χ ∧ Tendsto φ U (𝓝 χ) ∧ ∀ᶠ i in U, O.EqOn (φ i) χ := by
  choose ρ c tr using fun i => isChar_iff.1 (h i)
  have l g : Tendsto (ρ · g) U (𝓝 (U.map (ρ · g)).lim) := (U.map (ρ · g)).le_nhds_lim
  let r : Γ →* unitaryGroup (Fin d) ℂ := MonoidHom.mk' (fun g => (U.map (ρ · g)).lim) fun x y => tendsto_nhds_unique (l _) (by simpa using (l x).mul (l y))
  have k g : Tendsto (φ · g) U (𝓝 (r g).val.trace) := by
    simp only [← tr]; exact ((show Continuous fun u : unitaryGroup (Fin d) ℂ => u.val.trace by fun_prop).tendsto _).comp (l g)
  have o : O.EqOn ψ fun g => (r g).val.trace := fun g hg => tendsto_nhds_unique (tendsto_const_nhds.congr' (e.mono fun i a => (a hg).symm)) (k g)
  refine ⟨_, isChar_iff.2 ⟨r, continuous_of_continuousAt_one r ?_, fun _ => rfl⟩, tendsto_pi_nhds.2 k, e.mono fun i a => a.trans o⟩
  refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => tendsto_iff_norm_sub_tendsto_zero.2 ?_)
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (gap_tendsto hψ)
  filter_upwards [hO] with g hg
  simpa [o hg] using entry_le (r g) a b

theorem uniform (h : ∀ i, IsChar d (φ i)) (hψ : IsChar d ψ) (hO : O ∈ 𝓝 1) (e : ∀ᶠ i in U, O.EqOn (φ i) ψ) (l : Tendsto φ U (𝓝 ψ)) : TendstoLocallyUniformly φ ψ U := by
  refine Metric.tendstoLocallyUniformly_iff.2 fun ε ε0 x => ?_
  have a : ∀ᶠ y in 𝓝 1, y ∈ O ∧ d ^ 2 * √(2 * d - 2 * (ψ y).re) < ε / 3 :=
    Eventually.and hO (((gap_tendsto hψ).const_mul _).eventually_lt_const (by simpa using ε0))
  refine ⟨_, ((continuous_const_mul x⁻¹).tendsto' x 1 (inv_mul_cancel x)).eventually a, ?_⟩
  filter_upwards [e, Metric.tendsto_nhds.1 (tendsto_pi_nhds.1 l x) (ε / 3) (by positivity)] with i b c y hy
  have p := char_move hψ x (x⁻¹ * y)
  have q := char_move (h i) x (x⁻¹ * y)
  rw [mul_inv_cancel_left, ← dist_eq_norm] at p q
  rw [b hy.1] at q
  linarith [dist_triangle4_right (ψ y) (φ i y) (ψ x) (φ i x), hy.2, dist_comm (ψ x) (φ i x)]
end

theorem degreeZero_mem : degreeZero t ∈ 𝓝 1 :=
  (show Continuous fun g : CompletionLanglandsSubgroup t => g.1.1 by fun_prop).continuousAt (QuaternionForms.Local.Fields.isOpen_inertia.mem_nhds (WeilGroup.inertia p).one_mem)
theorem exists_mean : CompactSpace (Well.I t) ∧ ∃ ν : Measure (Well.I t), IsProbabilityMeasure ν ∧ ν.IsOpenPosMeasure ∧ ∀ (F : CompletionLanglandsSubgroup t → ℂ) (g : CompletionLanglandsSubgroup t),
    ⨍ τ in {τ : WeilGroup.inertia p | (τ.1, 1) ∈ CompletionLanglandsSubgroup t}, Function.extend Subtype.val F 0 (g.1 * (τ.1, 1)) ∂Measure.haar = ∫ τ, F (g * Well.ι τ) ∂ν := by
  set S := {τ : WeilGroup.inertia p | (τ.1, 1) ∈ CompletionLanglandsSubgroup t}
  have so : IsOpen S := (Uniq.isOpen_embeddingStabilizer t).preimage (by fun_prop)
  have n : Measure.haar S ≠ 0 := so.measure_ne_zero _ ⟨1, (CompletionLanglandsSubgroup t).one_mem⟩
  have e := MeasurableEmbedding.subtype_coe so.measurableSet
  have := Measure.IsOpenPosMeasure.comap Measure.haar so.isOpenEmbedding_subtypeVal
  refine ⟨(Well.exists_mean (Uniq.isOpen_embeddingStabilizer t)).1, (Measure.haar S)⁻¹ • Measure.haar.comap Subtype.val, ⟨?_⟩, Measure.isOpenPosMeasure_smul _ (by simp), fun F g => ?_⟩
  · rw [Measure.smul_apply, e.comap_apply, Subtype.coe_image_univ]
    exact ENNReal.inv_mul_cancel n (measure_ne_top _ _)
  · rw [setAverage_eq, integral_smul_measure, ← integral_subtype_comap so.measurableSet, ENNReal.toReal_inv]
    exact congrArg _ (integral_congr_ae (.of_forall fun τ => Subtype.val_injective.extend_apply F 0 (g * Well.ι τ)))

theorem roots_limit {d k : ℕ} {U : Ultrafilter ι} {φ : ι → CompletionLanglandsSubgroup t → ℂ} {ψ} {z : ι → Fin k → ℂ} {z'} (h : ∀ i, Automorphic.IsChar d (φ i)) (hψ : Automorphic.IsChar d ψ)
    (l : Tendsto φ U (𝓝 ψ)) (lz : Tendsto z U (𝓝 z')) (e : ∀ᶠ i in U, (degreeZero t).EqOn (φ i) ψ) (r : ∀ᶠ i in U, Roots v (φ i) (List.ofFn (z i)) ∧ ∀ j, ‖z i j‖ = ‖z' j‖) :
    Roots v ψ (List.ofFn z') := by
  obtain ⟨_, ν, _, _, hν⟩ := exists_mean (t := t)
  refine ⟨fun x hx => ?_, fun g hg j hj => ?_⟩
  · obtain ⟨i, a, b⟩ := r.exists
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (Multiset.mem_coe.1 hx)
    exact b j ▸ a.1 _ (Multiset.mem_coe.2 (List.mem_ofFn.2 ⟨j, rfl⟩))
  lift g to CompletionLanglandsSubgroup t using hg
  have c : Continuous fun τ => g * Well.ι τ := by fun_prop
  have u := tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.1 ((uniform h hψ degreeZero_mem e l).comp _ c)
  have a : Tendsto (fun i => ∫ τ, φ i (g * Well.ι τ) ∂ν) U (𝓝 (∫ τ, ψ (g * Well.ι τ) ∂ν)) := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε ε0 => by
    filter_upwards [Metric.tendstoUniformly_iff.1 u ε ε0] with i hi
    rw [mem_closedBall_iff_norm', ← integral_sub (QuaternionForms.Factors.integrable ν (hψ.continuous.comp' c)) (QuaternionForms.Factors.integrable ν ((h i).continuous.comp' c))]
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (.of_forall fun τ => (dist_eq_norm _ _).ge.trans (hi τ).le)
  have b : Tendsto (fun i => ∑ x, (z i x / ‖z' x‖) ^ (j : ℕ) * QuaternionForms.spinChar ⌊-2 * Real.logb (q v) ‖z' x‖⌋₊ g.1.2) U (𝓝 (∑ x, sp (q v) j g.1.2 (z' x))) :=
    tendsto_finsetSum _ fun x _ => (((tendsto_pi_nhds.1 lz x).div_const _).pow _).mul_const _
  rw [hν, tendsto_nhds_unique a (b.congr' (r.mono fun i hi => ?_))]
  · simp [List.sum_ofFn]
  · simp only [← hν, hi.1.2 g g.2 j hj, ← hi.2]
    simp [List.sum_ofFn, sp]

theorem eqOn_of_moduli (hp : PlaceOf t v) {φ : Bool → CompletionLanglandsSubgroup t → ℂ} (h : ∀ a, Automorphic.IsChar n (φ a)) {N : Multiset ℝ}
    (r : ∀ a b, ∃ β, Roots v (φ a * star (φ b)) β ∧ β.map (‖·‖) = N) : (degreeZero t).EqOn (φ true) (φ false) := fun g hg => by
  obtain ⟨_, ν, _, _, hν⟩ := exists_mean (t := t)
  let c : CompletionLanglandsSubgroup t := ⟨(1, g.1.2), (⨅ x, MulAction.stabilizer (WeilGroup p) (t x)).one_mem⟩
  let F a b (τ : Well.I t) := (φ a * star (φ b)) (c * Well.ι τ)
  have cF a b : Continuous (F a b) := ((h a).mul (h b).star).continuous.comp (by fun_prop)
  have k a b : ∫ τ, F a b τ ∂ν = (N.map fun x => (QuaternionForms.spinChar ⌊-2 * Real.logb (q v) x⌋₊ g.1.2 : ℂ)).sum := by
    obtain ⟨β, r', rfl⟩ := r a b
    refine (hν (φ a * star (φ b)) c).symm.trans ?_
    simpa [c, funext (sp.eq_1 (q v) 0 _)] using ((s_roots hp).roots _ _ β ((h a).mul (h b).star) r').2.2.2 g.1.2
  have s τ : (F true true - F true false - (F false true - F false false)) τ = (‖φ true (c * Well.ι τ) - φ false (c * Well.ι τ)‖ ^ 2 : ℝ) := by
    rw [← normSq_eq_norm_sq, ← mul_conj]; simp [F]; ring
  have i a b := QuaternionForms.Factors.integrable ν (cF a b)
  have z := Well.re_eq_zero ν (((cF true true).sub (cF true false)).sub ((cF false true).sub (cF false false))) (fun τ => by rw [s, ofReal_re]; positivity)
    (by rw [integral_sub' ((i _ _).sub (i _ _)) ((i _ _).sub (i _ _)), integral_sub' (i _ _) (i _ _), integral_sub' (i _ _) (i _ _)]; simp [k])
    ⟨⟨g.1.1, QuaternionForms.Local.Fields.mem_inertia.2 hg⟩, g.2⟩
  rw [s, ofReal_re, show c * Well.ι _ = g from Subtype.ext (by simp [c, Well.ι])] at z
  simpa [sub_eq_zero] using z

end Lim

end GeneralLinearForms.LocalBijection
