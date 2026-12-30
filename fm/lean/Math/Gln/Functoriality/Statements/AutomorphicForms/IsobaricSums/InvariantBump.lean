import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory.ConjInvariantDistance
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI uI)

variable {W W' : Type} [Fintype W] [Fintype W'] {n : ℕ}

abbrev Ent (W W' : Type) (n : ℕ) := (W → Fin n → Fin n → ℝ) × (W' → Fin n → Fin n → ℂ)

variable (W W' n) in
def oE : Ent W W' n := (fun _ a b => (1 : Matrix (Fin n) (Fin n) ℝ) a b, fun _ a b => (1 : Matrix (Fin n) (Fin n) ℂ) a b)

def frb (p : Ent W W' n) : ℝ := (∑ w, ∑ a, ∑ b, ‖p.1 w a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b‖ ^ 2) +
  ∑ w, ∑ a, ∑ b, ‖p.2 w a b - (1 : Matrix (Fin n) (Fin n) ℂ) a b‖ ^ 2

theorem frobeniusDist_nonneg (p : Ent W W' n) : 0 ≤ frb p := by
  unfold frb; positivity

theorem real_entry_sq_le_frobeniusDist (p : Ent W W' n) (w a b) : ‖p.1 w a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b‖ ^ 2 ≤ frb p := by
  unfold frb
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ w))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ a))
  exact Finset.single_le_sum (f := fun b => ‖p.1 w a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)

theorem complex_entry_sq_le_frobeniusDist (p : Ent W W' n) (w a b) : ‖p.2 w a b - (1 : Matrix (Fin n) (Fin n) ℂ) a b‖ ^ 2 ≤ frb p := by
  unfold frb
  refine le_add_of_nonneg_of_le (by positivity) ?_
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ w))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ a))
  exact Finset.single_le_sum (f := fun b => ‖p.2 w a b - (1 : Matrix (Fin n) (Fin n) ℂ) a b‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)

theorem continuous_frobeniusDist : Continuous (frb : Ent W W' n → ℝ) := by
  unfold frb
  refine Continuous.add ?_ ?_ <;>
  refine continuous_finsetSum _ fun w _ => continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_ <;>
  refine ((Continuous.sub ?_ continuous_const).norm).pow 2
  · exact (continuous_apply b).comp ((continuous_apply a).comp ((continuous_apply w).comp continuous_fst))
  · exact (continuous_apply b).comp ((continuous_apply a).comp ((continuous_apply w).comp continuous_snd))

theorem contDiff_frobeniusDist : ContDiff ℝ ∞ (frb : Ent W W' n → ℝ) := by
  unfold frb
  refine ContDiff.add ?_ ?_ <;>
  refine ContDiff.sum fun w _ => ContDiff.sum fun a _ => ContDiff.sum fun b _ => ?_ <;>
  refine (contDiff_norm_sq ℝ).comp (ContDiff.sub ?_ contDiff_const)
  · exact (contDiff_apply ℝ ℝ b).comp ((contDiff_apply ℝ _ a).comp ((contDiff_apply ℝ _ w).comp contDiff_fst))
  · exact (contDiff_apply ℝ ℂ b).comp ((contDiff_apply ℝ _ a).comp ((contDiff_apply ℝ _ w).comp contDiff_snd))

theorem frb_oE_eq_zero : frb (oE W W' n) = 0 := by simp [frb, oE]

theorem exists_frobeniusDist_lt_mem_nhds {s : Set (Ent W W' n)} (hs : s ∈ 𝓝 (oE W W' n)) : ∃ ε > 0, ∀ p, frb p < ε → p ∈ s := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 hs
  refine ⟨r ^ 2, by positivity, fun p hp => h ?_⟩
  have e1 : ∀ w a b, ‖p.1 w a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b‖ < r := fun w a b =>
    (pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero).1 ((real_entry_sq_le_frobeniusDist p w a b).trans_lt hp)
  have e2 : ∀ w a b, ‖p.2 w a b - (1 : Matrix (Fin n) (Fin n) ℂ) a b‖ < r := fun w a b =>
    (pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero).1 ((complex_entry_sq_le_frobeniusDist p w a b).trans_lt hp)
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  refine ⟨(dist_pi_lt_iff hr).2 fun w => (dist_pi_lt_iff hr).2 fun a => (dist_pi_lt_iff hr).2 fun b => ?_,
    (dist_pi_lt_iff hr).2 fun w => (dist_pi_lt_iff hr).2 fun a => (dist_pi_lt_iff hr).2 fun b => ?_⟩
  · rw [dist_eq_norm]; exact e1 w a b
  · rw [dist_eq_norm]; exact e2 w a b

theorem isCompact_frobenius_sublevel {ε : ℝ} (hε : ε ≤ 1) : IsCompact {p : Ent W W' n | frb p ≤ ε} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le continuous_frobeniusDist continuous_const)
    ((Metric.isBounded_closedBall (x := oE W W' n) (r := 1)).subset fun p hp => ?_)
  have hp : frb p ≤ 1 := le_trans hp hε
  have e1 : ∀ w a b, ‖p.1 w a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b‖ ≤ 1 := fun w a b =>
    (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ((real_entry_sq_le_frobeniusDist p w a b).trans hp)
  have e2 : ∀ w a b, ‖p.2 w a b - (1 : Matrix (Fin n) (Fin n) ℂ) a b‖ ≤ 1 := fun w a b =>
    (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ((complex_entry_sq_le_frobeniusDist p w a b).trans hp)
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
  refine ⟨(dist_pi_le_iff zero_le_one).2 fun w => (dist_pi_le_iff zero_le_one).2 fun a => (dist_pi_le_iff zero_le_one).2 fun b => ?_,
    (dist_pi_le_iff zero_le_one).2 fun w => (dist_pi_le_iff zero_le_one).2 fun a => (dist_pi_le_iff zero_le_one).2 fun b => ?_⟩
  · rw [dist_eq_norm]; exact e1 w a b
  · rw [dist_eq_norm]; exact e2 w a b


section uni
variable {𝕜 : Type} [RCLike 𝕜]

theorem sum_norm_sq_eq_re_trace (Y : Matrix (Fin n) (Fin n) 𝕜) : ∑ a, ∑ b, ‖Y a b‖ ^ 2 = RCLike.re (trace (Yᴴ * Y)) := by
  simp only [trace, diag, mul_apply, conjTranspose_apply, RCLike.star_def, RCLike.conj_mul, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  norm_cast

theorem sum_norm_sq_unitary_conj (k X : Matrix (Fin n) (Fin n) 𝕜) (hk : kᴴ * k = 1) :
    ∑ a, ∑ b, ‖(k * X * kᴴ) a b‖ ^ 2 = ∑ a, ∑ b, ‖X a b‖ ^ 2 := by
  rw [sum_norm_sq_eq_re_trace, sum_norm_sq_eq_re_trace]
  have e : (k * X * kᴴ)ᴴ * (k * X * kᴴ) = k * (Xᴴ * X) * kᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc kᴴ k, hk, Matrix.one_mul]
  rw [e, trace_mul_comm, ← Matrix.mul_assoc, hk, Matrix.one_mul]

theorem comp_conj (k g : GL (Fin n) 𝕜) (hk : k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact 𝕜 (Fin n)) :
    ∑ a, ∑ b, ‖(k * g * k⁻¹).val a b - (1 : Matrix (Fin n) (Fin n) 𝕜) a b‖ ^ 2 =
      ∑ a, ∑ b, ‖g.val a b - (1 : Matrix (Fin n) (Fin n) 𝕜) a b‖ ^ 2 := by
  have a := AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 hk
  have i : (k⁻¹).val = k.valᴴ := by rw [← one_mul (k⁻¹).val, ← a, mul_assoc, k.mul_inv, mul_one]
  have e : (k * g * k⁻¹).val - 1 = k.val * (g.val - 1) * k.valᴴ := by
    rw [Units.val_mul, Units.val_mul, i, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mul_eq_one_comm.1 a]
  have := sum_norm_sq_unitary_conj k.val (g.val - 1) a
  rw [← e] at this
  simpa only [Matrix.sub_apply] using this

end uni

section gi0
variable {K : Type} [Field K] [NumberField K]
theorem range_near : ∃ ε > 0, ∀ p : Ent (AutomorphicRepresentationsGL.RP K) (AutomorphicRepresentationsGL.CP K) n, frb p < ε → p ∈ range (rI : ArchimedeanGL₃ K n → ArchimedeanMatrixAlgebra₂ K n) := by
  let O : Set (Ent (AutomorphicRepresentationsGL.RP K) (AutomorphicRepresentationsGL.CP K) n) :=
    (⋂ w, {p | (Matrix.of (p.1 w)).det ≠ 0}) ∩ ⋂ w, {p | (Matrix.of (p.2 w)).det ≠ 0}
  have hO : IsOpen O := (isOpen_iInter_of_finite fun w => isOpen_ne_fun
      (Continuous.matrix_det (continuous_matrix fun a b => ((continuous_apply b).comp ((continuous_apply a).comp ((continuous_apply w).comp continuous_fst))))) continuous_const).inter
    (isOpen_iInter_of_finite fun w => isOpen_ne_fun
      (Continuous.matrix_det (continuous_matrix fun a b => ((continuous_apply b).comp ((continuous_apply a).comp ((continuous_apply w).comp continuous_snd))))) continuous_const)
  have h1 : oE (AutomorphicRepresentationsGL.RP K) (AutomorphicRepresentationsGL.CP K) n ∈ O := by
    refine ⟨mem_iInter.2 fun w => ?_, mem_iInter.2 fun w => ?_⟩
    · change Matrix.det (1 : Matrix (Fin n) (Fin n) ℝ) ≠ 0; simp
    · change Matrix.det (1 : Matrix (Fin n) (Fin n) ℂ) ≠ 0; simp
  obtain ⟨ε, hε, h⟩ := exists_frobeniusDist_lt_mem_nhds (hO.mem_nhds h1)
  refine ⟨ε, hε, fun p hp => ?_⟩
  have hp := h p hp
  simp only [O, mem_inter_iff, mem_iInter, mem_setOf_eq] at hp
  have u1 : ∀ w, IsUnit (Matrix.of (p.1 w)) := fun w => (Matrix.isUnit_iff_isUnit_det _).2 (hp.1 w).isUnit
  have u2 : ∀ w, IsUnit (Matrix.of (p.2 w)) := fun w => (Matrix.isUnit_iff_isUnit_det _).2 (hp.2 w).isUnit
  exact ⟨(fun w => (u1 w).unit, fun w => (u2 w).unit),
    Prod.ext (funext fun w => (u1 w).unit_spec) (funext fun w => (u2 w).unit_spec)⟩

end gi0

section gi
open scoped Matrix.Norms.Operator
variable {K : Type} [Field K] [NumberField K]

def nI (x : ArchimedeanGL₃ K n) : ℝ := frb (rI x)

theorem continuous_rI₂ : Continuous (rI : ArchimedeanGL₃ K n → ArchimedeanMatrixAlgebra₂ K n) := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (AutomorphicRepresentationsGL.RP K) (AutomorphicRepresentationsGL.CP K) n).emb.continuous

theorem continuous_distToIdentity : Continuous (nI : ArchimedeanGL₃ K n → ℝ) := continuous_frobeniusDist.comp continuous_rI₂

theorem distToIdentity_nonneg (x : ArchimedeanGL₃ K n) : 0 ≤ nI x := frobeniusDist_nonneg _

theorem distToIdentity_one : nI (1 : ArchimedeanGL₃ K n) = 0 := by
  rw [nI, map_one]; exact frb_oE_eq_zero

theorem rI_uI_of_mem_range {M : ArchimedeanMatrixAlgebra₂ K n} (h : M ∈ range (rI : ArchimedeanGL₃ K n → ArchimedeanMatrixAlgebra₂ K n)) : rI (uI M) = M := by
  unfold uI; rw [dif_pos (show ∃ g, rI g = M from h)]; exact (show ∃ g, rI g = M from h).choose_spec

theorem exists_nI_lt_imp_mem_of_mem_nhds {A : Set (ArchimedeanGL₃ K n)} (hA : A ∈ 𝓝 1) : ∃ ε > 0, ∀ x, nI x < ε → x ∈ A := by
  rw [(LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (AutomorphicRepresentationsGL.RP K) (AutomorphicRepresentationsGL.CP K) n).emb.isInducing.nhds_eq_comap, Filter.mem_comap] at hA
  obtain ⟨t, ht, h⟩ := hA
  rw [map_one] at ht
  obtain ⟨ε, hε, h'⟩ := exists_frobeniusDist_lt_mem_nhds (W := AutomorphicRepresentationsGL.RP K) (W' := AutomorphicRepresentationsGL.CP K) (n := n) (s := t) ht
  exact ⟨ε, hε, fun x hx => h (h' _ hx)⟩

theorem exists_isCompact_nI_le : ∃ ε > 0, IsCompact {x : ArchimedeanGL₃ K n | nI x ≤ ε} := by
  obtain ⟨ε, hε, h⟩ := range_near (K := K) (n := n)
  refine ⟨min (ε / 2) 1, by positivity, ?_⟩
  have hc := isCompact_frobenius_sublevel (W := AutomorphicRepresentationsGL.RP K) (W' := AutomorphicRepresentationsGL.CP K) (n := n) (min_le_right (ε / 2) 1)
  refine (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (AutomorphicRepresentationsGL.RP K) (AutomorphicRepresentationsGL.CP K) n).emb.isInducing.isCompact_preimage' hc fun p hp => h p ?_
  exact lt_of_le_of_lt (le_trans hp (min_le_left _ _)) (by linarith)

theorem nI_conj_of_mem (x k : ArchimedeanGL₃ K n) (hk : k ∈ LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL K n) : nI (k * x * k⁻¹) = nI x := by
  simp only [LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL, Subgroup.mem_prod, Subgroup.mem_pi, Set.mem_univ, true_implies] at hk
  unfold nI frb
  congr 1
  · exact Finset.sum_congr rfl fun w _ => comp_conj (k.1 w) (x.1 w) (hk.1 w)
  · exact Finset.sum_congr rfl fun w _ => comp_conj (k.2 w) (x.2 w) (hk.2 w)

end gi

end IsobaricSumTheory.ConjInvariantDistance
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ContDiff Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory.SmoothBumpConjInvariant
open RankinSelbergTheory (G ArchimedeanGL₃ GF rI uI lc)
open IsobaricSumTheory.ConjInvariantDistance (Ent frb contDiff_frobeniusDist nI continuous_distToIdentity distToIdentity_nonneg exists_nI_lt_imp_mem_of_mem_nhds exists_isCompact_nI_le nI_conj_of_mem rI_uI_of_mem_range)

open scoped Matrix.Norms.Operator in
theorem contDiff_comp_frobenius_mul_left {W W' : Type} [Fintype W] [Fintype W'] {n : ℕ} (A : LocalHarmonicAnalysis.StrongMultiplicityOne₂.ArchimedeanMatrixAlgebra W W' n) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (c t : ℝ) :
    ContDiff ℝ ∞ (fun M : LocalHarmonicAnalysis.StrongMultiplicityOne₂.ArchimedeanMatrixAlgebra W W' n => ((c * (f (frb (A * M)) * t) : ℝ) : ℂ)) := by
  let L : LocalHarmonicAnalysis.StrongMultiplicityOne₂.ArchimedeanMatrixAlgebra W W' n →ₗ[ℝ] Ent W W' n :=
    { toFun := fun M => A * M
      map_add' := fun M M' => mul_add A M M'
      map_smul' := fun r M => mul_smul_comm r A M }
  have hL : ContDiff ℝ ∞ (LinearMap.toContinuousLinearMap L) := (LinearMap.toContinuousLinearMap L).contDiff
  exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul ((hf.comp (contDiff_frobeniusDist.comp hL)).mul contDiff_const))

theorem ind_cont {X : Type} [TopologicalSpace X] {s : Set X} (ho : IsOpen s) (hc : IsClosed s) :
    Continuous fun x => if x ∈ s then (1 : ℝ) else 0 := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ s
  · exact (continuousAt_const (y := (1 : ℝ))).congr
      (Filter.eventually_of_mem (ho.mem_nhds hx) fun y hy => by simp only [if_pos hy])
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (Filter.eventually_of_mem (hc.isOpen_compl.mem_nhds hx) fun y hy => by simp only [if_neg (show y ∉ s from hy)])

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem fin_sub {B : Set (GF K n)} (hB : B ∈ 𝓝 1) :
    ∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ (U : Set (GF K n)) ⊆ B ∧ U ≤ AutomorphicRepresentationsGL.Loc.Kf K (Fin n) ∧
      ∀ k ∈ AutomorphicRepresentationsGL.Loc.Kf K (Fin n), ∀ u ∈ U, k * u * k⁻¹ ∈ U := by
  obtain ⟨J, hJo, hJc, hJB⟩ := LocalHarmonicAnalysis.NumberFieldFlath.locallyProfinite_GL_finiteAdeles (K := K) (n := n) (B ∩ (AutomorphicRepresentationsGL.Loc.Kf K (Fin n) : Set (GF K n)))
    (inter_mem hB (LocalHarmonicAnalysis.NumberFieldFlath.Kf_open.mem_nhds (one_mem _)))
  have : CompactSpace (AutomorphicRepresentationsGL.Loc.Kf K (Fin n)) := isCompact_iff_compactSpace.1 AutomorphicRepresentationsGL.Loc.Kf_compact
  let J' : Subgroup (AutomorphicRepresentationsGL.Loc.Kf K (Fin n)) := J.subgroupOf (AutomorphicRepresentationsGL.Loc.Kf K (Fin n))
  have hJ'o : IsOpen (J' : Set (AutomorphicRepresentationsGL.Loc.Kf K (Fin n))) := hJo.preimage continuous_subtype_val
  have hJ'c : IsClopen (J' : Set (AutomorphicRepresentationsGL.Loc.Kf K (Fin n))) := ⟨J'.isClosed_of_isOpen hJ'o, hJ'o⟩
  obtain ⟨H, hH⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one hJ'c (one_mem J')
  refine ⟨H.toSubgroup.map (AutomorphicRepresentationsGL.Loc.Kf K (Fin n)).subtype, ?_, ?_, ?_, ?_⟩
  · rw [Subgroup.coe_map, Subgroup.coe_subtype]
    exact LocalHarmonicAnalysis.NumberFieldFlath.Kf_open.isOpenMap_subtype_val _ H.toOpenSubgroup.isOpen
  · rintro _ ⟨x, hx, rfl⟩
    exact (hJB (Subgroup.mem_subgroupOf.1 (hH hx))).1
  · rintro _ ⟨x, hx, rfl⟩
    exact x.2
  · rintro k hk _ ⟨x, hx, rfl⟩
    exact ⟨_, H.isNormal'.conj_mem x hx ⟨k, hk⟩, by simp⟩

def unnormalizedBump (δ : ℝ) (U : Subgroup (GF K n)) (g : G K n) : ℝ :=
  Real.smoothTransition (δ - nI g.1) * (if g.2 ∈ U then 1 else 0)

def eta (c δ : ℝ) (U : Subgroup (GF K n)) (g : G K n) : ℂ := ((c * unnormalizedBump δ U g : ℝ) : ℂ)

theorem unnormalizedBump_nonneg (δ : ℝ) (U : Subgroup (GF K n)) (g : G K n) : 0 ≤ unnormalizedBump δ U g := by
  unfold unnormalizedBump; split_ifs <;> simp [Real.smoothTransition.nonneg]

theorem lt_and_mem_of_unnormalizedBump_ne_zero {δ : ℝ} {U : Subgroup (GF K n)} {g : G K n} (h : unnormalizedBump δ U g ≠ 0) : nI g.1 < δ ∧ g.2 ∈ U := by
  unfold unnormalizedBump at h
  split_ifs at h with hu
  · refine ⟨?_, hu⟩
    by_contra hle
    exact h (by rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul])
  · simp at h

theorem continuous_unnormalizedBump {δ : ℝ} {U : Subgroup (GF K n)} (hU : IsOpen (U : Set (GF K n))) : Continuous (unnormalizedBump δ U) :=
  ((Real.smoothTransition.contDiff (n := 0)).continuous.comp (continuous_const.sub (continuous_distToIdentity.comp continuous_fst))).mul
    ((ind_cont hU (U.isClosed_of_isOpen hU)).comp continuous_snd)

theorem eta_fix {c δ : ℝ} {U : Subgroup (GF K n)} {u : GF K n} (hu : u ∈ U) (g : G K n) :
    eta c δ U (g * (1, u)) = eta c δ U g := by
  simp only [eta, unnormalizedBump, Prod.fst_mul, Prod.snd_mul, mul_one, U.mul_mem_cancel_right hu]

theorem eta_conj {c δ : ℝ} {U : Subgroup (GF K n)} (hU : ∀ k ∈ AutomorphicRepresentationsGL.Loc.Kf K (Fin n), ∀ u ∈ U, k * u * k⁻¹ ∈ U)
    {k : G K n} (hk : k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) (g : G K n) : eta c δ U (k * g * k⁻¹) = eta c δ U g := by
  obtain ⟨h1, h2⟩ := LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.1 hk
  have e : (k.2 * g.2 * k.2⁻¹ ∈ U) ↔ g.2 ∈ U :=
    ⟨fun h => by simpa [mul_assoc] using hU _ (inv_mem h2) _ h, hU _ h2 _⟩
  have e1 : (k * g * k⁻¹).1 = k.1 * g.1 * k.1⁻¹ := rfl
  have e2 : (k * g * k⁻¹).2 = k.2 * g.2 * k.2⁻¹ := rfl
  simp only [eta, unnormalizedBump, e1, e2, nI_conj_of_mem _ _ h1, e]

end IsobaricSumTheory.SmoothBumpConjInvariant

namespace IsobaricSumTheory
open RankinSelbergTheory (G ArchimedeanGL₃ GF rI uI lc)
open IsobaricSumTheory.ConjInvariantDistance (nI continuous_distToIdentity distToIdentity_nonneg exists_nI_lt_imp_mem_of_mem_nhds exists_isCompact_nI_le rI_uI_of_mem_range distToIdentity_one)
open IsobaricSumTheory.SmoothBumpConjInvariant (eta unnormalizedBump unnormalizedBump_nonneg lt_and_mem_of_unnormalizedBump_ne_zero continuous_unnormalizedBump contDiff_comp_frobenius_mul_left fin_sub eta_fix eta_conj)

open scoped Matrix.Norms.Operator in
theorem bump_main : IsobaricSumTheory.Bump := by
  intro _ K _ _ n V hV
  have hV' : {h : G K n | h⁻¹ ∈ V} ∈ 𝓝 ((1 : ArchimedeanGL₃ K n), (1 : GF K n)) := by
    have := (continuous_inv (G := G K n)).tendsto 1
    rw [inv_one] at this
    exact this hV
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hV'
  obtain ⟨ε₁, hε₁, hA'⟩ := exists_nI_lt_imp_mem_of_mem_nhds hA
  obtain ⟨ε₂, hε₂, hC⟩ := exists_isCompact_nI_le (K := K) (n := n)
  obtain ⟨U, hUo, hUB, hUK, hUn⟩ := fin_sub hB
  have hδ0 : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  let S : Set (G K n) := {x : ArchimedeanGL₃ K n | nI x ≤ min ε₁ ε₂} ×ˢ (U : Set (GF K n))
  have hSc : IsCompact S := (hC.of_isClosed_subset (isClosed_le continuous_distToIdentity continuous_const)
      fun x (hx : nI x ≤ min ε₁ ε₂) => show nI x ≤ ε₂ from le_trans hx (min_le_right _ _)).prod
    (AutomorphicRepresentationsGL.Loc.Kf_compact.of_isClosed_subset (U.isClosed_of_isOpen hUo) hUK)
  have hSk : IsClosed S := (isClosed_le continuous_distToIdentity continuous_const).prod (U.isClosed_of_isOpen hUo)
  have hS : ∀ g, unnormalizedBump (min ε₁ ε₂) U g ≠ 0 → g ∈ S := fun g h => ⟨(lt_and_mem_of_unnormalizedBump_ne_zero h).1.le, (lt_and_mem_of_unnormalizedBump_ne_zero h).2⟩
  have cont := continuous_unnormalizedBump (δ := min ε₁ ε₂) hUo
  have cs : HasCompactSupport (fun y : G K n => unnormalizedBump (min ε₁ ε₂) U y⁻¹) :=
    HasCompactSupport.intro' hSc.inv hSk.inv fun y hy => by
      by_contra h
      exact hy (Set.mem_inv.2 (hS _ h))
  have pos1 : unnormalizedBump (min ε₁ ε₂) U (1 : G K n)⁻¹ ≠ 0 := by
    rw [inv_one]
    simp [unnormalizedBump, distToIdentity_one, (Real.smoothTransition.pos_of_pos hδ0).ne']
  have hI : 0 < ∫ y, unnormalizedBump (min ε₁ ε₂) U y⁻¹ ∂muG K n := by
    unfold muG
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (cont.comp continuous_inv) cs
      (fun y => unnormalizedBump_nonneg _ _ _) pos1
  refine ⟨eta (∫ y, unnormalizedBump (min ε₁ ε₂) U y⁻¹ ∂muG K n)⁻¹ (min ε₁ ε₂) U,
    ⟨fun g => ?_, ⟨U, hUo, fun u hu g => eta_fix hu g⟩, ?_⟩, fun k hk g => eta_conj hUn hk g, fun g => ?_, ?_,
    fun g hg => ?_⟩
  · refine (contDiff_comp_frobenius_mul_left (rI g.1) (fun t => Real.smoothTransition (min ε₁ ε₂ - t))
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)) (∫ y, unnormalizedBump (min ε₁ ε₂) U y⁻¹ ∂muG K n)⁻¹
      (if g.2 ∈ U then 1 else 0)).contDiffOn.congr fun M hM => ?_
    simp only [RankinSelbergTheory.lc, eta, unnormalizedBump, Prod.fst_mul, Prod.snd_mul, mul_one, IsobaricSumTheory.ConjInvariantDistance.nI, map_mul, rI_uI_of_mem_range hM]
  · refine HasCompactSupport.intro' hSc hSk fun g hg => ?_
    have : unnormalizedBump (min ε₁ ε₂) U g = 0 := by
      by_contra h
      exact hg (hS g h)
    simp [eta, this]
  · refine ⟨?_, by simp [eta]⟩
    simp only [eta, Complex.ofReal_re]
    exact mul_nonneg (inv_nonneg.2 hI.le) (unnormalizedBump_nonneg _ _ _)
  · simp only [eta]
    rw [integral_complex_ofReal, integral_const_mul, inv_mul_cancel₀ hI.ne', Complex.ofReal_one]
  · have h0 : unnormalizedBump (min ε₁ ε₂) U g⁻¹ ≠ 0 := fun h => hg (by simp [eta, h])
    obtain ⟨h1, h2⟩ := lt_and_mem_of_unnormalizedBump_ne_zero h0
    have : g⁻¹ ∈ A ×ˢ B := ⟨hA' _ (lt_of_lt_of_le h1 (min_le_left _ _)), hUB h2⟩
    simpa using hAB this

end IsobaricSumTheory
end
end
