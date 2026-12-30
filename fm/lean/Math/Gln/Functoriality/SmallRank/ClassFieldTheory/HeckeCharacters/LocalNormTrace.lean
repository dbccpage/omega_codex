import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.ClassGroupAndUnits
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv toV)
section pi
variable {R T : Type} [Field R] [Fintype T] {S : T → Type} [∀ t, CommRing (S t)] [∀ t, Algebra R (S t)]
  [∀ t, Module.Finite R (S t)]
theorem leftMulMatrix_pi_eq_blockDiagonal₂ [DecidableEq T] (x : ∀ t, S t) :
    Algebra.leftMulMatrix (Pi.basis fun t => Module.finBasis R (S t)) x =
      blockDiagonal' fun t => Algebra.leftMulMatrix (Module.finBasis R (S t)) (x t) := by
  ext ⟨s, i⟩ ⟨t, j⟩
  rw [Algebra.leftMulMatrix_eq_repr_mul, Pi.basis_repr, Pi.basis_apply, blockDiagonal'_apply']
  split_ifs with h
  · subst h; simp [Algebra.leftMulMatrix_eq_repr_mul]
  · simp [Pi.single_eq_of_ne h]
theorem trace_pi (x : ∀ t, S t) : Algebra.trace R _ x = ∑ t, Algebra.trace R _ (x t) := by
  classical
  rw [Algebra.trace_eq_matrix_trace (Pi.basis fun t => Module.finBasis R (S t)), leftMulMatrix_pi_eq_blockDiagonal₂, trace_blockDiagonal']
  simp only [← Algebra.trace_eq_matrix_trace]
theorem norm_pi (x : ∀ t, S t) : Algebra.norm R x = ∏ t, Algebra.norm R (x t) := by
  classical
  let _ : LinearOrder T := LinearOrder.lift' _ (Fintype.equivFin T).injective
  rw [Algebra.norm_eq_matrix_det (Pi.basis fun t => Module.finBasis R (S t)), leftMulMatrix_pi_eq_blockDiagonal₂,
    (blockTriangular_blockDiagonal' _).det_fintype]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Algebra.norm_eq_matrix_det (Module.finBasis R (S t)), ← det_submatrix_equiv_self (Equiv.sigmaSubtype t).symm]
  congr 1
  ext i j
  exact blockDiagonal'_apply_eq (fun t => Algebra.leftMulMatrix (Module.finBasis R (S t)) (x t)) t i j
end pi
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {v : Pl K}
theorem exists_den' {a : L} (h : ∀ w : Pl L, w.asIdeal.under (𝓞 K) = v.asIdeal → ‖toV w a‖ ≤ 1) :
    ∃ d : 𝓞 K, d ∉ v.asIdeal ∧ ∃ c : 𝓞 L, (c : L) = algebraMap K L d * a := by
  classical
  have : ∀ w : Pl L, ∃ d : 𝓞 K, d ∉ v.asIdeal ∧ ‖toV w (algebraMap K L d)‖ * ‖toV w a‖ ≤ 1 := fun w => by
    by_cases e : w.asIdeal.under (𝓞 K) = v.asIdeal
    · exact ⟨1, v.isPrime.one_notMem, by simpa using h w e⟩
    have := w.isMaximal
    have m : (w.asIdeal.under (𝓞 K)).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal _
    obtain ⟨d, d1, d2⟩ := SetLike.not_le_iff_exists.1 fun l => e (m.eq_of_le v.isPrime.ne_top l)
    have h1 := (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ (v := w) (algebraMap (𝓞 K) (𝓞 L) d)).2 d1
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h1).mul_const ‖toV w a‖
    rw [zero_mul] at this
    obtain ⟨k, hk⟩ := (this.eventually (ge_mem_nhds one_pos)).exists
    exact ⟨d ^ k, fun a => d2 (v.isPrime.mem_of_pow_mem _ a), by
      rw [RingOfIntegers.coe_eq_algebraMap, map_pow, map_pow, map_pow, norm_pow]; exact hk⟩
  choose d d0 hd using this
  have i : ∀ (w : Pl L) (x : 𝓞 K), ‖toV w (algebraMap K L x)‖ ≤ 1 := fun w x =>
    SymplecticTransfer.norm_toCompletion_integer_le_one (v := w) (algebraMap (𝓞 K) (𝓞 L) x)
  let P := Set.Finite.toFinset (ev_int (algebraMap L (FiniteAdeles₄ L) a))
  refine ⟨∏ w ∈ P, d w, fun e => ?_, LocalHarmonicAnalysis.Red.int_of fun w => ?_⟩
  · have := v.isPrime
    obtain ⟨w, -, e⟩ := Ideal.IsPrime.prod_mem_iff.1 e
    exact d0 w e
  rw [map_mul, norm_mul]
  by_cases hw : w ∈ P
  · rw [← Finset.prod_erase_mul P d hw, RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul, map_mul, norm_mul, mul_assoc]
    exact mul_le_one₀ (i w _) (by positivity) (hd w)
  · exact mul_le_one₀ (i w _) (norm_nonneg _) (by
      by_contra e; exact hw ((Set.Finite.mem_toFinset _).2 e))
theorem coord_bd (l : L →ₗ[K] K) : ∃ C, ∀ a : L,
    (∀ w : Pl L, w.asIdeal.under (𝓞 K) = v.asIdeal → ‖toV w a‖ ≤ 1) → ‖toV v (l a)‖ ≤ C := by
  let b := RingOfIntegers.basis L
  refine ⟨∑ i, ‖toV v (l (b i))‖, fun a h => ?_⟩
  obtain ⟨d, d0, c, e⟩ := exists_den' h
  have d1 : ‖toV v (d : K)‖ = 1 := le_antisymm (SymplecticTransfer.norm_toCompletion_integer_le_one _) (not_lt.1 (mt (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ _).1 d0))
  have : l c = d * l a := by rw [e, ← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [← one_mul ‖_‖, ← d1, ← norm_mul, ← map_mul, ← this, ← b.sum_repr c, RingOfIntegers.coe_eq_algebraMap,
    map_sum, map_sum, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_zsmul, map_zsmul, map_zsmul, zsmul_eq_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)
variable (T : Finset (Pl L)) (hT : ∀ w, w ∈ T ↔ w.asIdeal.under (𝓞 K) = v.asIdeal)
  [∀ w : T, Algebra (Fv K v) (Fv L w.1)] (hc : ∀ w : T, Continuous (algebraMap (Fv K v) (Fv L w.1)))
  (he : ∀ (w : T) a, algebraMap (Fv K v) (Fv L w.1) (toV v a) = toV w.1 (algebraMap K L a))
include hT hc he
theorem exists_basis {n : Type} [Fintype n] (b : Module.Basis n K L) :
    ∃ β : Module.Basis n (Fv K v) (∀ w : T, Fv L w.1), ∀ i w, β i w = toV w.1 (b i) := by
  have cs : ∀ w : T, ContinuousSMul (Fv K v) (Fv L w.1) := fun w =>
    ⟨by simp only [Algebra.smul_def]; exact ((hc w).comp continuous_fst).mul continuous_snd⟩
  let Φ := Fintype.linearCombination (Fv K v) fun i (w : T) => toV w.1 (b i)
  have Φc : Continuous Φ := Φ.continuous_of_finiteDimensional
  have e : ∀ a : L, Φ (fun i => toV v (b.repr a i)) = fun w : T => toV w.1 a := fun a => funext fun w => by
    conv_rhs => rw [← b.sum_repr a]
    simp [Φ, Fintype.linearCombination_apply, Algebra.smul_def, he]
  have s : Function.Surjective Φ := by
    rw [← Set.range_eq_univ, ← Φ.coe_range, ← Φ.range.closed_of_finiteDimensional.closure_eq]
    refine Set.eq_univ_of_forall fun x => Metric.mem_closure_iff.2 fun ε hε => ?_
    classical
    obtain ⟨q, hq, -⟩ := SymplecticTransfer.IteratedFiniteDifferences.strong_approx (fun w => if h : w ∈ T then x ⟨w, h⟩ else 0)
      (T.eventually_cofinite_notMem.mono fun w h => by simp [h]) T (half_pos hε)
    refine ⟨_, ⟨_, e q⟩, (dist_pi_lt_iff hε).2 fun w => ?_⟩
    have := hq w.1 w.2
    rw [dif_pos w.2] at this
    rw [dist_eq_norm]; exact this.trans_lt (half_lt_self hε)
  have i : Function.Injective Φ := (injective_iff_map_eq_zero _).2 fun c h0 => funext fun i => by
    obtain ⟨C, hC⟩ := coord_bd (v := v) (b.coord i)
    have o : IsOpen {c | ∀ w, ‖Φ c w‖ ≤ 1} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun w => (SymplecticTransfer.isOpen_int w.1).preimage ((continuous_apply w).comp Φc)
    have k : ∀ c, (∀ w, ‖Φ c w‖ ≤ 1) → ‖c i‖ ≤ C := fun c h => by
      refine closure_minimal (t := {c : n → Fv K v | ‖c i‖ ≤ C}) ?_ (isClosed_le (by fun_prop) continuous_const)
        ((DenseRange.piMap fun _ : n => SymplecticTransfer.denseRange_toCompletion₃ v).open_subset_closure_inter o h)
      rintro _ ⟨h, q, rfl⟩
      have e' := e (b.equivFun.symm q)
      simp only [← b.equivFun_apply, LinearEquiv.apply_symm_apply] at e'
      have := hC (b.equivFun.symm q) fun w hw => (congrArg norm (congrFun e' ⟨w, (hT w).2 hw⟩)).ge.trans (h _)
      rwa [b.coord_apply, ← b.equivFun_apply, LinearEquiv.apply_symm_apply] at this
    by_contra z
    obtain ⟨t, ht⟩ := NormedField.exists_lt_norm (Fv K v) (C / ‖c i‖)
    have := k (t • c) fun w => by simp [h0]
    rw [Pi.smul_apply, norm_smul, ← le_div_iff₀ (norm_pos_iff.2 z)] at this
    exact this.not_gt ht
  classical
  exact ⟨Module.Basis.ofEquivFun (LinearEquiv.ofBijective Φ ⟨i, s⟩).symm, fun i w => by
    rw [Module.Basis.coe_ofEquivFun]
    exact congrFun ((Fintype.linearCombination_apply_single _ _ i 1).trans (one_smul _ _)) w⟩
theorem exists_basis_leftMulMatrix_local {n : Type} [Fintype n] [DecidableEq n] (b : Module.Basis n K L) :
    ∃ β : Module.Basis n (Fv K v) (∀ w : T, Fv L w.1), ∀ a : L,
      Algebra.leftMulMatrix β (fun w => toV w.1 a) = (Algebra.leftMulMatrix b a).map (toV v) := by
  obtain ⟨β, h⟩ := exists_basis T hT hc he b
  refine ⟨β, fun a => Matrix.ext fun i j => ?_⟩
  rw [Algebra.leftMulMatrix_eq_repr_mul, map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  have : (fun w : T => toV w.1 a) * β j = ∑ i, toV v (b.repr (a * b j) i) • β i := funext fun w => by
    rw [Pi.mul_apply, h, ← map_mul]
    conv_lhs => rw [← b.sum_repr (a * b j)]
    simp [h, Algebra.smul_def, he]
  rw [this, β.repr_sum_self]
theorem fin_loc (w : T) : Module.Finite (Fv K v) (Fv L w.1) := by
  obtain ⟨β, -⟩ := exists_basis T hT hc he (Module.finBasis K L)
  have := Module.Finite.of_basis β
  exact .of_surjective (LinearMap.proj (φ := fun w : T => Fv L w.1) w) (Function.surjective_eval w)
theorem norm_eq_prod_loc (a : L) : toV v (Algebra.norm K a) = ∏ w : T, Algebra.norm (Fv K v) (toV w.1 a) := by
  obtain ⟨β, h⟩ := exists_basis_leftMulMatrix_local T hT hc he (Module.finBasis K L)
  have := fin_loc T hT hc he
  rw [← norm_pi fun w : T => toV w.1 a, Algebra.norm_eq_matrix_det β, h,
    Algebra.norm_eq_matrix_det (Module.finBasis K L), RingHom.map_det]; rfl
theorem trace_eq_sum_loc (a : L) :
    toV v (Algebra.trace K L a) = ∑ w : T, Algebra.trace (Fv K v) _ (toV w.1 a) := by
  obtain ⟨β, h⟩ := exists_basis_leftMulMatrix_local T hT hc he (Module.finBasis K L)
  have := fin_loc T hT hc he
  rw [← trace_pi fun w : T => toV w.1 a, Algebra.trace_eq_matrix_trace β, h,
    Algebra.trace_eq_matrix_trace (Module.finBasis K L), AddMonoidHom.map_trace]
end AutomorphicRepresentationsGL
