import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.SubfieldCoordinates
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology
open ArtinSoluble.Z.K (psi)
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈ isCompact_integral_finiteAdeles isOpen_integral_finiteAdeles₂ tendsto_factorial of_alg_mem alg_mem psi_spec eQ)
open ArtinSoluble.X.Katz ArtinSoluble.X.Katz.MatrixCoordinates₂
open ArtinGalois.Z (FiniteAdeles₈)

namespace ArtinAllFieldsLemmas.AdelicTracePairing

variable (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem small {U : Set (FiniteAdeles₈ K)} (hU : U ∈ 𝓝 0) :
    ∃ V ∈ 𝓝 (0 : FiniteAdeles₈ k), ∀ x : k, algebraMap k (FiniteAdeles₈ k) x ∈ V → algebraMap K (FiniteAdeles₈ K) (algebraMap k K x) ∈ U := by
  have h : ∀ᶠ a in 𝓝 (0 : FiniteAdeles₈ K), ∀ s ∈ (integralFiniteAdeles₈ K : Set (FiniteAdeles₈ K)), a * s ∈ U :=
    (isCompact_integral_finiteAdeles (k := K)).eventually_forall_of_forall_eventually fun s _ =>
      continuous_mul.tendsto' ((0 : FiniteAdeles₈ K), s) 0 (zero_mul _) hU
  obtain ⟨j, hj⟩ := (tendsto_factorial.eventually h).exists
  have hm : ((j.factorial : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
  refine ⟨(fun z => algebraMap k (FiniteAdeles₈ k) ((j.factorial : k)⁻¹) * z) ⁻¹' (integralFiniteAdeles₈ k : Set (FiniteAdeles₈ k)),
    (isOpen_integral_finiteAdeles₂.preimage (continuous_const_mul _)).mem_nhds (by simp), fun x hx => ?_⟩
  rw [Set.mem_preimage, ← map_mul, SetLike.mem_coe] at hx
  obtain ⟨a, e⟩ := of_alg_mem hx
  rw [eq_inv_mul_iff_mul_eq₀ hm] at e
  rw [← e, map_mul, map_natCast, map_mul, map_natCast]
  exact hj _ (alg_mem (k := K) (algebraMap (𝓞 k) (𝓞 K) a))

theorem exists_up : ∃ f : FiniteAdeles₈ k →+ FiniteAdeles₈ K, Continuous f ∧
    ∀ x : k, f (algebraMap k _ x) = algebraMap K _ (algebraMap k K x) := by
  letI uk : UniformSpace (FiniteAdeles₈ k) := IsTopologicalAddGroup.rightUniformSpace (FiniteAdeles₈ k)
  haveI : IsUniformAddGroup (FiniteAdeles₈ k) := isUniformAddGroup_of_addCommGroup
  letI uK : UniformSpace (FiniteAdeles₈ K) := IsTopologicalAddGroup.rightUniformSpace (FiniteAdeles₈ K)
  haveI : IsUniformAddGroup (FiniteAdeles₈ K) := isUniformAddGroup_of_addCommGroup
  haveI : WeaklyLocallyCompactSpace (FiniteAdeles₈ K) := ⟨fun x => ⟨(fun y => y - x) ⁻¹' (integralFiniteAdeles₈ K : Set (FiniteAdeles₈ K)), by
    have := (Homeomorph.addRight (-x)).isCompact_preimage.2 (isCompact_integral_finiteAdeles (k := K))
    simpa [sub_eq_add_neg] using this,
    (isOpen_integral_finiteAdeles₂.preimage (continuous_sub_right x)).mem_nhds (by simp)⟩⟩
  haveI : CompleteSpace (FiniteAdeles₈ K) := CompatibilityTheory.IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace
  letI : UniformSpace k := UniformSpace.comap (algebraMap k (FiniteAdeles₈ k)) uk
  have hi : IsUniformInducing (algebraMap k (FiniteAdeles₈ k)) := ⟨rfl⟩
  haveI : IsUniformAddGroup k := hi.isUniformAddGroup (algebraMap k (FiniteAdeles₈ k))
  have hd : DenseRange (algebraMap k (FiniteAdeles₈ k)) := ArtinSoluble.Z.K.denseRange_algebraMap
  let g : k →+ FiniteAdeles₈ K := ((algebraMap K (FiniteAdeles₈ K)).comp (algebraMap k K)).toAddMonoidHom
  have hg : Continuous g := continuous_of_continuousAt_zero g (by
    rw [ContinuousAt, map_zero]
    intro U hU
    obtain ⟨V, hV, h⟩ := small k K hU
    rw [hi.isInducing.nhds_eq_comap, map_zero]
    exact ⟨V, hV, h⟩)
  have hu := uniformContinuous_addMonoidHom_of_continuous hg
  let f := (hi.isDenseInducing hd).extend g
  have hf : Continuous f := (uniformContinuous_uniformly_extend hi hd hu).continuous
  have he : ∀ x : k, f (algebraMap k _ x) = g x := fun x => uniformly_extend_of_ind hi hd hu x
  refine ⟨AddMonoidHom.mk' f fun a b => ?_, hf, he⟩
  refine hd.induction_on₂ (isClosed_eq (hf.comp continuous_add) ((hf.comp continuous_fst).add (hf.comp continuous_snd)))
    (fun x y => ?_) a b
  rw [← map_add, he, he, he, map_add]

theorem up_spec : Continuous (up k K) ∧ ∀ x : k, up k K (algebraMap k _ x) = algebraMap K _ (algebraMap k K x) :=
  Classical.epsilon_spec (exists_up k K)

variable {k K} {n : Type} [Fintype n] [DecidableEq n] {N : ℕ}

theorem continuous_lin (b : Module.Basis n k (SquareMatrix₂ N K)) : Continuous (lin b) := by
  change Continuous fun x : n → FiniteAdeles₈ k => ∑ i, up k K (x i) • (b i).map (algebraMap K (FiniteAdeles₈ K))
  exact continuous_finsetSum _ fun i _ => (((up_spec k K).1.comp (continuous_apply i)).smul continuous_const)

theorem lin_alg (b : Module.Basis n k (SquareMatrix₂ N K)) (x : n → k) :
    lin b (fun i => algebraMap k _ (x i)) = (∑ i, x i • b i).map (algebraMap K (FiniteAdeles₈ K)) := by
  change (∑ i, up k K (algebraMap k _ (x i)) • (b i).map (algebraMap K (FiniteAdeles₈ K))) = _
  refine Matrix.ext fun r s => ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_sum, (up_spec k K).2]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul]

theorem psi_alg (B : Bases k K n N) (u l : n → k) :
    psi K (lin B.d (fun i => algebraMap k _ (u i)) * lin B.b (fun i => algebraMap k _ (l i))).trace
      = psi k ((fun i => algebraMap k (FiniteAdeles₈ k) (u i)) ⬝ᵥ fun i => algebraMap k (FiniteAdeles₈ k) (l i)) := by
  have e : Algebra.trace k K ((∑ i, u i • B.d i) * ∑ j, l j • B.b j).trace = u ⬝ᵥ l := by
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul,
      map_sum, map_smul, B.dual, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, dotProduct]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [lin_alg, lin_alg, ← Matrix.map_mul, ← AddMonoidHom.map_trace,
    show ((fun i => algebraMap k (FiniteAdeles₈ k) (u i)) ⬝ᵥ fun i => algebraMap k (FiniteAdeles₈ k) (l i)) = algebraMap k (FiniteAdeles₈ k) (u ⬝ᵥ l) from
      (RingHom.map_dotProduct _ u l).symm, psi_spec.2, psi_spec.2,
    ← Algebra.trace_trace (R := ℚ) (S := k) (T := K), e]

theorem denseRange_pi : DenseRange fun (x : n → k) (i : n) => algebraMap k (FiniteAdeles₈ k) (x i) :=
  DenseRange.piMap fun _ => ArtinSoluble.Z.K.denseRange_algebraMap

end ArtinAllFieldsLemmas.AdelicTracePairing

open ArtinAllFieldsLemmas.AdelicTracePairing in
theorem ArtinAllFieldsProofs.Z.X.headPsiLin_holds : ArtinAllFieldsProofs.Z.X.HeadPsiLin := by
  unfold ArtinAllFieldsProofs.Z.X.HeadPsiLin
  intro k K n _ _ _ _ _ _ _ N B u l
  have hc : Continuous fun z : (n → FiniteAdeles₈ k) × (n → FiniteAdeles₈ k) => psi K (lin B.d z.1 * lin B.b z.2).trace :=
    ArtinSoluble.Z.K.Ad.continuous_psi.comp (((continuous_lin B.d).comp continuous_fst).matrix_mul
      ((continuous_lin B.b).comp continuous_snd)).matrix_trace
  refine (denseRange_pi (k := k) (n := n)).induction_on₂ (isClosed_eq hc
    (ArtinSoluble.Z.K.Ad.continuous_psi.comp (continuous_fst.dotProduct continuous_snd))) (fun x y => ?_) u l
  exact psi_alg B x y
