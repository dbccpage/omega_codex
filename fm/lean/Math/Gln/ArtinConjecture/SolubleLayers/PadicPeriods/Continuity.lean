import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Hodge
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
import Gln.Functoriality.SmallRank.ClassFieldTheory.LocallyAlgebraic.CharacterPeriods
noncomputable section
namespace ArtinSoluble
open Filter Topology IsLocalRing
open PadicHodge (Qp)
variable {p : ℕ} [hp : Fact p.Prime] {T : Type} [TopologicalSpace T]

theorem P.jacobson_pow (n : ℕ) : Ring.jacobson ℤ_[p] ^ n = .span {(p : ℤ_[p]) ^ n} := by
  rw [ringJacobson_eq_maximalIdeal, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow]

theorem IsCont.restrict_padic {A B X : Type} [CommRing A] [IsNoetherianRing A] [Algebra ℤ_[p] A] [CommRing B]
    [Algebra ℤ_[p] B] [AddCommGroup X] [Module A X] [Module ℤ_[p] X] [IsScalarTower ℤ_[p] A X] {h : T → X}
    (c : IsCont A h) (f : A →ₐ[ℤ_[p]] B) [Module.Finite ℤ_[p] f.range] (k : ∀ r, f r = 0 → ∀ x : X, r • x = 0) :
    IsCont ℤ_[p] h := by
  obtain ⟨N, fg, m, c⟩ := c
  have : Module.Finite ℤ_[p] (A ⧸ RingHom.ker f) := .equiv (Ideal.quotientKerEquivRange f).symm.toLinearEquiv
  refine ⟨N.restrictScalars _, ?_, m, fun n t => ?_⟩
  · have t : Module.IsTorsionBySet A N (RingHom.ker f) := fun x r => Subtype.ext (k r r.2 x)
    let _ := t.module
    have := Module.Finite.iff_fg.2 fg
    have := Module.Finite.of_restrictScalars_finite A (A ⧸ RingHom.ker f) N
    exact Module.Finite.iff_fg.1 (Module.Finite.trans (R := ℤ_[p]) (A ⧸ RingHom.ker f) N)
  obtain ⟨j, hj⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := Ring.jacobson A)
    (J := .span {(p : A) ^ n} ⊔ RingHom.ker f) (by
      rw [Ideal.radical_eq_sInf]
      refine le_sInf fun Q ⟨le, hQ⟩ => ?_
      have : Module.Finite ℤ_[p] (A ⧸ Q) := .of_surjective
        (Ideal.Quotient.factorₐ ℤ_[p] (le_sup_right.trans le)).toLinearMap (Ideal.Quotient.factor_surjective (le_sup_right.trans le))
      have e := (maximalIdeal.isMaximal ℤ_[p]).eq_of_le (RingHom.ker_ne_top (Algebra.algebraMap _ (A ⧸ Q))) (by
        rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (hQ.mem_of_pow_mem n (le (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))))
      have := (Ideal.bot_quotient_isMaximal_iff Q).1 (CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := ℤ_[p]) ⊥
        (show (RingHom.ker _).IsMaximal from e ▸ inferInstance))
      exact Ring.jacobson_le_of_isMaximal Q) (IsNoetherian.noetherian _)
  refine (c j t).mono fun _ h => Submodule.smul_induction_on h (fun r hr x hx => ?_) fun _ _ => add_mem
  obtain ⟨a, b, hb, rfl⟩ := Ideal.mem_span_singleton_sup.1 (hj hr)
  rw [add_smul, k b hb, add_zero, mul_comm, mul_smul, ← map_natCast (Algebra.algebraMap ℤ_[p] A), ← map_pow,
    algebraMap_smul, P.jacobson_pow]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) (N.smul_mem a hx)

namespace P

theorem norm_padicInt_smul (z : ℤ_[p]) (x : Qp p) : ‖z • x‖ = ‖z‖ * ‖x‖ := by
  rw [← algebraMap_smul ℚ_[p], norm_smul]; rfl

theorem continuous_of_isCont {f : T → Qp p} (h : IsCont ℤ_[p] f) : Continuous f := by
  obtain ⟨_, ⟨s, rfl⟩, -, c⟩ := h
  refine continuous_iff_continuousAt.2 fun t => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
    (PadicInt.mem_nonunits.1 (PadicInt.p_nonunit (p := p)))).mul_const (∑ x ∈ s, ‖x‖)).eventually_lt_const
    (u := ε) (by simpa)).exists
  refine (c n t).mono fun u h => ?_
  rw [jacobson_pow, Submodule.ideal_span_singleton_smul] at h
  obtain ⟨y, hy, (e : (p : ℤ_[p]) ^ n • y = _)⟩ := h
  obtain ⟨a, -, rfl⟩ := Submodule.mem_span_finset.1 hy
  rw [dist_eq_norm, ← e, norm_padicInt_smul, norm_pow]
  exact (mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun x _ =>
    (norm_padicInt_smul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _) (a x).2)) (by positivity)).trans_lt hn

theorem isCont_of_mem [CompactSpace T] (E : Submodule ℚ_[p] (Qp p)) [FiniteDimensional ℚ_[p] E] {f : T → Qp p}
    (c : Continuous f) (m : ∀ t, f t ∈ E) : IsCont ℤ_[p] f := by
  have one : ∀ g : T → ℚ_[p], Continuous g → IsCont ℤ_[p] g := fun g c => by
    obtain ⟨M, M0, hM⟩ := (isCompact_range c).isBounded.exists_pos_norm_le
    obtain ⟨d, hd⟩ := NormedField.exists_lt_norm ℚ_[p] M
    have := IsCont.padic (A := ℤ_[p]) PadicInt.p_nonunit (.id _) (f := fun t => ⟨g t / d, by
      rw [norm_div]; exact div_le_one_of_le₀ ((hM _ ⟨t, rfl⟩).trans hd.le) (norm_nonneg _)⟩) (continuous_induced_rng.2 (c.div_const d))
    exact ((this.algebraMap ℚ_[p]).mul (.const d)).congr fun t => div_mul_cancel₀ _ (norm_pos_iff.1 (M0.trans hd))
  let b := Module.finBasis ℚ_[p] E
  exact ((IsCont.sum Finset.univ fun i _ => (one _ ((b.coord i).continuous_of_finiteDimensional.comp
    (c.subtype_mk m))).smul (.const (b i))).map (E.subtype.restrictScalars _)).congr
      fun t => congrArg Subtype.val (b.sum_repr ⟨f t, m t⟩)

theorem exists_fg (E : IntermediateField ℚ_[p] (Qp p)) [h : FiniteDimensional ℚ_[p] E] :
    ∃ N : Submodule ℤ_[p] (Qp p), N.FG ∧ ∀ x ∈ E, ‖x‖ ≤ 1 → x ∈ N := by
  have : FiniteDimensional ℚ_[p] E.toSubmodule := h
  have := FiniteDimensional.proper ℚ_[p] E.toSubmodule
  obtain ⟨N, fg, m, -⟩ := isCont_of_mem E.toSubmodule (f := fun t : Metric.closedBall (0 : E.toSubmodule) 1 => t.1.1)
    (by fun_prop) fun t => t.1.2
  exact ⟨N, fg, fun x a b => m ⟨⟨x, a⟩, mem_closedBall_zero_iff.2 b⟩⟩

variable (p) in
theorem exists_cover : ∃ (ι : Type) (_ : Countable ι) (E : ι → Submodule ℚ_[p] (Qp p)),
    (∀ i, FiniteDimensional ℚ_[p] (E i)) ∧ ∀ x, ∃ i, x ∈ E i := by
  let j := (IsAlgClosed.lift : CharactersWithLocalConditions.Qb →ₐ[ℚ] Qp p).toRingHom
  have : Countable CharactersWithLocalConditions.Qb := Set.countable_univ_iff.1
    ((Algebraic.countable ℚ CharactersWithLocalConditions.Qb).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
  refine ⟨Finset CharactersWithLocalConditions.Qb, inferInstance, fun s => (IntermediateField.adjoin ℚ_[p] (j '' s)).toSubmodule,
    fun s => IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun x => ?_⟩
  obtain ⟨O, o, hO⟩ := (((PadicHodge.trans p).inj j).2.1.isClosedEmbedding ((PadicHodge.trans p).inj j).1).isOpen_iff.1
    (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) x)
  obtain ⟨N, f, h⟩ := (krullTopology_mem_nhds_one_iff ℚ CharactersWithLocalConditions.Qb O).1 (o.mem_nhds (by simpa using hO.ge (Subgroup.one_mem _)))
  obtain ⟨s, rfl⟩ := N.essFiniteType_iff.1 inferInstance
  exact ⟨s, (InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.adjoin ℚ_[p] (j '' s))).le fun g =>
    hO.le (h fun y => (IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ (PadicHodge.res j g)).2 (fun a ha =>
      j.injective ((PadicHodge.res_spec j g a).trans (g.2 ⟨_, IntermediateField.subset_adjoin _ _ ⟨a, ha, rfl⟩⟩))) y y.2)⟩

variable {G U : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [AddCommGroup U]
  [Module (Qp p) U] [Module ℤ_[p] U] [IsScalarTower ℤ_[p] (Qp p) U]

theorem continuous_dual {f : T → U} (h : IsCont ℤ_[p] f) (φ : Module.Dual (Qp p) U) : Continuous fun t => φ (f t) :=
  continuous_of_isCont (h.map (φ.restrictScalars _))

theorem isCont_cocycle [Module.Finite (Qp p) U] (ρ : G → Module.End (Qp p) U) {c : G → U}
    (mul : ∀ a b, c (a * b) = c a + ρ a (c b)) (h : ∀ φ : Module.Dual (Qp p) U, Continuous fun g => φ (c g)) :
    IsCont ℤ_[p] c := by
  let b := Module.finBasis (Qp p) U
  suffices ∀ φ : Module.Dual (Qp p) U, IsCont ℤ_[p] fun g => φ (c g) from
    (IsCont.sum Finset.univ fun i _ => (this (b.coord i)).smul (.const (b i))).congr fun g => b.sum_repr _
  intro φ
  obtain ⟨ι, _, E, fd, cov⟩ := exists_cover p
  obtain ⟨k, hk⟩ := nonempty_interior_of_iUnion_of_closed (f := fun k : _ → ι => ⋂ i, (fun g => b.coord i (c g)) ⁻¹' E (k i))
    (fun k => isClosed_iInter fun i => (E _).closed_of_finiteDimensional.preimage (h _))
    (Set.iUnion_eq_univ_iff.2 fun g => ⟨_, Set.mem_iInter.2 fun i => (cov (b.coord i (c g))).choose_spec⟩)
  obtain ⟨t, ht⟩ := compact_covered_by_mul_left_translates isCompact_univ hk
  refine isCont_of_mem (⨆ a : t, (ℚ_[p] ∙ φ (c a.1⁻¹)) ⊔ ⨆ i, (E (k i)).map (LinearMap.mulRight ℚ_[p] (φ (ρ a.1⁻¹ (b i)))))
    (h φ) fun g => ?_
  obtain ⟨a, ha, m⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ g))
  rw [← inv_mul_cancel_left a g, mul, ← b.sum_repr (c (a * g)), map_add, map_sum, map_sum]
  exact Submodule.mem_iSup_of_mem ⟨a, ha⟩ (Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
    (Submodule.sum_mem_iSup fun i => ⟨_, Set.mem_iInter.1 (Set.mem_preimage.1 m) i, by simp⟩))

theorem isCont_char (χ : G →ₜ* (Qp p)ˣ) : IsCont ℤ_[p] fun g => (χ g : Qp p) :=
  ((isCont_cocycle (fun g => (χ g : Qp p) • 1) (c := fun g => (χ g : Qp p) - 1) (fun a b => by simp; ring) fun φ =>
    (((Units.continuous_val.comp (map_continuous χ)).sub continuous_const).smul (continuous_const (y := φ 1))).congr
      fun g => (φ.map_smul _ _).symm.trans (congrArg φ (mul_one _))).add (.const 1)).congr fun _ => sub_add_cancel _ _

end P
end ArtinSoluble
