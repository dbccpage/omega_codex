import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.ConstantTerms
set_option autoImplicit false
open scoped Classical NNReal
noncomputable section
namespace ArtinGaloisProofs.ThetaSpectralExpansion
open NumberField IsDedekindDomain

section scavg
variable {x : LocalCorrespondence.LF} {n i : ℕ}

def SupNormBallSubgroup (x : LocalCorrespondence.LF) (n i : ℕ) (r : ℝ≥0) : AddSubgroup (RamanujanSelberg.Blk n i → x.K) where
  carrier := {y | ∀ p, ‖y p‖ ≤ r}
  add_mem' := fun {a b} ha hb p => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha p) (hb p))
  zero_mem' := fun p => by
    show ‖(0 : x.K)‖ ≤ r
    rw [norm_zero]; exact r.2
  neg_mem' := fun {a} ha p => by
    show ‖-(a p)‖ ≤ r
    rw [norm_neg]; exact ha p

theorem Lb_set (r : ℝ≥0) : ((SupNormBallSubgroup x n i r : AddSubgroup _) : Set (RamanujanSelberg.Blk n i → x.K)) =
    Set.univ.pi fun _ => Metric.closedBall (0 : x.K) r := by
  ext y
  simp [SupNormBallSubgroup, Set.mem_pi, Metric.mem_closedBall, dist_zero_right]

theorem Lb_open (r : ℝ≥0) (hr : r ≠ 0) : IsOpen ((SupNormBallSubgroup x n i r : AddSubgroup _) : Set (RamanujanSelberg.Blk n i → x.K)) := by
  rw [Lb_set]
  exact isOpen_set_pi Set.finite_univ fun p _ =>
    IsUltrametricDist.isOpen_closedBall (0 : x.K) (by exact_mod_cast hr)

theorem Lb_compact (r : ℝ≥0) : IsCompact ((SupNormBallSubgroup x n i r : AddSubgroup _) : Set (RamanujanSelberg.Blk n i → x.K)) := by
  rw [Lb_set]
  exact isCompact_univ_pi fun _ => isCompact_closedBall _ _

theorem uni_cont : Continuous fun y : RamanujanSelberg.Blk n i → x.K => (RamanujanSelberg.uni y : x.G n) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · show Continuous fun y : RamanujanSelberg.Blk n i → x.K => (1 + RamanujanSelberg.blk y : Matrix (Fin n) (Fin n) x.K)
    refine continuous_const.add (continuous_pi fun a => continuous_pi fun b => ?_)
    simp only [RamanujanSelberg.blk, Matrix.of_apply]
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  · show Continuous fun y : RamanujanSelberg.Blk n i → x.K => (1 - RamanujanSelberg.blk y : Matrix (Fin n) (Fin n) x.K)
    refine continuous_const.sub (continuous_pi fun a => continuous_pi fun b => ?_)
    simp only [RamanujanSelberg.blk, Matrix.of_apply]
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
end scavg

section SupercuspidalAverageTwo
variable {x : LocalCorrespondence.LF} {n i : ℕ}

abbrev SupNormBallQuotient (x : LocalCorrespondence.LF) (n i : ℕ) (r R : ℝ≥0) : Type :=
  ↥(SupNormBallSubgroup x n i R) ⧸ (SupNormBallSubgroup x n i r).addSubgroupOf (SupNormBallSubgroup x n i R)

theorem finite_QQ (r R : ℝ≥0) (hr : r ≠ 0) : Finite (SupNormBallQuotient x n i r R) := by
  have : CompactSpace ↥(SupNormBallSubgroup x n i R) := isCompact_iff_compactSpace.1 (Lb_compact R)
  exact AddSubgroup.quotient_finite_of_isOpen _ ((Lb_open r hr).preimage continuous_subtype_val)

theorem avg_gen (σ : LocalCorrespondence.Irr x n) (r R : ℝ≥0) [Fintype (SupNormBallQuotient x n i r R)] (u : RamanujanSelberg.Blk n i → x.K)
    (hu : u ∈ SupNormBallSubgroup x n i R) (a : σ.V) (ha : ∀ y ∈ SupNormBallSubgroup x n i r, σ.π (RamanujanSelberg.uni y) a = a) :
    ∑ q : SupNormBallQuotient x n i r R, σ.π (RamanujanSelberg.uni (q.out : SupNormBallSubgroup x n i R).1) (σ.π (RamanujanSelberg.uni u) a - a) = 0 := by
  let F : SupNormBallQuotient x n i r R → σ.V := fun q => σ.π (RamanujanSelberg.uni (q.out : SupNormBallSubgroup x n i R).1) a
  have hF : ∀ y : SupNormBallSubgroup x n i R, σ.π (RamanujanSelberg.uni y.1) a = F (QuotientAddGroup.mk y) := by
    intro y
    have h1 : -(QuotientAddGroup.mk y : SupNormBallQuotient x n i r R).out + y ∈ (SupNormBallSubgroup x n i r).addSubgroupOf (SupNormBallSubgroup x n i R) := by
      rw [← QuotientAddGroup.eq, QuotientAddGroup.out_eq']
    have e : y.1 = (QuotientAddGroup.mk y : SupNormBallQuotient x n i r R).out.1 + (-(QuotientAddGroup.mk y : SupNormBallQuotient x n i r R).out + y).1 := by
      simp
    show σ.π (RamanujanSelberg.uni y.1) a = σ.π (RamanujanSelberg.uni (QuotientAddGroup.mk y : SupNormBallQuotient x n i r R).out.1) a
    rw [e, uni_add, map_mul, Module.End.mul_apply, ha _ (AddSubgroup.mem_addSubgroupOf.1 h1)]
  simp only [map_sub, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  have e2 : ∀ q : SupNormBallQuotient x n i r R, σ.π (RamanujanSelberg.uni (q.out : SupNormBallSubgroup x n i R).1) (σ.π (RamanujanSelberg.uni u) a) =
      F (q + QuotientAddGroup.mk ⟨u, hu⟩) := by
    intro q
    rw [← Module.End.mul_apply, ← map_mul, ← uni_add]
    have := hF (q.out + ⟨u, hu⟩)
    rw [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq'] at this
    exact this
  simp only [e2]
  exact Fintype.sum_equiv (Equiv.addRight _) _ _ fun q => rfl
end SupercuspidalAverageTwo

section SupercuspidalAverageThree
variable {x : LocalCorrespondence.LF} {n i : ℕ}

theorem uni_zero' : (RamanujanSelberg.uni (0 : RamanujanSelberg.Blk n i → x.K) : x.G n) = 1 := by
  refine Units.ext ?_
  show 1 + RamanujanSelberg.blk (0 : RamanujanSelberg.Blk n i → x.K) = 1
  have : RamanujanSelberg.blk (0 : RamanujanSelberg.Blk n i → x.K) = 0 := by
    refine Matrix.ext fun a b => ?_
    simp only [RamanujanSelberg.blk, Matrix.of_apply, Pi.zero_apply, Matrix.zero_apply]
    split_ifs <;> rfl
  rw [this, add_zero]

theorem sc_avg (σ : LocalCorrespondence.Irr x n) (hσ : σ.SC) (hi : 0 < i) (hi' : i < n) (b : σ.V) :
    ∃ s : Finset (RamanujanSelberg.Blk n i → x.K), s.Nonempty ∧ ∑ u ∈ s, σ.π (RamanujanSelberg.uni u) b = 0 := by
  have hb : b ∈ Submodule.span ℂ {c | ∃ (u : RamanujanSelberg.Blk n i → x.K) (a : σ.V), c = σ.π (RamanujanSelberg.uni u) a - a} := by
    rw [hσ i hi hi']; trivial
  obtain ⟨m, f, gg, hsum⟩ := Submodule.mem_span_set'.1 hb
  choose u a hg using fun j => (gg j).2
  have hU : IsOpen (⋂ j, (fun y : RamanujanSelberg.Blk n i → x.K => (RamanujanSelberg.uni y : x.G n)) ⁻¹' {g | σ.π g (a j) = a j}) :=
    isOpen_iInter_of_finite fun j => (σ.smooth (a j)).preimage uni_cont
  have h0 : (0 : RamanujanSelberg.Blk n i → x.K) ∈ ⋂ j, (fun y : RamanujanSelberg.Blk n i → x.K => (RamanujanSelberg.uni y : x.G n)) ⁻¹'
      {g | σ.π g (a j) = a j} := by
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, uni_zero', map_one, Module.End.one_apply,
      implies_true]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU 0 h0
  let r : ℝ≥0 := ⟨δ / 2, by positivity⟩
  have hr : r ≠ 0 := fun h => by
    have : δ / 2 = 0 := congrArg NNReal.toReal h
    linarith
  have hfix : ∀ y ∈ SupNormBallSubgroup x n i r, ∀ j, σ.π (RamanujanSelberg.uni y) (a j) = a j := by
    intro y hy j
    have hyb : y ∈ Metric.ball (0 : RamanujanSelberg.Blk n i → x.K) δ := by
      rw [Metric.mem_ball, dist_zero_right]
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => hy p) ?_
      show δ / 2 < δ
      linarith
    have := hball hyb
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq] at this
    exact this j
  let R : ℝ≥0 := r + ∑ j, ∑ p, ‖u j p‖₊
  have hR : ∀ j, u j ∈ SupNormBallSubgroup x n i R := by
    intro j p
    show ‖u j p‖ ≤ ((r + ∑ j, ∑ p, ‖u j p‖₊ : ℝ≥0) : ℝ)
    have h1 : ‖u j p‖₊ ≤ ∑ p, ‖u j p‖₊ := Finset.single_le_sum (f := fun p => ‖u j p‖₊) (fun _ _ => zero_le')
      (Finset.mem_univ p)
    have h2 : ∑ p, ‖u j p‖₊ ≤ ∑ j, ∑ p, ‖u j p‖₊ :=
      Finset.single_le_sum (f := fun j => ∑ p, ‖u j p‖₊) (fun _ _ => zero_le') (Finset.mem_univ j)
    have h3 : ‖u j p‖₊ ≤ r + ∑ j, ∑ p, ‖u j p‖₊ := h1.trans (h2.trans le_add_self)
    exact_mod_cast h3
  have : Finite (SupNormBallQuotient x n i r R) := finite_QQ r R hr
  let _ := Fintype.ofFinite (SupNormBallQuotient x n i r R)
  refine ⟨Finset.univ.image fun q : SupNormBallQuotient x n i r R => (q.out : SupNormBallSubgroup x n i R).1, ?_, ?_⟩
  · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  · rw [Finset.sum_image fun q _ q' _ h => by
      have h' : q.out = q'.out := Subtype.ext h
      rw [← QuotientAddGroup.out_eq' q, ← QuotientAddGroup.out_eq' q', h']]
    rw [← hsum]
    simp only [map_sum, map_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.smul_sum, hg j, avg_gen σ r R (u j) (hR j) (a j) fun y hy => hfix y hy j, smul_zero]
end SupercuspidalAverageThree

end ArtinGaloisProofs.ThetaSpectralExpansion
