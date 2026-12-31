import Gln.ForMathlib.Lie.CompactGroups.Structure.Defs
import Gln.ForMathlib.Lie.CompactGroups.Structure.Proof.LieAlgebra

open NormedSpace Filter Topology

namespace Science.CompactGroups

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem nonempty_equiv_of_ker {V T S : Type*} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [SigmaCompactSpace V] [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T] [T2Space T] [Group S]
    [TopologicalSpace S] [T2Space S] (f : V →* T) (g : V →* S) (hf : Continuous f) (hg : Continuous g)
    (f_onto : Function.Surjective f) (g_onto : Function.Surjective g) (ker : f.ker = g.ker) : Nonempty (T ≃ₜ* S) := by
  let e := (QuotientGroup.quotientKerEquivOfSurjective f f_onto).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq ker).trans (QuotientGroup.quotientKerEquivOfSurjective g g_onto))
  have he (v) : e (f v) = g v := by
    rw [MulEquiv.trans_apply, show (QuotientGroup.quotientKerEquivOfSurjective f f_onto).symm (f v) = (v : V ⧸ f.ker) from
      (MulEquiv.symm_apply_eq _).2 rfl]
    rfl
  have cont : Continuous e := ((f.isOpenMap_of_sigmaCompact f_onto hf).isQuotientMap hf f_onto).continuous_iff.2
    (hg.congr fun v => (he v).symm)
  exact ⟨⟨e, cont, cont.continuous_symm_of_equiv_compact_to_t2⟩⟩

theorem exists_continuousMulEquiv_pi_circle {V T : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T] [T2Space T]
    (f : Multiplicative V →* T) (hf : Continuous f) (onto : Function.Surjective f)
    (discrete : ∀ᶠ v : V in 𝓝 0, f (.ofAdd v) = 1 → v = 0) : ∃ k : ℕ, Nonempty (T ≃ₜ* (Fin k → Circle)) := by
  let Λ : Submodule ℤ V := f.ker.toAddSubgroup'.toIntSubmodule
  have mem (v) : v ∈ Λ ↔ f (.ofAdd v) = 1 := Iff.rfl
  have : DiscreteTopology Λ := discreteTopology_of_isOpen_singleton_zero (isOpen_iff_mem_nhds.2 (by
    rintro _ rfl
    exact (continuous_subtype_val.continuousAt.eventually discrete).mono fun v h => Subtype.ext (h v.2)))
  have : SigmaCompactSpace (Multiplicative V) := inferInstanceAs (SigmaCompactSpace V)
  have : IsZLattice ℝ Λ := ⟨by
    obtain ⟨R, hR⟩ := isCompact_univ.elim_directed_cover (fun R : ℕ => f '' (Metric.ball (0 : V) R))
      (fun R => f.isOpenMap_of_sigmaCompact onto hf _ Metric.isOpen_ball) (fun t _ => by
        obtain ⟨v, rfl⟩ := onto t
        obtain ⟨R, hR⟩ := exists_nat_gt ‖v.toAdd‖
        exact Set.mem_iUnion.2 ⟨R, v, mem_ball_zero_iff.2 hR, rfl⟩)
      (Monotone.directed_le fun a b h => Set.image_mono (Metric.ball_subset_ball (Nat.cast_le.2 h)))
    by_contra ne
    obtain ⟨l, l0, hl⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 ne)
    obtain ⟨v, hv⟩ := l.surjective_of_ne_zero l0 (‖l.toContinuousLinearMap‖ * R + 1)
    obtain ⟨w : V, hw, e⟩ := hR (Set.mem_univ (f (.ofAdd v)))
    have : l (v - w) = 0 := hl (Submodule.subset_span ((mem _).2 (by
      rw [ofAdd_sub, map_div, ← e]
      exact div_self' _)))
    have bound := (le_abs_self _).trans (l.toContinuousLinearMap.le_opNorm_of_le (mem_ball_zero_iff.1 hw).le)
    rw [map_sub, hv, sub_eq_zero] at this
    exact (lt_add_one _).not_ge (this.trans_le bound)⟩
  let b := (Module.finBasis ℤ Λ).ofZLatticeBasis ℝ Λ
  let g : Multiplicative V →* (Fin (Module.finrank ℤ Λ) → Circle) :=
    { toFun v i := Circle.exp (2 * Real.pi * b.repr v.toAdd i)
      map_one' := by ext; simp
      map_mul' v w := by ext; simp [mul_add] }
  refine ⟨_, nonempty_equiv_of_ker f g hf (continuous_pi fun i => Circle.exp.continuous.comp
    (continuous_const.mul (b.coord i).continuous_of_finiteDimensional)) onto (fun z => ?_) (Subgroup.ext fun v => ?_)⟩
  · choose θ hθ using fun i => Circle.exp_surjective (z i)
    refine ⟨.ofAdd (b.equivFun.symm fun i => θ i / (2 * Real.pi)), funext fun i => .trans (congrArg Circle.exp ?_) (hθ i)⟩
    rw [toAdd_ofAdd, ← b.equivFun_apply, LinearEquiv.apply_symm_apply, mul_div_cancel₀ _ (by positivity)]
  · refine (mem v.toAdd).symm.trans ((SetLike.ext_iff.1 ((Module.finBasis ℤ Λ).ofZLatticeBasis_span ℝ) _).symm.trans ?_)
    rw [b.mem_span_iff_repr_mem ℤ, MonoidHom.mem_ker, funext_iff]
    refine forall_congr' fun i => Iff.trans ?_ Circle.exp_eq_one.symm
    exact exists_congr fun m => by rw [mul_comm, mul_left_inj' (by positivity), eq_comm]; rfl

variable {G n : Type*} [Group G] [TopologicalSpace G]

theorem IsTorus.isClosed_and [T2Space G] {T : Subgroup G} (h : IsTorus T) :
    IsClosed (T : Set G) ∧ IsConnected (T : Set G) ∧ IsMulCommutative T := by
  obtain ⟨k, ⟨e⟩⟩ := h
  exact ⟨(isCompact_iff_compactSpace.2 e.toHomeomorph.symm.compactSpace).isClosed,
    isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous),
    ⟨⟨fun a b => e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩⟩

theorem IsTorus.conj [IsTopologicalGroup G] {T : Subgroup G} (h : IsTorus T) (g : G) :
    IsTorus (T.map (MulAut.conj g).toMonoidHom) := by
  obtain ⟨k, ⟨e⟩⟩ := h
  exact ⟨k, ⟨.trans (.symm ⟨(MulAut.conj g).subgroupMap T,
    continuous_induced_rng.2 (show Continuous fun x : T => g * x * g⁻¹ by fun_prop),
    continuous_induced_rng.2 (show Continuous fun x : T.map (MulAut.conj g).toMonoidHom => g⁻¹ * x * g by fun_prop)⟩) e⟩⟩

variable [IsTopologicalGroup G] [CompactSpace G] [Fintype n] [DecidableEq n] {σ : G →* Matrix n n ℝ}

open scoped Matrix.Norms.Operator in
theorem isTorus_of_isMulCommutative (hσ : Continuous σ) (inj : Function.Injective σ) {T : Subgroup G}
    (closed : IsClosed (T : Set G)) (connected : IsPreconnected (T : Set G)) [IsMulCommutative T] : IsTorus T := by
  have emb := hσ.isClosedEmbedding inj
  have := emb.t2Space
  have : CompactSpace T := isCompact_iff_compactSpace.1 closed.isCompact
  choose u hu e using fun X : (lieAlgebra σ T).toSubmodule => exists_map_eq_exp hσ closed X.2
  obtain ⟨Λ, -, one, left, -⟩ := QuantumControl.exists_log (A := Matrix n n ℝ)
  refine exists_continuousMulEquiv_pi_circle (V := (lieAlgebra σ T).toSubmodule)
    { toFun X := ⟨u X.toAdd, hu _⟩
      map_one' := Subtype.ext (inj (by simp [e]))
      map_mul' X Y := Subtype.ext (inj (by
        simpa [e] using Matrix.exp_add_of_commute _ _ (commute_of_isMulCommutative hσ closed X.toAdd.2 Y.toAdd.2))) }
    ((emb.isInducing.continuous_iff.2 ((continuous_exp_matrix.comp continuous_subtype_val).congr
      fun X => (e X).symm)).subtype_mk _) (fun g => ?_)
    ((continuous_subtype_val.continuousAt.eventually left).mono fun X hX h => Subtype.ext ?_)
  · obtain ⟨X, hX, h⟩ := exists_exp_eq_of_mem hσ closed connected g.2
    exact ⟨.ofAdd ⟨X, hX⟩, Subtype.ext (inj ((e _).trans h))⟩
  · exact hX.symm.trans ((congrArg Λ ((e X).symm.trans
      ((congrArg σ (congrArg Subtype.val h)).trans (map_one σ)))).trans one)

end Science.CompactGroups
