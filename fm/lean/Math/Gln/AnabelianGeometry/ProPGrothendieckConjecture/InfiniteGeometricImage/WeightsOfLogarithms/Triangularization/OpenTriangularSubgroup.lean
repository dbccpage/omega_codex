import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.LayerHomology
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.SolubleDerivedLength
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.AdmissibleFunctions.Induction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.DualBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.InvariantForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.ClosedSubalgebra.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.LongWordsKillCocycles

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Module ProPGrothendieck.VirtuallySolubleAction
open scoped commutatorElement Classical
variable {C : Type} [NormedField C] [IsAlgClosed C]
theorem exists_open_common_eigenvector (d : ℕ) : ∀ (Γ V : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] [AddCommGroup V] [Module C V] [FiniteDimensional C V] [Nontrivial V]
    (ρ : Γ →* End C V), (∀ v (τ : Dual C V), Continuous fun e => τ (ρ e v)) → derivedSeries Γ (d + 1) ≤ ρ.ker → ∃ (K : OpenSubgroup Γ) (v : V), v ≠ 0 ∧ ∀ e ∈ K, ∃ a : C, ρ e v = a • v := by
  have cm : ∀ {Γ V : Type} [Group Γ] [AddCommGroup V] [Module C V] [FiniteDimensional C V] [Nontrivial V] (ρ : Γ →* End C V) n, derivedSeries Γ (n + 1) ≤ ρ.ker →
      ∃ v ≠ 0, ∃ χ : derivedSeries Γ n → C, ∀ i, ρ i.1 v = χ i • v := fun ρ n h => exists_common_eigenvector_of_commute₃ _ fun a b => by
    have := congrArg (· * ρ (b * a)) (h (Subgroup.commutator_mem_commutator a.2 b.2))
    simp only [← map_mul, one_mul, commutatorElement_def, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at this
    exact (map_mul ρ _ _).symm.trans (this.trans (map_mul ..))
  induction d with
  | zero => exact fun Γ V _ _ _ _ _ _ _ _ _ ρ _ h => let ⟨v, a, _, b⟩ := cm ρ 0 h; ⟨⊤, v, a, fun e _ => ⟨_, b ⟨e, trivial⟩⟩⟩
  | succ d ih =>
  intro Γ V _ _ _ _ _ _ _ _ _ ρ c h
  obtain ⟨v, v0, χ, b⟩ := cm ρ _ h
  have no := derivedSeries_normal Γ (d + 1)
  generalize hN : derivedSeries Γ (d + 1) = N at χ b no
  obtain ⟨τ, t⟩ := Projective.exists_dual_eq_one C v0
  have x : ∀ n : N, τ (ρ n.1 v) = χ n := fun n => by simp [b, t]
  let f : Γ → N → C := fun g n => τ (ρ (g⁻¹ * n * g) v)
  let K : Subgroup Γ := ⟨⟨⟨{g | ∀ n ∈ N, τ (ρ (g⁻¹ * n * g) v) = τ (ρ n v)}, fun {g k} u w n m => by
    rw [← u n m, ← w _ (no.conj_mem' n m g), mul_inv_rev]; simp only [mul_assoc]⟩, by simp⟩, fun {g} u n m => by rw [← u _ (no.conj_mem' n m g⁻¹)]; simp [mul_assoc]⟩
  have ev : ∀ {u}, (∀ n : N, ρ n.1 u = χ n • u) → ∀ g (n : N), ρ n.1 (ρ g u) = f g n • ρ g u := fun {u} o g n => by
    rw [show f g n = _ from x ⟨_, no.conj_mem' _ n.2 g⟩, ← map_smul, ← o, ← End.mul_apply, ← End.mul_apply, ← map_mul, ← map_mul]; simp [mul_assoc]
  have : Finite (Γ ⧸ K) := by
    have := (iSupIndep.iInf (fun n : N => End.eigenspace (ρ n.1)) fun _ => End.eigenspaces_iSupIndep _).fintypeNeBotOfFiniteDimensional
    refine .of_injective (fun q => (⟨f q.out, (Submodule.ne_bot_iff _).2 ⟨ρ q.out v, (Submodule.mem_iInf _).2 fun n => End.mem_eigenspace_iff.2 (ev b _ n), fun z => v0 (by
      simpa [← End.mul_apply, ← map_mul] using congrArg (ρ q.out⁻¹) z)⟩⟩ : {χ : N → C // (⨅ n : N, End.eigenspace (ρ n.1) (χ n)) ≠ ⊥})) fun q q' e => ?_
    rw [← q.out_eq', ← q'.out_eq']
    refine QuotientGroup.eq.2 fun n m => ?_
    simpa [f, mul_assoc] using (congrFun (congrArg Subtype.val e) ⟨_, no.conj_mem n m q.out⟩).symm
  have := K.finiteIndex_of_finite_quotient
  have o : IsOpen (K : Set Γ) := K.isOpen_of_isClosed_of_finiteIndex (by
    have : (K : Set Γ) = ⋂ n ∈ N, {g | τ (ρ (g⁻¹ * n * g) v) = τ (ρ n v)} := by ext; simp [K]
    exact this ▸ isClosed_biInter fun n _ => isClosed_eq ((c v τ).comp (by fun_prop)) continuous_const)
  let W : Submodule C V := ⨅ n : N, End.eigenspace (ρ n.1) (χ n)
  have w : ∀ u, u ∈ W ↔ ∀ n : N, ρ n.1 u = χ n • u := fun u => by simp only [W, Submodule.mem_iInf, End.mem_eigenspace_iff]
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 ((Submodule.ne_bot_iff _).2 ⟨v, (w v).2 b, v0⟩)
  have fi : {a : C | a ^ finrank C W = 1 ∧ a ≠ 1}.Finite := (Polynomial.nthRoots (finrank C W) (1 : C)).toFinset.finite_toSet.subset fun a m => by simpa [Polynomial.mem_nthRoots finrank_pos] using m.1
  obtain ⟨L, l⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (o.inter (fi.isClosed.isOpen_compl.preimage (c v τ))) ⟨one_mem K, by simp [t]⟩
  have : CompactSpace L.toSubgroup := isCompact_iff_compactSpace.1 L.isClosed.isCompact
  let σ : L.toSubgroup →* End C W := Representation.subrepresentation (ρ.comp L.toSubgroup.subtype) W fun g u m => (w _).2 fun n => (ev ((w u).1 m) g n).trans (by rw [← x, ← (l g.2).1 n n.2]; rfl)
  obtain ⟨K', u, u0, k⟩ := ih L.toSubgroup W σ (fun u π => (LinearMap.exists_extend π).elim fun π' e => e ▸ (c u π').comp continuous_subtype_val) fun n m => by
    have i : n.1 ∈ N := hN ▸ map_derivedSeries_le_derivedSeries L.toSubgroup.subtype _ ⟨n, m, rfl⟩
    have s : σ n = χ ⟨_, i⟩ • 1 := LinearMap.ext fun u => Subtype.ext ((w _).1 u.2 ⟨_, i⟩)
    have e : LinearMap.det (σ n) = 1 := congrArg Units.val (Abelianization.commutator_subset_ker (LinearMap.det.comp σ).toHomUnits (derivedSeries_antitone _ (Nat.le_add_left 1 d) m))
    rw [s, LinearMap.det_smul, map_one, mul_one] at e
    rw [MonoidHom.mem_ker, s, by_contra fun z => (l n.2).2 (show τ (ρ n.1 v) ∈ _ from x ⟨_, i⟩ ▸ ⟨e, z⟩), one_smul]
  refine ⟨⟨K'.toSubgroup.map L.toSubgroup.subtype, L.isOpen.isOpenMap_subtype_val _ K'.isOpen⟩, u, fun z => u0 (Subtype.ext z), ?_⟩
  rintro _ ⟨e, m, rfl⟩
  exact (k e m).imp fun a => congrArg Subtype.val
theorem exists_open_triangular_subgroup (d n : ℕ) : ∀ (Γ V : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] [AddCommGroup V] [Module C V] [FiniteDimensional C V]
    (ρ : Γ →* End C V), finrank C V ≤ n → (∀ v (τ : Dual C V), Continuous fun e => τ (ρ e v)) → derivedSeries Γ (d + 1) ≤ ρ.ker → ∃ (K : OpenSubgroup Γ) (S : Set (V × Dual C V)), S.Finite ∧
      (∀ z ∈ S, z.2 z.1 = 1 ∧ ∀ a ∈ K, ∀ b ∈ K, z.2 (ρ (a * b) z.1) = z.2 (ρ a z.1) * z.2 (ρ b z.1)) ∧ ∀ e ∈ K, (∀ z ∈ S, z.2 (ρ e z.1) = 1) → IsNilpotent (ρ e - 1) := by
  induction n with
  | zero => exact fun Γ V _ _ _ _ _ _ _ _ ρ h _ _ => ⟨⊤, ∅, Set.finite_empty, by simp, fun e _ _ => ⟨0, by have := finrank_zero_iff.1 (Nat.le_zero.1 h); exact Subsingleton.elim _ _⟩⟩
  | succ n ih =>
  intro Γ V _ _ _ _ _ _ _ _ ρ r c h
  rcases subsingleton_or_nontrivial V with _ | _
  · exact ih Γ V ρ (finrank_zero_of_subsingleton.trans_le (Nat.zero_le n)) c h
  obtain ⟨K, v, v0, k⟩ := exists_open_common_eigenvector d Γ V ρ c h
  obtain ⟨τ, t⟩ := Projective.exists_dual_eq_one C v0
  replace k : ∀ e ∈ K, ρ e v = τ (ρ e v) • v := fun e m => (k e m).elim fun a o => by simp [o, t]
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 K.isClosed.isCompact
  let W := Submodule.span C {v}
  let σ : K.toSubgroup →* End C (V ⧸ W) := Representation.quotient (ρ.comp K.toSubgroup.subtype) W fun g => Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.mem_span_singleton.2 ⟨_, (k g g.2).symm⟩))
  have s : ∀ g u, σ g (W.mkQ u) = W.mkQ (ρ g.1 u) := fun _ _ => rfl
  choose j hj using W.mkQ_surjective
  obtain ⟨L, S, f, a, b⟩ := ih K.toSubgroup (V ⧸ W) σ (by have := W.finrank_quotient_add_finrank; have := finrank_span_singleton (K := C) v0; simp only [W] at *; omega)
    (fun u π => hj u ▸ (c (j u) (π ∘ₗ W.mkQ)).comp continuous_subtype_val) fun e m => LinearMap.ext fun u => by
      rw [← hj u, s, show ρ e.1 = 1 from h (map_derivedSeries_le_derivedSeries K.toSubgroup.subtype _ ⟨e, m, rfl⟩)]; rfl
  have q : ∀ g (z : (V ⧸ W) × Dual C (V ⧸ W)), (z.2 ∘ₗ W.mkQ) (ρ g.1 (j z.1)) = z.2 (σ g z.1) := fun g z => by rw [LinearMap.comp_apply, ← s, hj]
  refine ⟨⟨L.toSubgroup.map K.toSubgroup.subtype, K.isOpen.isOpenMap_subtype_val _ L.isOpen⟩, insert (v, τ) ((fun z => (j z.1, z.2 ∘ₗ W.mkQ)) '' S), (f.image _).insert _, Set.forall_mem_insert.2 ⟨⟨t, ?_⟩,
    Set.forall_mem_image.2 fun z m => ⟨(congrArg z.2 (hj _)).trans (a z m).1, ?_⟩⟩, ?_⟩
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩
    show τ (ρ (x.1 * y.1) v) = τ (ρ x.1 v) * τ (ρ y.1 v)
    rw [map_mul, End.mul_apply, k y y.2, map_smul, map_smul, ← k y y.2, smul_eq_mul, mul_comm]
  · rintro _ ⟨x, u, rfl⟩ _ ⟨y, w, rfl⟩
    exact (q (x * y) z).trans (((a z m).2 x u y w).trans (congrArg₂ _ (q x z).symm (q y z).symm))
  · rintro _ ⟨e, m, rfl⟩ o
    obtain ⟨i, z⟩ := b e m fun z w => (q e z).symm.trans (o _ (.inr ⟨z, w, rfl⟩))
    refine ⟨i + 1, LinearMap.ext fun u => ?_⟩
    have : W.mkQ (((ρ e.1 - 1) ^ i) u) = ((σ e - 1) ^ i) (W.mkQ u) := by
      rw [End.pow_apply, End.pow_apply]; exact Function.Semiconj.iterate_right (f := W.mkQ) (fun u => by simp; rfl) i u
    obtain ⟨y, w⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero W).1 (this.trans (by rw [z]; rfl)))
    have := k e e.2
    rw [show τ (ρ e.1 v) = 1 from o _ (.inl rfl), one_smul] at this
    show ((ρ e.1 - 1) ^ (i + 1)) u = 0
    rw [pow_succ', End.mul_apply, ← w]; simp [this]
end ProPGrothendieck.SO.F
