import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.LocalOpenImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Triangularization.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.LayerHomology

noncomputable section
namespace ProPGrothendieck.SO.S
open Filter Topology Matrix IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.SO.F ProPGrothendieck.SenTheoryCharts ProPGrothendieck.MarkedExtensions₂.B ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
variable {p : ℕ} [Fact p.Prime]
section
variable {K k E : Type} [Field K] [Field k] [Algebra K k] [Group E] (r : E →* (k ≃ₐ[K] k)) (ι : k →+* PadicAlgCl p)
def sgG : Subgroup (E × padicAbsGaloisGroup p) where
  carrier := {x | x.2 ∈ padicInertiaSubgroup p ∧ ∀ y, ι (r x.1 y) = x.2 (ι y)}
  one_mem' := ⟨one_mem _, fun y => by simp⟩
  mul_mem' := fun {a b} u v => ⟨mul_mem u.1 v.1, fun y => by
    rw [Prod.fst_mul, Prod.snd_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, u.2, v.2]⟩
  inv_mem' := fun {a} u => ⟨inv_mem u.1, fun y => a.2.injective (by
    rw [← u.2, Prod.fst_inv, Prod.snd_inv, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, mul_inv_cancel, map_one, AlgEquiv.one_apply, AlgEquiv.one_apply])⟩
theorem isClosed_groupOfPairs [Algebra.IsIntegral K k] [TopologicalSpace E] (c : Continuous r) : IsClosed (sgG r ι : Set (E × padicAbsGaloisGroup p)) := by
  show IsClosed {x : E × padicAbsGaloisGroup p | x.2 ∈ padicInertiaSubgroup p ∧ ∀ y, ι (r x.1 y) = x.2 (ι y)}
  rw [Set.ofPred_and, Set.ofPred_forall]
  exact ((padicInertiaSubgroup_closed p).preimage continuous_snd).inter (isClosed_iInter fun y =>
    isClosed_eq (((continuous_comp_algEquiv_apply ι y).comp c).comp continuous_fst) ((continuous_comp_algEquiv_apply (F := ℚ_[p]) id (ι y)).comp continuous_snd))
end
theorem charpoly_root_idempotent_eq_zero_or_one {L : Type} [Field L] {n : ℕ} {Θ : Matrix (Fin n) (Fin n) L} (h : Θ * Θ = Θ) {z : L} (m : z ∈ Θ.charpoly.roots) : z = 0 ∨ z = 1 := by
  have r := Polynomial.isRoot_of_mem_roots m
  rw [Polynomial.IsRoot, eval_charpoly] at r
  obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.2 r
  have e : Θ *ᵥ v = z • v := by
    rw [sub_mulVec, sub_eq_zero] at hv
    rw [← hv]; ext i; simp [mulVec_diagonal]
  have e2 : (z * (z - 1)) • v = 0 := by
    have := congrArg (· *ᵥ v) h
    simp only [← mulVec_mulVec, e, mulVec_smul, smul_smul] at this
    rw [mul_sub, mul_one, sub_smul, this, sub_self]
  exact (mul_eq_zero.1 ((smul_eq_zero.1 e2).resolve_right v0)).imp_right sub_eq_zero.1
theorem exists_tendsto_matrix_log_of_tendsto_pow_one {n : ℕ} {x : Matrix (Fin n) (Fin n) ℚ_[p]} (h : Tendsto (fun k : ℕ => x ^ p ^ k) atTop (𝓝 1)) :
    ∃ A, Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ • (bc x ^ p ^ k - 1)) atTop (𝓝 A) := by
  let M := SenTheoryCharts.Mx (Fin n) ℚ_[p]
  have : FiniteDimensional ℚ_[p] M := inferInstanceAs (FiniteDimensional ℚ_[p] (Matrix (Fin n) (Fin n) ℚ_[p]))
  obtain ⟨A, hA⟩ : ∃ A : M, laL p (M := M) x A := exists_log_of_tendsto_pow_one h
  exact ⟨bc A, (((continuous_id.matrix_map (continuous_algebraMap ℚ_[p] ℂ_[p])).tendsto _).comp hA).congr fun i => by
    show (Algebra.ofId ℚ_[p] ℂ_[p]).mapMatrix (((p : ℚ_[p]) ^ i)⁻¹ • (x ^ p ^ i - 1 : Matrix (Fin n) (Fin n) ℚ_[p])) = _
    rw [map_smul, map_sub, map_one, map_pow, ← algebraMap_smul ℂ_[p], map_inv₀, map_pow, map_natCast]; rfl⟩
theorem eventually_nhds_one_of_open_subgroup {G : Type} [Group G] [TopologicalSpace G] (H : Subgroup G) (o : IsOpen (H : Set G)) {Q : H → Prop} (h : ∀ᶠ t in 𝓝 (1 : H), Q t) :
    ∀ᶠ σ in 𝓝 (1 : G), ∃ m : σ ∈ H, Q ⟨σ, m⟩ := by
  have e : map Subtype.val (𝓝 (1 : H)) = 𝓝 (1 : G) := o.isOpenEmbedding_subtypeVal.map_nhds_eq (1 : H)
  rw [← e]
  exact eventually_map.2 (h.mono fun t q => ⟨t.2, q⟩)
variable {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
theorem cyclotomicCharacter_eq_padic_of_matched (ι : algebraicClosure K Ω →+* PadicAlgCl p) (g : Ω ≃+* Ω) (τ : algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω) (h : padicAbsGaloisGroup p)
    (a : ∀ y, (τ y : Ω) = g y) (b : ∀ y, ι (τ y) = h (ι y)) : cyclotomicCharacter Ω p g = padicCyclotomicChar h := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : CharZero (algebraicClosure K Ω) := ι.charZero
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  exact (CurvesBelowTowersStatements.chi_eq p (algebraMap (algebraicClosure K Ω) Ω) τ.toRingEquiv g a).trans
    (CurvesBelowTowersStatements.chi_eq p ι τ.toRingEquiv (MulSemiringAction.toRingAut (padicAbsGaloisGroup p) (PadicAlgCl p) h) b).symm
theorem nonempty_adjoin_ringHom_of_algebraicIndependent {R L M I : Type} [Field R] [Field L] [Field M] [Algebra R L] [Algebra R M] {x : I → L} {y : I → M} (a : AlgebraicIndependent R x) (b : AlgebraicIndependent R y) :
    Nonempty (adjoin R (Set.range x) →+* M) := ⟨(algebraMap _ M).comp (a.aevalEquivField.symm.trans b.aevalEquivField).toRingEquiv.toRingHom⟩
theorem exists_ringHom_extend_of_isAlgebraic {F M : Type} (k : Type) [Field F] [Field k] [Field M] [Algebra F k] [Algebra.IsAlgebraic F k] [IsAlgClosed M] (s : F →+* M) : ∃ ι : k →+* M, ∀ b, ι (algebraMap F k b) = s b :=
  let _ := s.toAlgebra
  ⟨(IsAlgClosed.lift : k →ₐ[F] M).toRingHom, (IsAlgClosed.lift : k →ₐ[F] M).commutes⟩
open Cardinal in
theorem nonempty_adjoin_ringHom_padic (h : #K ≤ 𝔠) {T : Set K} (hx : AlgebraicIndependent ℚ ((↑) : T → K)) : Nonempty (adjoin ℚ T →+* ℚ_[p]) := by
  obtain ⟨κ, y, hy⟩ := exists_isTranscendenceBasis' ℚ ℚ_[p]
  have c : 𝔠 ≤ #κ := by
    have := hy.isAlgebraic_field
    have a := (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans (Algebra.IsAlgebraic.cardinalMk_le_max (IntermediateField.adjoin ℚ (Set.range y)) ℚ_[p])
    have b := ((le_max_iff.1 a).resolve_right aleph0_lt_continuum.not_ge).trans (IntermediateField.cardinalMk_adjoin_le ℚ _)
    rw [Cardinal.mkRat, le_max_iff, le_max_iff] at b
    exact ((b.resolve_right aleph0_lt_continuum.not_ge).resolve_left aleph0_lt_continuum.not_ge).trans mk_range_le
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 (((mk_le_of_injective hx.injective).trans h).trans c)
  have s := nonempty_adjoin_ringHom_of_algebraicIndependent hx (hy.1.comp e e.injective)
  rwa [Subtype.range_coe] at s
theorem exists_padic_embedding_finiteDimensional (pt : IR.SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K) (k : Type) [Field k] [Algebra K k] [Algebra.IsAlgebraic K k] : ∃ ι : k →+* PadicAlgCl p,
    FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap _ _ c))) := by
  obtain ⟨h, T, hx, f⟩ := pt
  obtain ⟨s⟩ := nonempty_adjoin_ringHom_padic (p := p) h hx
  generalize adjoin ℚ T = F at f s
  have : Algebra.IsAlgebraic F k := Algebra.IsAlgebraic.trans F K k
  obtain ⟨ι, hι⟩ := exists_ringHom_extend_of_isAlgebraic k ((algebraMap ℚ_[p] (PadicAlgCl p)).comp s)
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule F K).FG)
  obtain ⟨N, fN, m⟩ : ∃ N : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] N ∧ ∀ c ∈ S, ι (algebraMap K k c) ∈ N :=
    have := (S.finite_toSet.image fun c => ι (algebraMap K k c)).to_subtype
    ⟨adjoin ℚ_[p] ((fun c => ι (algebraMap K k c)) '' (S : Set K)), finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun c u => subset_adjoin _ _ ⟨c, u, rfl⟩⟩
  have a : ∀ c ∈ Submodule.span F (S : Set K), ι (algebraMap K k c) ∈ N := fun c u => by
    induction u using Submodule.span_induction with
    | mem x w => exact m x w
    | zero => rw [map_zero, map_zero]; exact zero_mem N
    | add x y _ _ v w => rw [map_add, map_add]; exact add_mem v w
    | smul b x _ w =>
      rw [Algebra.smul_def, map_mul, map_mul, ← IsScalarTower.algebraMap_apply, hι]
      exact mul_mem (N.algebraMap_mem (s b)) w
  have le : adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap K k c)) ≤ N := adjoin_le_iff.2 (by
    rintro _ ⟨c, rfl⟩
    exact a c (hS ▸ Submodule.mem_top))
  exact ⟨ι, .of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)⟩
end ProPGrothendieck.SO.S
namespace ProPGrothendieck.SO.S
open Filter Topology Matrix IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.SenTheoryCharts ProPGrothendieck.MarkedExtensions₂.B
open ProPGrothendieck.SO.F hiding InertiaGeneralElement
theorem sg_of_ht (ht : HodgeTateWeightsZeroOne₂) : RepresentationFamilyStatement := by
  intro p _ K Ω E _ _ _ _ _ A _ _ _ _ ϖ D hp pt td ov n μ P h
  obtain ⟨ι, fd⟩ := exists_padic_embedding_finiteDimensional (p := p) pt (algebraicClosure K Ω)
  obtain ⟨r, cr, hr⟩ := exists_continuous_action_algebraicClosure ϖ ov.1
  obtain ⟨N, fN, hN⟩ := exists_match_on_fixingSubgroup A ϖ ov.2.1 r cr hr ι fd
  choose H ν Θ U oH _ sn idm cmp using fun i => ht p K Ω E A ϖ D hp pt td ov (n i) (μ i) ι (h i).1 fd
  have : CompactSpace (sgG r ι) := isCompact_iff_compactSpace.1 (isClosed_groupOfPairs r ι cr).isCompact
  obtain ⟨B, f, oB, cf, op, e⟩ := exists_open_map_compatible_cyclotomicChar ((MonoidHom.snd E _).comp (sgG r ι).subtype) (continuous_snd.comp continuous_subtype_val) (fun x => x.2.1)
    (((N.fixingSubgroup_isOpen.preimage continuous_subtype_val).eventually_mem N.fixingSubgroup.one_mem).mono fun σ m => (hN σ.1 m).elim fun a q => ⟨⟨(a, σ.1), σ.2, q⟩, rfl⟩)
  have : CompactSpace B := isCompact_iff_compactSpace.1 (B.isClosed_of_isOpen oB).isCompact
  have o := Od_inertiaCyclotomicChar_of_isOpen hp B oB
  generalize (inertiaCyclotomicChar p).comp B.subtype = χ at e o
  have cz : Continuous fun s : sgG r ι => zC p (χ (f s)) := ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).comp (o.cc.comp cf)
  obtain ⟨J, hJ⟩ := exists_openNormalSubgroup_of_eventually_nhds_one (Q := fun s : sgG r ι => s.1.1 ∈ P ∧ ‖zC p (χ (f s)) - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) (((P.isOpen.preimage (continuous_fst.comp continuous_subtype_val)).eventually_mem P.one_mem).and
    (((cz.sub continuous_const).norm.tendsto 1).eventually_le_const (by simpa using pow_pos (inv_prime_pos_and_le_half (p := p)).1 2)))
  have : CompactSpace J.toSubgroup := isCompact_iff_compactSpace.1 J.isClosed.isCompact
  obtain ⟨j, hj⟩ : ∃ j : J.toSubgroup →* E, ∀ s, j s = s.1.1.1 := ⟨(MonoidHom.fst E _).comp ((sgG r ι).subtype.comp J.toSubgroup.subtype), fun _ => rfl⟩
  have cv : Continuous fun s : J.toSubgroup => s.1.1 := continuous_subtype_val.comp continuous_subtype_val
  have cj : Continuous j := (continuous_fst.comp cv).congr fun s => (hj s).symm
  have cg : Continuous fun s : J.toSubgroup => (⟨s.1.1.2, s.1.2.1⟩ : padicInertiaSubgroup p) := (continuous_snd.comp cv).subtype_mk _
  have jp : j.range ≤ P.toSubgroup := by rintro _ ⟨s, rfl⟩; exact hj s ▸ (hJ _ s.2).1
  obtain ⟨s, φ, a, b⟩ := exists_addMonoidHom_map_charpoly_roots_log_eq hp o (f := f.comp J.toSubgroup.subtype) (cf.comp continuous_subtype_val) (op.comp J.isOpen.isOpenMap_subtype_val) (fun s => (hJ _ s.2).2) (fun i => (μ i).comp j) Θ
    fun i => ⟨(h i).1.1.comp cj, fun e m => (h i).2.2 _ (Subgroup.commutator_mono jp jp ((map_commutator_eq _ j).le ⟨e, m, rfl⟩)), by
      obtain ⟨Q, w⟩ := sn i
      refine ⟨Q, (((cg.tendsto' 1 1 rfl).eventually (eventually_nhds_one_of_open_subgroup (H i) (oH i) w)).and ((cj.tendsto' 1 1 j.map_one).eventually ((U i).isOpen.eventually_mem (U i).one_mem))).mono fun s ⟨⟨m, q⟩, u⟩ l l1 l2 => ?_⟩
      have e1 := cmp i (j s) u ⟨_, m⟩ fun y z v => by
        rw [show z = r (j s) y from Subtype.ext (v.trans (hr _ y).symm), hj]
        exact s.1.2.2 y
      have e2 : (fun x : ℂ_[p] => f.comp J.toSubgroup.subtype s • x) = fun x => s.1.1.2 • x := funext (e s.1).2
      rw [MonoidHom.comp_apply, e1]
      exact (congrArg (fun g => SurfaceGroupOuterActions.bc (ν i ⟨_, m⟩) * Q.1.map g) e2).trans (q l l1 (l2.trans (congrArg (fun c : ℤ_[p]ˣ => zC p c) (e s.1).1))), fun s => exists_tendsto_matrix_log_of_tendsto_pow_one ((h i).2.1 (j s))⟩
  refine ⟨j s, φ, ?_, fun i z m => charpoly_root_idempotent_eq_zero_or_one (idm i) (b i ▸ Multiset.mem_map_of_mem φ m)⟩
  rw [show cy p A ϖ (j s) = χ (f s.1) from (cyclotomicCharacter_eq_padic_of_matched ι _ (r (j s)) s.1.1.2 (hr _) (hj s ▸ s.1.2.2)).trans (e s.1).1.symm]
  exact a
theorem representationFamilyStatement_of : IR.SingleIrreducibleLayer.FiniteOverTranscendentalClosure → IR.SingleIrreducibleLayer.RamifiedPlaceExists → HodgeTateWeightsZeroOne₂ → RepresentationFamilyStatement := fun _ _ => sg_of_ht
end ProPGrothendieck.SO.S
