import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Triangularization.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.LayerHomology
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Steps.Part06

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Filter Topology Matrix IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.SenTheoryCharts ProPGrothendieck.MarkedExtensions₂.B ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.S
open ProPGrothendieck.SO.F hiding InertiaGeneralElement
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
theorem one_mem_charpoly_roots_of_idempotent {L : Type} [Field L] {n : ℕ} {Θ : Matrix (Fin n) (Fin n) L} (h : Θ * Θ = Θ) (z : Θ ≠ 0) : (1 : L) ∈ Θ.charpoly.roots := by
  obtain ⟨i, hi⟩ : ∃ i, Θ *ᵥ Pi.single i 1 ≠ 0 := by
    by_contra! c
    exact z (ext_of_mulVec_single fun i => by rw [c i, zero_mulVec])
  rw [Polynomial.mem_roots Θ.charpoly_monic.ne_zero, Polynomial.IsRoot, eval_charpoly]
  exact exists_mulVec_eq_zero_iff.1 ⟨_, hi, by rw [sub_mulVec, map_one, one_mulVec, mulVec_mulVec, h, sub_self]⟩
theorem root_charpoly_idempotent_eq_zero_or_one {L : Type} [Field L] {n : ℕ} {Θ : Matrix (Fin n) (Fin n) L} (h : Θ * Θ = Θ) {z : L} (m : z ∈ Θ.charpoly.roots) : z = 0 ∨ z = 1 := by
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
theorem continuous_algEquiv_apply_of_isIntegral {F L X : Type} [Field F] [Field L] [Algebra F L] [Algebra.IsIntegral F L] [TopologicalSpace X] (j : L → X) (x : L) :
    Continuous fun g : L ≃ₐ[F] L => j (g x) := by
  refine continuous_iff_continuousAt.2 fun g₀ => (continuousAt_const (y := j (g₀ x))).congr ?_
  have o := (stabilizer_isOpen_of_isIntegral (K := F) x).preimage (continuous_const_mul g₀⁻¹)
  filter_upwards [o.mem_nhds (show g₀ ∈ _ by simp)] with g hg
  have e : g₀⁻¹ (g x) = x := hg
  exact congrArg j ((congrArg g₀ e).symm.trans (by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]))
theorem eventually_nhds_one_of_isOpen_subgroup {G : Type} [Group G] [TopologicalSpace G] (H : Subgroup G) (o : IsOpen (H : Set G)) {Q : H → Prop} (h : ∀ᶠ t in 𝓝 (1 : H), Q t) :
    ∀ᶠ σ in 𝓝 (1 : G), ∃ m : σ ∈ H, Q ⟨σ, m⟩ := by
  have e : map Subtype.val (𝓝 (1 : H)) = 𝓝 (1 : G) := o.isOpenEmbedding_subtypeVal.map_nhds_eq (1 : H)
  rw [← e]
  exact eventually_map.2 (h.mono fun t q => ⟨t.2, q⟩)
variable {p : ℕ} [Fact p.Prime]
section
variable {K k E : Type} [Field K] [Field k] [Algebra K k] [Group E] (r : E →* (k ≃ₐ[K] k)) (ι : k →+* PadicAlgCl p)
def galoisPairSubgroup : Subgroup (E × padicAbsGaloisGroup p) where
  carrier := {x | x.2 ∈ padicInertiaSubgroup p ∧ ∀ y, ι (r x.1 y) = x.2 (ι y)}
  one_mem' := ⟨one_mem _, fun y => by simp⟩
  mul_mem' := fun {a b} u v => ⟨mul_mem u.1 v.1, fun y => by
    rw [Prod.fst_mul, Prod.snd_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, u.2, v.2]⟩
  inv_mem' := fun {a} u => ⟨inv_mem u.1, fun y => a.2.injective (by
    rw [← u.2, Prod.fst_inv, Prod.snd_inv, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, mul_inv_cancel, map_one, AlgEquiv.one_apply, AlgEquiv.one_apply])⟩
theorem isClosed_galoisPairSubgroup [Algebra.IsIntegral K k] [TopologicalSpace E] (c : Continuous r) : IsClosed (galoisPairSubgroup r ι : Set (E × padicAbsGaloisGroup p)) := by
  show IsClosed {x : E × padicAbsGaloisGroup p | x.2 ∈ padicInertiaSubgroup p ∧ ∀ y, ι (r x.1 y) = x.2 (ι y)}
  rw [Set.ofPred_and, Set.ofPred_forall]
  exact ((padicInertiaSubgroup_closed p).preimage continuous_snd).inter (isClosed_iInter fun y =>
    isClosed_eq (((continuous_algEquiv_apply_of_isIntegral ι y).comp c).comp continuous_fst) ((continuous_algEquiv_apply_of_isIntegral (F := ℚ_[p]) id (ι y)).comp continuous_snd))
end
theorem exists_tendsto_matrix_logarithm {n : ℕ} {x : Matrix (Fin n) (Fin n) ℚ_[p]} (h : Tendsto (fun k : ℕ => x ^ p ^ k) atTop (𝓝 1)) :
    ∃ A, Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ • (bc x ^ p ^ k - 1)) atTop (𝓝 A) := by
  let M := SenTheoryCharts.Mx (Fin n) ℚ_[p]
  have : FiniteDimensional ℚ_[p] M := inferInstanceAs (FiniteDimensional ℚ_[p] (Matrix (Fin n) (Fin n) ℚ_[p]))
  obtain ⟨A, hA⟩ : ∃ A : M, laL p (M := M) x A := exists_log_of_tendsto_pow_one h
  exact ⟨bc A, (((continuous_id.matrix_map (continuous_algebraMap ℚ_[p] ℂ_[p])).tendsto _).comp hA).congr fun i => by
    show (Algebra.ofId ℚ_[p] ℂ_[p]).mapMatrix (((p : ℚ_[p]) ^ i)⁻¹ • (x ^ p ^ i - 1 : Matrix (Fin n) (Fin n) ℚ_[p])) = _
    rw [map_smul, map_sub, map_one, map_pow, ← algebraMap_smul ℂ_[p], map_inv₀, map_pow, map_natCast]; rfl⟩
theorem exists_character_isOfFinOrder_iff_det {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {n : ℕ} (μ : E →* Matrix (Fin n) (Fin n) ℚ_[p]) (c : Continuous μ) (t : ∀ e, Tendsto (fun k : ℕ => μ e ^ p ^ k) atTop (𝓝 1)) :
    ∃ χ : E →* ℤ_[p]ˣ, Continuous χ ∧ ∀ e, IsOfFinOrder (χ e) ↔ IsOfFinOrder (μ e).det := by
  have nd : ∀ e, ‖(μ e).det‖ ≤ 1 := fun e => by
    have a := (tendsto_iff_norm_sub_tendsto_zero.1 (((continuous_id.matrix_det).tendsto (1 : Matrix (Fin n) (Fin n) ℚ_[p])).comp (t e))).eventually_lt_const one_pos
    obtain ⟨k, hk⟩ := a.exists
    simp only [Function.comp_apply, id_eq, det_pow, det_one] at hk
    refine (pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero k (NeZero.ne p))).1 ?_
    rw [← norm_pow, ← sub_add_cancel ((μ e).det ^ p ^ k) 1]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hk.le norm_one.le)
  let χ : E →* ℤ_[p] := ⟨⟨fun e => ⟨(μ e).det, nd e⟩, Subtype.ext (by simp)⟩, fun a b => Subtype.ext (show (μ (a * b)).det = (μ a).det * (μ b).det by rw [map_mul, det_mul])⟩
  have cχ : Continuous χ := Continuous.subtype_mk c.matrix_det _
  let j : ℤ_[p]ˣ →* ℚ_[p] := PadicInt.Coe.ringHom.toMonoidHom.comp (Units.coeHom _)
  exact ⟨χ.toHomUnits, Units.continuous_iff.2 ⟨cχ, cχ.comp continuous_inv⟩, fun e =>
    (Function.Injective.isOfFinOrder_iff (f := j) (Subtype.val_injective.comp (Units.val_injective (α := ℤ_[p])))).symm⟩
theorem exists_ramified_place_weight_zero_or_one (pf : IR.SingleIrreducibleLayer.FiniteOverTranscendentalClosure) (hq : IR.SingleIrreducibleLayer.RamifiedPlaceExists) (ht : S.HodgeTateWeightsZeroOne₂) (sf : G.SPf) : S.ForallOpenImageExtensions fun p _ _ _ E _ _ _ A _ _ ϖ D => ∀ (n : ℕ → ℕ) (μ : ∀ i, E →* Matrix (Fin (n i)) (Fin (n i)) ℚ_[p]) (P : OpenSubgroup E) e,
    (∀ i, S.IsCoverHomologyQuotient A ϖ D (μ i) ∧ (∀ e, Tendsto (fun k : ℕ => μ i e ^ p ^ k) atTop (𝓝 1)) ∧ ∀ e ∈ ⁅P.toSubgroup, P.toSubgroup⁆, IsNilpotent (μ i e - 1)) → ¬ IsOfFinOrder (μ 0 e).det →
    ∃ (s : E) (φ : ℂ_[p] →+ ℂ_[p]), (∀ i, ∀ z ∈ (lm p (bc (μ i s))).charpoly.roots, φ z = 0 ∨ φ z = 1) ∧ ∃ z ∈ (lm p (bc (μ 0 s))).charpoly.roots, φ z = 1 := by
  intro p _ K Ω E _ _ _ _ _ A _ _ _ _ ϖ D hp pt td ov n μ P e0 h he
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
  have : CompactSpace (padicInertiaSubgroup p) := padicInertiaSubgroup_compact p
  obtain ⟨ρ, cρ, rs, fρ⟩ := IR.SingleIrreducibleLayer.exists_restriction_algebraicClosure_open_image (adjoin K (A : Set Ω)) ⟨A, rfl⟩
  obtain ⟨r, er⟩ : ∃ r : E →* (algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω), r = ρ.comp ϖ := ⟨_, rfl⟩
  have cr : Continuous r := er ▸ cρ.comp ov.1
  have hr : ∀ e y, (r e y : Ω) = ϖ e y := fun e y => er ▸ rs (ϖ e) y
  have fr : FiniteDimensional K (fixedField r.range) := by
    have := nn_fd ρ cρ fρ ϖ ov.1 ov.2.1 ⊤ isOpen_univ
    rwa [MonoidHom.range_comp, Subgroup.range_subtype, ← MonoidHom.range_eq_map, ← er] at this
  obtain ⟨χ, cχ, fo⟩ := exists_character_isOfFinOrder_iff_det (μ 0) (h 0).1.1 (h 0).2.1
  have dn : ∀ a N, N ≠ 0 → μ 0 (a ^ N) = 1 → IsOfFinOrder (μ 0 a).det := fun a N N0 w =>
    isOfFinOrder_iff_pow_eq_one.2 ⟨N, Nat.pos_of_ne_zero N0, by rw [← det_pow, ← map_pow, w, det_one]⟩
  obtain ⟨ι, e, fι, ine, ne⟩ := IR.SingleIrreducibleLayer.exists_inertial_not_isOfFinOrder_of_finite_on_ker pf hq hp pt r cr fr χ cχ (fun a ha => (fo a).2 (by
    obtain ⟨N, N0, w⟩ := nn_ker ov (h 0).1 (e := a) ((_root_.mem_fixingSubgroup_iff _).2 fun t m =>
      (hr a ⟨t, mem_algebraicClosure_iff.2 m⟩).symm.trans (congrArg Subtype.val (DFunLike.congr_fun ha _)))
    exact dn a N N0 w)) e0 (mt (fo e0).1 he)
  choose H ν Θ U oH cν sn idm cmp using fun i => ht p K Ω E A ϖ D hp pt td ov (n i) (μ i) ι (h i).1 fι
  have nz : Θ 0 ≠ 0 := fun z => by
    obtain ⟨σ, mσ, hσ⟩ := IR.J2.exists_padicInertia_extending_inertial_embedding ι (ι.comp (r e).toRingEquiv.toRingHom) ine
    have pw : ∀ (N : ℕ) t, ι (r (e ^ N) t) = (σ ^ N) (ι t) := fun N => by
      induction N with
      | zero => simp
      | succ N w => intro t; rw [pow_succ, pow_succ, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, w, hσ]; rfl
    have := Subgroup.quotient_finite_of_isOpen (H 0) (oH 0)
    have := Subgroup.quotient_finite_of_isOpen (U 0).toSubgroup (U 0).isOpen
    obtain ⟨a, a0, -, ma⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := H 0) Subgroup.index_ne_zero_of_finite ⟨σ, mσ⟩
    obtain ⟨b, b0, -, mb⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := (U 0).toSubgroup) Subgroup.index_ne_zero_of_finite e
    let s : H 0 := ⟨⟨σ, mσ⟩ ^ (a * b), by rw [pow_mul]; exact pow_mem ma b⟩
    obtain ⟨N, N0, w⟩ := G.exists_pow_eq_of_senOperator_eq sf hp (oH 0) (ν 0) 1 (cν 0) continuous_const (z ▸ sn 0) ⟨1, .of_forall fun s l _ _ => by
      simp [bc, Matrix.map_one (fun x : ℂ_[p] => s.1 • x) (smul_zero _) (smul_one _)]⟩ s
    rw [← cmp 0 (e ^ (a * b)) (by rw [pow_mul']; exact pow_mem mb a) s (fun t w l => by
      rw [show w = r (e ^ (a * b)) t from Subtype.ext (l.trans (hr _ _).symm)]; exact pw _ t), ← map_pow, ← pow_mul, MonoidHom.one_apply, one_pow] at w
    exact ne ((fo e).2 (dn e _ (mul_ne_zero (mul_ne_zero a0.ne' b0.ne') N0) w))
  have : CompactSpace (galoisPairSubgroup r ι) := isCompact_iff_compactSpace.1 (isClosed_galoisPairSubgroup r ι cr).isCompact
  obtain ⟨B, f, oB, cf, op, e'⟩ := exists_open_map_compatible_cyclotomicChar ((MonoidHom.snd E _).comp (galoisPairSubgroup r ι).subtype) (continuous_snd.comp continuous_subtype_val) (fun x => x.2.1)
    (((continuous_subtype_val.tendsto' (1 : padicInertiaSubgroup p) (1 : padicAbsGaloisGroup p) rfl).eventually (nn_lift r cr fr ι fι)).mono fun σ ⟨a, q⟩ => ⟨⟨(a, σ.1), σ.2, q⟩, rfl⟩)
  have : CompactSpace B := isCompact_iff_compactSpace.1 (B.isClosed_of_isOpen oB).isCompact
  have o := Od_inertiaCyclotomicChar_of_isOpen hp B oB
  generalize (inertiaCyclotomicChar p).comp B.subtype = χ' at e' o
  have cz : Continuous fun s : galoisPairSubgroup r ι => zC p (χ' (f s)) := ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).comp (o.cc.comp cf)
  obtain ⟨J, hJ⟩ := exists_openNormalSubgroup_of_eventually_nhds_one (Q := fun s : galoisPairSubgroup r ι => s.1.1 ∈ P ∧ ‖zC p (χ' (f s)) - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) (((P.isOpen.preimage (continuous_fst.comp continuous_subtype_val)).eventually_mem P.one_mem).and
    (((cz.sub continuous_const).norm.tendsto 1).eventually_le_const (by simpa using pow_pos (inv_prime_pos_and_le_half (p := p)).1 2)))
  have : CompactSpace J.toSubgroup := isCompact_iff_compactSpace.1 J.isClosed.isCompact
  obtain ⟨j, hj⟩ : ∃ j : J.toSubgroup →* E, ∀ s, j s = s.1.1.1 := ⟨(MonoidHom.fst E _).comp ((galoisPairSubgroup r ι).subtype.comp J.toSubgroup.subtype), fun _ => rfl⟩
  have cv : Continuous fun s : J.toSubgroup => s.1.1 := continuous_subtype_val.comp continuous_subtype_val
  have cj : Continuous j := (continuous_fst.comp cv).congr fun s => (hj s).symm
  have cg : Continuous fun s : J.toSubgroup => (⟨s.1.1.2, s.1.2.1⟩ : padicInertiaSubgroup p) := (continuous_snd.comp cv).subtype_mk _
  have jp : j.range ≤ P.toSubgroup := by rintro _ ⟨s, rfl⟩; exact hj s ▸ (hJ _ s.2).1
  obtain ⟨s, φ, -, b⟩ := exists_addMonoidHom_map_charpoly_roots_log_eq hp o (f := f.comp J.toSubgroup.subtype) (cf.comp continuous_subtype_val) (op.comp J.isOpen.isOpenMap_subtype_val) (fun s => (hJ _ s.2).2) (fun i => (μ i).comp j) Θ
    fun i => ⟨(h i).1.1.comp cj, fun e m => (h i).2.2 _ (Subgroup.commutator_mono jp jp ((map_commutator_eq _ j).le ⟨e, m, rfl⟩)), by
      obtain ⟨Q, w⟩ := sn i
      refine ⟨Q, (((cg.tendsto' 1 1 rfl).eventually (eventually_nhds_one_of_isOpen_subgroup (H i) (oH i) w)).and ((cj.tendsto' 1 1 j.map_one).eventually ((U i).isOpen.eventually_mem (U i).one_mem))).mono fun s ⟨⟨m, q⟩, u⟩ l l1 l2 => ?_⟩
      have e1 := cmp i (j s) u ⟨_, m⟩ fun y z v => by
        rw [show z = r (j s) y from Subtype.ext (v.trans (hr _ y).symm), hj]
        exact s.1.2.2 y
      have e2 : (fun x : ℂ_[p] => f.comp J.toSubgroup.subtype s • x) = fun x => s.1.1.2 • x := funext (e' s.1).2
      rw [MonoidHom.comp_apply, e1]
      exact (congrArg (fun g => SurfaceGroupOuterActions.bc (ν i ⟨_, m⟩) * Q.1.map g) e2).trans (q l l1 (l2.trans (congrArg (fun c : ℤ_[p]ˣ => zC p c) (e' s.1).1))), fun s => exists_tendsto_matrix_logarithm ((h i).2.1 (j s))⟩
  refine ⟨j s, φ, fun i z m => root_charpoly_idempotent_eq_zero_or_one (idm i) (b i ▸ Multiset.mem_map_of_mem φ m), ?_⟩
  have t := one_mem_charpoly_roots_of_idempotent (idm 0) nz
  rw [← b 0] at t
  obtain ⟨z, m, q⟩ := Multiset.mem_map.1 t
  exact ⟨z, m, q⟩
end ProPGrothendieck.SO.A.U
