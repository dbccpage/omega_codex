import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart01.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part24.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part34
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.SenOperator.Finiteness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.LieAlgebra.Logarithm

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.A
open Filter Topology Module Matrix AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.MarkedExtensions₂.B
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem a_lm {M : Type} [NormedCommRing M] [NormedAlgebra ℚ_[p] M] {u v A B : M} (a : laL p u A) (b : laL p v B) : laL p (u * v) (A + B) :=
  (mul_one A ▸ (a.mul (tendsto_pow_prime_pow_one_of_isLog b)).add b :).congr fun k => by simp only [Algebra.smul_def]; ring
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
theorem continuous_galois_hom_of_eventually_fixed {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (r : G →* Ω ≃ₐ[ℚ] Ω) (h : ∀ y, ∀ᶠ g in 𝓝 1, r g y = y) : Continuous r := continuous_of_continuousAt_one r fun s o => by
  obtain ⟨E, _, e⟩ := (krullTopology_mem_nhds_one_iff ..).1 (map_one r ▸ o)
  exact mem_of_superset (f := 𝓝 (1 : G)) (eventually_all.2 fun i => h (finBasis ℚ E i)) fun g m => e fun z => LinearMap.congr_fun ((finBasis ℚ E).ext (f₁ := (r g).toLinearMap ∘ₗ E.val.toLinearMap) (f₂ := E.val.toLinearMap) m) z
theorem exists_restriction_to_algebraic_numbers (ι : Ω →+* Qb p) : ∃ r : padicAbsGaloisGroup p →* Ω ≃ₐ[ℚ] Ω, Continuous r ∧ ∀ s y, ι (r s y) = s (ι y) := by
  let _ := ι.toAlgebra
  let r := (AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := Qb p) Ω).comp (MulSemiringAction.toAlgAut (padicAbsGaloisGroup p) ℚ (Qb p))
  have k s y : ι (r s y) = s (ι y) := AlgEquiv.restrictNormal_commutes _ Ω y
  exact ⟨r, continuous_galois_hom_of_eventually_fixed r fun y => ((SurfaceActionWeightCriterion.isLocallyConstant_algEquiv_apply₄ (ι y)).eventually_eq 1).mono fun s o => ι.injective ((k s y).trans o), k⟩
omit hp in
theorem exists_pow_of_eventually_nhds_one {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {R : G → Prop} (h : ∀ᶠ g in 𝓝 1, R g) (g) : ∃ k > 0, R (g ^ k) := by
  obtain ⟨V, hV⟩ := HyperbolicCurves.exists_openSubgroup_of_eventually_nhds_one₂ h
  have := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
  exact (Subgroup.exists_pow_mem_of_index_ne_zero (H := V.toSubgroup) Subgroup.index_ne_zero_of_finite g).imp fun k o => ⟨o.1, hV _ o.2.2⟩
section
variable (p2 : p ≠ 2) {N : OpenSubgroup (Ω ≃ₐ[ℚ] Ω)} {L : IntermediateField ℚ_[p] (Qb p)} [FiniteDimensional ℚ_[p] L] {θ : N.toSubgroup →* L} (c : Continuous θ)
  (h : ∀ ι, ∃ b ≠ (0 : ℂ_[p]), ∀ᶠ z in 𝓝 1, z ∈ MotivicMarkedExtensions.PairsOverPlace (p := p) N.toSubgroup.subtype ι → (θ z.1 : Qb p) * z.2 • b = b)
include p2 c h
set_option maxHeartbeats 400000 in
theorem a_lo (ι : Ω →+* Qb p) (s) (m : s ∈ padicInertiaSubgroup p) (g : N.toSubgroup) (o : ∀ y, ι (g.1 y) = s (ι y)) : ∃ k > 0, θ (g ^ k) = 1 := by
  classical
  obtain ⟨r, rc, hr⟩ := exists_restriction_to_algebraic_numbers ι
  let H := N.toSubgroup.comap (r.comp (padicInertiaSubgroup p).subtype)
  let f : H →* N.toSubgroup := MonoidHom.subgroupComap _ _
  have c2 : Continuous fun s : H => s.1.1 := continuous_subtype_val.comp continuous_subtype_val
  have fc : Continuous f := (rc.comp c2).subtype_mk _
  let b := (finBasis ℚ_[p] L).reindex (Fintype.equivFinOfCardEq (AlgHom.card ℚ_[p] L (Qb p))).symm
  let ρ : L →* Matrix _ _ ℚ_[p] := ⟨⟨fun x => (Algebra.leftMulMatrix b x)ᵀ, by simp⟩, fun x y => by simp only [mul_comm x, map_mul, transpose_mul]⟩
  choose t ht using fun τ : L →ₐ[ℚ_[p]] Qb p => (⟨.ofBijective (τ.liftNormal _) (AlgHom.normal_bijective ..), τ.liftNormal_commutes _⟩ : ∃ t : padicAbsGaloisGroup p, ∀ x : L, t x = τ x)
  choose β β0 hβ using fun τ => h ((t τ)⁻¹.toRingEquiv.toRingHom.comp ι)
  have u : IsUnit (of fun i (τ : L →ₐ[ℚ_[p]] Qb p) => τ (b i)) := mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero (mulVecLin _)).2 fun x o => funext (Fintype.linearIndependent_iff.1 (linearIndependent_algHom_toLinearMap ℚ_[p] L (Qb p)) x
    (b.ext fun i => by simpa [mulVec, dotProduct, mul_comm] using congrFun o i)))
  obtain ⟨Q, hQ⟩ : ∃ Q : GL _ ℂ_[p], ∀ i τ, Q.1 i τ = algebraMap _ _ (τ (b i)) * t τ • β τ := ((u.map (algebraMap _ ℂ_[p]).mapMatrix).mul (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun τ => ((smul_ne_zero_iff_ne (t τ)).2 (β0 τ)).isUnit))).imp fun Q o i τ => (congrFun₂ o i τ).trans (mul_diagonal ..)
  have oH : IsOpen (H : Set (padicInertiaSubgroup p)) := N.isOpen.preimage (rc.comp continuous_subtype_val)
  have := SO.G.sen_fin p2 oH (ρ.comp (θ.comp f)) ((((Algebra.leftMulMatrix b).toLinearMap.continuous_of_finiteDimensional.comp c).comp fc).matrix_transpose)
    ⟨Q, by
      filter_upwards [eventually_all.2 fun τ => ((fc.prodMk (show Continuous fun s : H => (t τ)⁻¹ * s.1.1 * t τ by fun_prop)).tendsto' 1 1 (by simp [Prod.ext_iff])).eventually (hβ τ),
        eventually_all.2 fun τ : L →ₐ[ℚ_[p]] Qb p => eventually_all.2 fun i => ((stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) (τ (b i))).preimage c2).mem_nhds (x := 1) rfl] with s a1 a2 l _ _
      refine Matrix.ext fun i τ => mul_apply.trans ?_
      have q : algebraMap _ ℂ_[p] (τ (θ (f s))) * s.1.1 • t τ • β τ = t τ • β τ := (congrArg₂ (· * ·) ((padicAbsGalois_smul_coe ..).trans (congrArg _ (ht τ _))).symm ((mul_smul ..).symm.trans (.trans (congrArg (· • β τ) (by simp [mul_assoc])) (mul_smul ..)))).trans
        ((smul_mul' (t τ) _ _).symm.trans (congrArg (t τ • ·) (a1 τ fun y => (congrArg ⇑(t τ)⁻¹ (hr s y)).trans (by simp))))
      have v := congrArg (fun x => algebraMap _ ℂ_[p] (τ x)) (b.sum_repr (θ (f s) * b i))
      have w j : s.1.1 • Q.1 j τ = algebraMap _ _ (τ (b j)) * s.1.1 • t τ • β τ := (congrArg (s.1.1 • ·) (hQ j τ)).trans ((smul_mul' ..).trans (congrArg (· * _) ((padicAbsGalois_smul_coe ..).trans (congrArg _ (a2 τ j)))))
      rw [smul_zero, NormedSpace.exp_zero, one_mul, hQ]
      refine (Finset.sum_congr rfl fun j _ => congrArg (HMul.hMul (algebraMap _ ℂ_[p] (ρ (θ (f s)) i j))) ((Subgroup.smul_def s.1 (Q.1 j τ)).trans (w j))).trans ?_
      refine .trans ?_ ((mul_assoc ..).trans (congrArg _ q))
      refine (Finset.sum_congr rfl fun j _ => (mul_assoc ..).symm).trans ((Finset.sum_mul ..).symm.trans (congrArg (· * _) ?_))
      simp only [map_sum, map_mul, Algebra.smul_def, AlgHom.commutes, ← Algebra.leftMulMatrix_eq_repr_mul] at v
      exact v.trans (mul_comm ..)⟩
  have i1 : CompactSpace (padicInertiaSubgroup p) := isCompact_iff_compactSpace.1 (InfiniteGalois.fixingSubgroup_isClosed _).isCompact
  have i2 : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen oH).isCompact
  have q : r s = g := AlgEquiv.ext fun y => ι.injective ((hr s y).trans (o y).symm)
  refine (exists_pow_of_eventually_nhds_one this ⟨⟨s, m⟩, show r s ∈ N from q ▸ g.2⟩).imp fun k => .imp_right fun z => Algebra.leftMulMatrix_injective b (transpose_injective ?_)
  rw [← show f ⟨⟨s, m⟩, _⟩ = g from Subtype.ext q, ← map_pow]
  exact z.trans (by simp)
theorem isOfFinOrder_of_weight_zero (ar : MeasureValuedCocycles.CyclotomicArithmeticCondition) (e) : IsOfFinOrder (θ e) := by
  have : CompactSpace N.toSubgroup := isCompact_iff_compactSpace.1 N.isClosed.isCompact
  obtain ⟨U, hU⟩ := HyperbolicCurves.exists_openSubgroup_of_eventually_nhds_one₂ (((c.sub (continuous_const (y := 1))).norm.tendsto' 1 0 (by simp)).eventually (ge_mem_nhds (pow_pos (inv_prime_pos_and_le_half (p := p)).1 2)))
  choose! l hl using fun g m => exists_isLog_of_norm_sub_one_le (hU g m)
  let V : OpenSubgroup (Ω ≃ₐ[ℚ] Ω) := ⟨U.toSubgroup.map N.toSubgroup.subtype, N.isOpen.isOpenMap_subtype_val _ U.isOpen⟩
  let j : V.toSubgroup →* N.toSubgroup := Subgroup.inclusion (Subgroup.map_subtype_le _)
  have m g : j g ∈ U := (Subgroup.mem_map_iff_mem Subtype.val_injective).1 g.2
  have la g g' : l (j (g * g')) = l (j g) + l (j g') := tendsto_nhds_unique (hl _ (m _)) (by rw [map_mul, map_mul]; exact a_lm (hl _ (m g)) (hl _ (m g')))
  have cj : Continuous (θ ∘ j) := c.comp (continuous_subtype_val.subtype_mk _)
  have lc : Continuous (l ∘ j) := by
    refine .congr ((continuous_iff_continuousAt (f := fun g => l (j g) - θ (j g)) |>.2 fun g => tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun x => (congrArg _ (by ring)).trans_le (norm_log_sub_log_sub_le_half (hU _ (m x)) (hU _ (m g)) (hl _ (m x)) (hl _ (m g)))) ((continuous_const.mul (cj.sub continuous_const).norm).tendsto' g 0 (by simp)))).add cj) fun g => sub_add_cancel ..
  have : CompactSpace V.toSubgroup := isCompact_iff_compactSpace.1 V.isClosed.isCompact
  obtain ⟨k, k0, o⟩ := exists_pow_of_eventually_nhds_one (U.isOpen.mem_nhds U.one_mem) e
  have z : l (e ^ k) = 0 := (forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun τ => by
    have ct := τ.continuous_of_finiteDimensional.comp lc
    obtain ⟨C, hC⟩ := (isCompact_range ct).isBounded.exists_norm_le
    obtain ⟨x, hx⟩ := NormedField.exists_lt_norm ℚ_[p] C
    have x0 := ((norm_nonneg _).trans (hC _ ⟨1, rfl⟩)).trans_lt hx
    let ψ : V.toSubgroup →* Multiplicative ℤ_[p] := .mk' (fun g => .ofAdd ⟨τ (l (j g)) / x, by rw [norm_div, div_le_one x0]; exact (hC _ ⟨g, rfl⟩).trans hx.le⟩) fun a b => Subtype.ext (show _ / x = _ / x + _ / x by rw [la, map_add, add_div])
    have := (ar p ℚ Ω).2.2 V ψ ((ct.div_const x).subtype_mk _) fun w g i => by
      obtain ⟨ι, s, a, b⟩ := IR.SingleIrreducibleLayer.hp_loc p w.1 w.2.1 w.2.2 g.1 i
      obtain ⟨k, k0, q⟩ := a_lo p2 c h ι s ((mem_padicInertiaSubgroup_iff s).2 b) (j g) a
      have := tendsto_nhds_unique (isLog_pow (hl _ (m g)) k) ((map_pow θ _ k).symm.trans q ▸ log_one_eq_zero)
      exact Subtype.ext (show τ (l (j g)) / x = 0 by simp [(smul_eq_zero.1 this).resolve_left k0.ne'])
    exact (div_eq_zero_iff.1 (congrArg Subtype.val (DFunLike.congr_fun this ⟨_, _, o, rfl⟩))).resolve_right (norm_pos_iff.1 x0)
  have := norm_log_sub_log_sub_le_half (hU _ o) (v := 1) (by simp) (z ▸ hl _ o) log_one_eq_zero
  rw [sub_self, zero_sub, norm_neg] at this
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨k, k0, (map_pow ..).symm.trans (sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith)))⟩
end
theorem a_op {Δ E : Type} [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ] [CompactSpace Δ] [Group E] [TopologicalSpace E] [T2Space E] {f : Δ →* E} (c : Continuous f) (s : Function.Surjective f) : IsOpenQuotientMap f :=
  MonoidHom.isOpenQuotientMap_of_isQuotientMap (c.isClosedMap.isQuotientMap c s)
theorem weight_prod_sum {K Ω Γ I : Type} [Field K] [Field Ω] [Algebra K Ω] [Group Γ] [TopologicalSpace Γ] {π : Γ →* Ω ≃ₐ[K] Ω} [Fintype I] {θ : I → Γ → ℂ_[p]} {ι} {m : I → ℤ} (h : ∀ i, HasWeightAtEmbedding π (θ i) ι (m i)) : HasWeightAtEmbedding π (∏ i, θ i ·) ι (∑ i, m i) := by
  choose b b0 h using h
  exact ⟨∏ i, b i, Finset.prod_ne_zero_iff.2 fun i _ => b0 i, (eventually_all.2 h).mono fun z a o => by
    rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun i _ => a i o, Finset.prod_mul_distrib, show z.2 • ∏ i, b i = ∏ i, z.2 • b i from map_prod (MulSemiringAction.toRingHom _ ℂ_[p] z.2) .., ← map_prod, ← Units.coe_prod, ← show padicCyclotomicChar z.2 ^ ∑ i, m i = ∏ i, padicCyclotomicChar z.2 ^ m i from map_prod (zpowersHom _ (padicCyclotomicChar z.2)) (fun i => Multiplicative.ofAdd (m i)) _]⟩
theorem normToRationals_of (ar : MeasureValuedCocycles.CyclotomicArithmeticCondition) : NormToRationals := by
  intro p hp K Ω Γ _ _ _ _ _ _ _ _ π₀ p2 c₀ o₀
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : IsAlgClosure ℚ Ω := ⟨‹_›, .trans ℚ K Ω⟩
  let r := MulSemiringAction.toAlgAut (Ω ≃ₐ[K] Ω) ℚ Ω
  have rc : Continuous r := continuous_galois_hom_of_eventually_fixed r fun y => (SurfaceActionWeightCriterion.isLocallyConstant_algEquiv_apply₄ y).eventually_eq 1
  have : FiniteDimensional ℚ (IsScalarTower.toAlgHom ℚ K Ω).fieldRange := (AlgEquiv.ofInjectiveField _).toLinearEquiv.finiteDimensional
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (((Subgroup.isOpen_mono (H₂ := r.range) (fun s (m : s ∈ (IsScalarTower.toAlgHom ℚ K Ω).fieldRange.fixingSubgroup) => ⟨.ofRingEquiv (f := s.toRingEquiv) fun y => m ⟨_, y, rfl⟩, rfl⟩) (IntermediateField.fixingSubgroup_isOpen _)).isOpenMap_subtype_val.comp
    (a_op (rc.subtype_mk _) r.rangeRestrict_surjective).isOpenMap) _ o₀) ⟨1, one_mem _, map_one r⟩
  let π := r.comp π₀
  have c : Continuous π := rc.comp c₀
  let G : OpenSubgroup Γ := N.toOpenSubgroup.comap π c
  let f : G.toSubgroup →* N.toSubgroup := π.subgroupComap _
  have : CompactSpace G.toSubgroup := isCompact_iff_compactSpace.1 G.isClosed.isCompact
  have fs : Function.Surjective f := fun n => let ⟨_, ⟨e, rfl⟩, o⟩ := hN n.2; ⟨⟨e, show π e ∈ N from (show π e = n from o) ▸ n.2⟩, Subtype.ext o⟩
  have fo := a_op (f := f) ((c.comp continuous_subtype_val).subtype_mk _) fs
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have := Fintype.ofFinite (_ ⧸ N.toSubgroup)
  obtain ⟨w, wm, wp⟩ := (Ideal.span {(p : NumberField.RingOfIntegers Ω)}).exists_le_maximal fun o => (Nat.prime_iff_prime_int.1 hp.out).not_unit (
    (isUnit_map_iff (algebraMap ℤ (NumberField.RingOfIntegers Ω)) (p : ℤ)).1 (by simpa using o))
  obtain ⟨cc, ⟨t₀, -, t0⟩⟩ := (ar p ℚ Ω).imp_right (·.1 ⟨w, wm, wp (Ideal.subset_span rfl)⟩)
  have i0 := N.toSubgroup.index_ne_zero_of_finite
  let t : N.toSubgroup := ⟨_, N.toSubgroup.pow_index_mem t₀⟩
  choose e he using fun q : _ ⧸ N.toSubgroup => fs (MulAut.conjNormal q.out⁻¹ t)
  refine ⟨_, (e <| (Fintype.equivFin _).symm ·), cy p ℚ Ω t ^ Fintype.card (_ ⧸ N.toSubgroup), fun o => t0 ((map_pow (cy p ℚ Ω) t₀ _ ▸ o.of_pow Fintype.card_ne_zero).of_pow i0), fun w θ L cθ _ hL wt pu => ?_⟩
  rw [(Fintype.equivFin _).symm.prod_comp fun q => θ (e q)]
  obtain ⟨ι₀⟩ : Nonempty (Ω →ₐ[ℚ] Qb p) := ⟨IsAlgClosed.lift⟩
  obtain ⟨A, a1, a2, a3⟩ := mem_nhds_iff.1 (hL.and (show ∀ᶠ e in 𝓝 1, π e = 1 → θ e = 1 from let ⟨_, b, b0, h⟩ := wt ι₀
    (((Continuous.prodMk_left 1).tendsto' 1 1 rfl).eventually h).mono fun e h o => mul_right_cancel₀ b0 ((h fun y => congrArg ι₀ (DFunLike.congr_fun o y)).trans (congrArg₂ _ (by simp) (one_smul (padicAbsGaloisGroup p) b)))))
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one a2 a3
  have := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
  obtain ⟨M, M0, hM⟩ : ∃ M ≠ 0, ∀ e, (∃ x ∈ L, θ (e ^ M) = x) ∧ (π (e ^ M) = 1 → θ (e ^ M) = 1) := ⟨_, V.toSubgroup.index_ne_zero_of_finite, fun e => a1 (hV (V.toSubgroup.pow_index_mem e))⟩
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : N.toSubgroup →* ℂ_[p]ˣ, ∀ e, ϑ (f e) = θ e ^ M := ⟨f.liftOfSurjective fs ⟨(θ.toHomUnits ^ M).comp G.toSubgroup.subtype, fun e o => Units.ext ((map_pow ..).symm.trans ((hM e).2 (by rw [map_pow, show π e = 1 from congrArg Subtype.val o, one_pow])))⟩,
    fun e => congrArg Units.val (f.liftOfRightInverse_comp_apply _ _ _ e)⟩
  have cj (a) : Continuous (MulAut.conjNormal (H := N.toSubgroup) a) := (show Continuous fun n : N.toSubgroup => a * n * a⁻¹ by fun_prop).subtype_mk _
  have w1 (θ : N.toSubgroup → ℂ_[p]) (ι : Ω →+* Qb p) (a : Ω ≃ₐ[ℚ] Ω) (m) : HasWeightAtEmbedding N.toSubgroup.subtype θ (ι.comp a) m → HasWeightAtEmbedding N.toSubgroup.subtype (θ <| MulAut.conjNormal a⁻¹ ·) ι m := .imp fun b => .imp_right fun h =>
    ((((cj a⁻¹).prodMap continuous_id).tendsto' 1 1 (by simp [Prod.ext_iff])).eventually h).mono fun z h o => h fun y => (congrArg ι (by simp)).trans (o (a y))
  choose m hm using fun ι : Ω →+* Qb p => show ∃ m, HasWeightAtEmbedding N.toSubgroup.subtype (ϑ ·) ι m from let ⟨m, h⟩ := wt ι; ⟨_, (weight_prod_sum fun _ : Fin M => h).imp fun b => .imp_right fun h => mem_of_superset (
    (show Prod.map f id 1 = (1 : N.toSubgroup × padicAbsGaloisGroup p) from Prod.ext (map_one f) rfl) ▸ (fo.isOpenMap.prodMap .id).image_mem_nhds (x := 1) (((continuous_subtype_val.prodMap continuous_id).tendsto' 1 1 rfl).eventually h) :) (by rintro _ ⟨z, h, rfl⟩ o; simpa [hϑ] using h o)⟩
  let Θ : N.toSubgroup →* ℂ_[p]ˣ := ∏ q : _ ⧸ N.toSubgroup, ϑ.comp (MulAut.conjNormal q.out⁻¹).toMonoidHom
  have hΘ n : (Θ n : ℂ_[p]) = ∏ q : _ ⧸ N.toSubgroup, (ϑ (MulAut.conjNormal q.out⁻¹ n) : ℂ_[p]) := by simp [Θ]
  obtain ⟨s, w2⟩ : ∃ s, ∀ ι : Ω →+* Qb p, HasWeightAtEmbedding N.toSubgroup.subtype (Θ ·) ι s := ⟨∑ q : _ ⧸ N.toSubgroup, m ((ι₀ : Ω →+* Qb p).comp q.out), fun ι => by
    let _ := ι.toAlgebra
    obtain ⟨a, o⟩ : ∃ a : Ω ≃ₐ[ℚ] Ω, ι.comp (a : Ω →+* Ω) = (ι₀ : Ω →+* Qb p) := ⟨ι₀.restrictNormal' Ω, RingHom.ext (ι₀.restrictNormal_commutes Ω)⟩
    refine (congrArg (HasWeightAtEmbedding _ · ι _) (funext fun n => ?_)).mpr (w1 _ ι a _ (by rw [o]; exact weight_prod_sum fun q : _ ⧸ N.toSubgroup => w1 _ ι₀ q.out _ (hm _)))
    rw [hΘ, ← Equiv.prod_comp (MulAction.toPerm a)]
    refine Finset.prod_congr rfl fun q _ => ?_
    obtain ⟨h, u⟩ := QuotientGroup.mk_out_eq_mul N.toSubgroup (a * q.out)
    rw [show MulAction.toPerm a q = ↑(a * q.out) from (MulAction.Quotient.mk_smul_out ..).symm, u, show MulAut.conjNormal (a * q.out * h)⁻¹ n = h⁻¹ * MulAut.conjNormal q.out⁻¹ (MulAut.conjNormal a⁻¹ n) * h from Subtype.ext (by simp [mul_assoc])]
    simp⟩
  let χ := (Units.map (zC p).toMonoidHom).comp ((cy p ℚ Ω).comp N.toSubgroup.subtype)
  let i := (algebraMap (Qb p) ℂ_[p]).comp (algebraMap L _)
  choose κ hκ using fun n => show ((χ ^ s / Θ) n : ℂ_[p]) ∈ i.fieldRange by
    simp only [MonoidHom.div_apply, MonoidHom.zpow_apply, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, hΘ]
    exact div_mem (zpow_mem (RingHom.mem_fieldRange.2 ⟨algebraMap ℚ_[p] L (cy p ℚ Ω n : ℤ_[p]), rfl⟩) _) (prod_mem fun q _ => (fs (MulAut.conjNormal q.out⁻¹ n)).elim fun e o => (hM e).1.elim fun x h => ⟨⟨x, h.1⟩, h.2.symm.trans (by rw [← o, hϑ, map_pow])⟩)
  have cϑ : Continuous fun n => (ϑ n : ℂ_[p]) := fo.isQuotientMap.continuous_iff.2 (((cθ.comp continuous_subtype_val).pow M).congr fun e => (hϑ e).symm)
  have fin n : IsOfFinOrder ((χ ^ s / Θ) n : ℂ_[p]) := hκ n ▸ i.toMonoidHom.isOfFinOrder (isOfFinOrder_of_weight_zero p2 (θ := ⟨⟨κ, i.injective (by simp [hκ])⟩, fun a b => i.injective (by simp only [hκ, map_mul, Units.val_mul])⟩)
    ((UniformSpace.Completion.coe_isometry.isEmbedding.comp .subtypeVal).continuous_iff.2 ((((((SurfaceActionWeightCriterion.isometry_zC (p := p)).continuous.comp (Units.continuous_val.comp ((cc.comp continuous_subtype_val).zpow s)))).div
      (continuous_finsetProd _ fun (q : _ ⧸ N.toSubgroup) _ => cϑ.comp (cj q.out⁻¹)) fun n => hΘ n ▸ (Θ n).ne_zero)).congr fun n => .trans (by simp [hΘ, χ, ← map_zpow]) (hκ n).symm)) (fun ι => (w2 ι).imp fun b => .imp_right (.mono · fun z h o => by
      have := h o
      rw [show padicCyclotomicChar z.2 = cy p ℚ Ω z.1 from CurvesBelowTowersStatements.chi_eq p ι z.1.1.toRingEquiv z.2.toRingEquiv o] at this
      refine (congrArg (· * _) (hκ z.1)).trans (mul_left_cancel₀ (Θ z.1).ne_zero (this ▸ ?_))
      simp [χ, ← map_zpow, ← mul_assoc, mul_div_cancel₀])) ar n)
  obtain ⟨g, ι, q, q1, q2, h⟩ := pu (Finset.univ.image fun q : _ ⧸ N.toSubgroup => q.out⁻¹.toRingEquiv) _ (G.isOpen.mem_nhds G.one_mem)
  choose u u1 u2 β u3 u4 using fun q => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))
  obtain ⟨n, hn⟩ : ∃ n : N.toSubgroup, n.1.toRingEquiv = g := ⟨MulAut.conjNormal (1 : _ ⧸ N.toSubgroup).out (f ⟨_, u1 1⟩), RingEquiv.ext fun y => (congrArg _ (DFunLike.congr_fun (u2 1) _)).trans
    ((AlgEquiv.apply_symm_apply ..).trans (congrArg g (AlgEquiv.apply_symm_apply ..)))⟩
  have k : ((χ ^ s / Θ) n : ℂ_[p]) = algebraMap _ _ ((q : Qb p) ^ s / ∏ j, β j ^ M) := by
    simp only [MonoidHom.div_apply, MonoidHom.zpow_apply, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, hΘ, map_div₀, map_zpow₀, map_natCast, map_prod, map_pow]
    exact congrArg₂ (· ^ s / ·) ((congrArg (zC p) (hn ▸ q2 :)).trans (map_natCast ..)) (Finset.prod_congr rfl fun j _ => by
      rw [← show f ⟨_, u1 j⟩ = MulAut.conjNormal j.out⁻¹ n from Subtype.ext (AlgEquiv.ext fun y => RingEquiv.congr_fun (hn ▸ u2 j :) y), hϑ, u3]; rfl)
  have := congrArg (· ^ 2) (ι.toMonoidHom.isOfFinOrder ((Function.Injective.isOfFinOrder_iff (f := (algebraMap (Qb p) ℂ_[p]).toMonoidHom) (RingHom.injective _)).1 (k ▸ fin n))).norm_eq_one
  have q0 : (1 : ℝ) < q := Nat.one_lt_cast.2 q1
  replace : s * 2 = w * Fintype.card (_ ⧸ N.toSubgroup) * M := zpow_right_injective₀ (one_pos.trans q0) q0.ne' (by
    simpa [div_pow, ← Finset.prod_pow, pow_right_comm _ M, u4, _root_.zpow_mul, zpow_ofNat, div_eq_one_iff_eq, zpow_ne_zero, (one_pos.trans q1).ne'] using this)
  refine .of_pow ?_ M0
  have := Units.isOfFinOrder_val.2 ((Units.isOfFinOrder_val.1 (fin t)).zpow (i := -2))
  rw [MonoidHom.div_apply, MonoidHom.zpow_apply, div_zpow, ← _root_.zpow_mul, mul_neg, ‹s * 2 = _›, show _ / Θ t ^ (-2 : ℤ) = ((χ t ^ Fintype.card (_ ⧸ N.toSubgroup)) ^ (-w)) ^ M * Θ t ^ 2 by rw [div_eq_mul_inv]; group] at this
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, hΘ, ← he, hϑ, Finset.prod_pow] at this
  rw [mul_comm, mul_pow, pow_right_comm]
  convert this using 3
  exact congrArg Units.val ((map_zpow (Units.map (zC p).toMonoidHom) ..).trans (congrArg (· ^ _) (map_pow ..)))
end ProPGrothendieck.MonodromyTensorLemmas.A
