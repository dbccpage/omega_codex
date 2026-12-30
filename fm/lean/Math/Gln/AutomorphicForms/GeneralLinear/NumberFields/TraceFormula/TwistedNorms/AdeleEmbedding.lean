import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedNorms.CyclicActionOnCompletion

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate ENNReal NNReal Pointwise ContDiff Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.TwistedTrace
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg GeneralLinearForms.Main.Top
open GeneralLinearForms.JacquetLanglandsSteinberg hiding Splits
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi SimpleSupercuspidalTypeProps IsPositiveScalarInvariant mu0)
open GeneralLinearForms.NoTransfers (nrm Cyc Splits Eta)
open RamanujanBound.Statement (HasSatake)
open Module (finrank)


variable {k : Type} [Field k] [NumberField k] {K : Type} [Field K] [NumberField K]
theorem ex_map (φ : k →+* K) : ∃ (s : Ad k →+* Ad K) (sE : EE k →ₐ[ℝ] EE K) (π : Pl K → Pl k) (t : ∀ w, (π w).adicCompletion k →+* w.adicCompletion K),
    Continuous s ∧ (∀ x, s (algebraMap k _ x) = algebraMap K _ (φ x)) ∧ (∀ x, pinf (s x) = sE (pinf x)) ∧ (∀ e, s (infiniteInclusion e) = infiniteInclusion (sE e)) ∧
    (∀ w x, pv w (s x) = t w (pv (π w) x)) ∧
    (∀ w x, ‖x‖ ≤ 1 → ‖t w x‖ ≤ 1) ∧ ∀ w (x : 𝓞 k) (y : 𝓞 K), φ x = y → (x ∈ (π w).asIdeal ↔ y ∈ w.asIdeal) := by
  let := φ.toAlgebra
  have := s_Ra_adelesLocallyCompact k
  have := s_Ra_adelesLocallyCompact K
  obtain ⟨X⟩ := adelicAnalysis_aux_four_holds k K
  refine ⟨X.ι, X.ιE, fun w => w.under (𝓞 k), fun w => X.loc w _ rfl, X.cont, X.alg, X.inf,
    Proofs₂.QuadraticExtensionData.ext_iota_einf_eq_einf_iotaE (adelic_analysis_basis_statement k) (adelic_analysis_basis_statement K) X, fun w => X.fin w _ rfl, fun w x h => ?_, fun w x y h => ?_⟩
  · rw [Valued.toNormedField.norm_le_one_iff] at h ⊢
    rw [X.val]; exact pow_le_one' h _
  · obtain rfl : algebraMap (𝓞 k) (𝓞 K) x = y := RingOfIntegers.ext h
    rfl

variable [Algebra k K] (X : Ext k K)
theorem loc_int (w : Pl K) (v : Pl k) (h) (x) : ‖X.loc w v h x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
  rw [Valued.toNormedField.norm_le_one_iff, Valued.toNormedField.norm_le_one_iff, X.val, pow_le_one_iff (w.asIdeal.ramificationIdx_pos (𝓞 k)).ne']
theorem localEmbedding_mem_integersAbove_iff (v : Pl k) (x) : lv X v x ∈ IntegersAbove K v ↔ ‖x‖ ≤ 1 := by simp only [mem_integersAbove_iff, localEmbedding_apply₃, loc_int, forall_const]
theorem pv_surjective (v : Pl k) : Function.Surjective (pv v) := fun x => ⟨_, ((adelic_analysis_basis_statement k).ev v x).2.1⟩
theorem pinf_surjective : Function.Surjective (pinf (k := k)) := fun x => ⟨_, ((adelic_analysis_basis_statement k).infiniteEmbeddingComponents x).1⟩
theorem continuous_localEmbedding₃ (v : Pl k) : Continuous (lv X v) := by
  have : lv X v = fun x => ProjectionToCompletionsAbove v (X.ι (ev v x)) := funext fun x => by rw [Pv_iota_eq_lv_pv, ((adelic_analysis_basis_statement k).ev v x).2.1]
  rw [this]; exact (continuous_Pv v).comp (X.cont.comp ((adelic_analysis_basis_statement k).cont.2.2 v).2)
theorem isClosedEmbedding_lv (v : Pl k) : IsClosedEmbedding (lv X v) := by
  have : CharZero (v.adicCompletion k) := charZero_of_injective_algebraMap (algebraMap k _).injective
  let : NontriviallyNormedField (v.adicCompletion k) := .ofNormNeOne
    ⟨_, Nat.cast_ne_zero.2 (HeightOneSpectrum.one_lt_absNorm v).ne_bot, (Proofs₂.AdeleNormBasics.nrm_q v).ne⟩
  let := (lv X v).toAlgebra
  have : ContinuousSMul (v.adicCompletion k) (CompletionsAbove K v) := ⟨((continuous_localEmbedding₃ X v).comp continuous_fst).mul continuous_snd⟩
  exact LinearMap.isClosedEmbedding_of_injective (f := Algebra.linearMap (v.adicCompletion k) (CompletionsAbove K v)) (LinearMap.ker_eq_bot.2 (lv X v).injective)
theorem ιE_emb : IsClosedEmbedding X.ιE := (AddMonoidHomClass.isometry_of_norm X.ιE X.iso).isClosedEmbedding
theorem ι_inj : Function.Injective X.ι := fun x y h => (adelic_analysis_basis_statement k).ext _ _ ((ιE_emb X).injective (by rw [← X.inf, ← X.inf, h])) fun v =>
  (lv X v).injective (by rw [← Pv_iota_eq_lv_pv, ← Pv_iota_eq_lv_pv, h])
theorem ι_emb : IsClosedEmbedding X.ι := by
  have := s_Ra_adelesLocallyCompact k
  have := s_Ra_adelesLocallyCompact K
  have B := adelic_analysis_basis_statement K
  refine .of_continuous_injective_isClosedMap X.cont (ι_inj X) (isProperMap_iff_isCompact_preimage.2 ⟨X.cont, fun L hL => ?_⟩).isClosedMap
  have mono : ∀ (M N : ℕ) (x : Ad K), M ∣ N → IsIntegralAdele₂ ((M : Ad K) * x) → IsIntegralAdele₂ ((N : Ad K) * x) := by
    rintro M _ x ⟨c, rfl⟩ h w
    rw [mul_comm M, Nat.cast_mul, mul_assoc, map_mul, norm_mul, map_natCast]
    exact mul_le_one₀ (Proofs₂.AdeleNormBasics.nrm_nat w c) (norm_nonneg _) (h w)
  obtain ⟨N, hN⟩ := hL.elim_directed_cover (fun N : ℕ => {x | IsIntegralAdele₂ ((N.factorial : Ad K) * x)})
    (fun N => B.opn.isOpen.preimage (continuous_const_mul _)) (fun x _ => by
      obtain ⟨N, h0, h⟩ := B.den x
      exact Set.mem_iUnion.2 ⟨N, mono _ _ x (Nat.dvd_factorial (Nat.pos_of_ne_zero h0) le_rfl) h⟩)
    (Monotone.directed_le fun M N h x => mono _ _ x (Nat.factorial_dvd_factorial h))
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn (B.cont.1.comp (continuous_const_mul (N.factorial : Ad K))).continuousOn
  refine ((adelic_analysis_box_statement k C).image (continuous_const_mul (algebraMap k (Ad k) (N.factorial : k)⁻¹))).of_isClosed_subset
    (hL.isClosed.preimage X.cont) fun x hx => ⟨N.factorial * x, ⟨?_, fun v => ?_⟩, ?_⟩
  · rw [← X.iso, ← X.inf, map_mul X.ι, map_natCast]; exact hC _ hx
  · rw [← localEmbedding_mem_integersAbove_iff X, ← Pv_iota_eq_lv_pv, map_mul X.ι, map_natCast, mem_integersAbove_iff]; exact fun w => hN hx w.1
  · dsimp only
    rw [← mul_assoc, ← map_natCast (algebraMap k (Ad k)), ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 N.factorial_ne_zero), map_one, one_mul]
theorem ι_den (P : AddSubgroup (Ad K)) (hP : IsClosed (P : Set (Ad K))) (h : ∀ c y, X.ι c * algebraMap K _ y ∈ P) (x) : x ∈ P := by
  have := s_Ra_adelesLocallyCompact k
  have := s_Ra_adelesLocallyCompact K
  refine (adelic_analysis_strong_approximation K).2.2.2.2.1.induction_on x hP fun ⟨ξ, e⟩ => add_mem (by simpa using h 1 ξ) ?_
  dsimp only
  rw [← (mixedEmbedding.latticeBasis K).sum_repr e, map_sum]
  refine sum_mem fun i _ => ?_
  have := h (infiniteInclusion (algebraMap ℝ _ ((mixedEmbedding.latticeBasis K).repr e i))) (integralBasis K i)
  rwa [Proofs₂.QuadraticExtensionData.ext_iota_einf_eq_einf_iotaE (adelic_analysis_basis_statement k) (adelic_analysis_basis_statement K), mul_comm, Proofs₂.QuadraticExtensionData.algebraMap_mul_infiniteAdele (adelic_analysis_basis_statement K), AlgHom.commutes, mul_comm,
    ← Algebra.smul_def, ← mixedEmbedding.latticeBasis_apply] at this
theorem isCyclicCompletion_adele (σ : Gal(K/k)) (s : Ad K →+* Ad K) (sE : EE K →ₐ[ℝ] EE K) (c : Continuous s) (h : ∀ x, s (algebraMap K _ x) = algebraMap K _ (σ x))
    (h1 : ∀ x, pinf (s x) = sE (pinf x)) (h2 : ∀ e, s (infiniteInclusion e) = infiniteInclusion (sE e)) : IsCyclicCompletion σ (algebraMap k _) (algebraMap K _) X.ι s := by
  have := s_Ra_adelesLocallyCompact k
  have := s_Ra_adelesLocallyCompact K
  have e1 : ∀ ξ : k, s (X.ι (algebraMap k _ ξ)) = X.ι (algebraMap k _ ξ) := fun ξ => by rw [X.alg, h, AlgEquiv.commutes]
  refine ⟨c, h, fun x => ?_, X.alg, ι_inj X, (ι_emb X).isClosed_range, ι_den X⟩
  refine (adelic_analysis_strong_approximation k).2.2.2.2.1.induction_on x (isClosed_eq (c.comp X.cont) X.cont) fun ⟨ξ, e⟩ => ?_
  have : (sE.comp X.ιE).toLinearMap = X.ιE.toLinearMap := (mixedEmbedding.latticeBasis k).ext fun i => by
    simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, mixedEmbedding.latticeBasis_apply, ← ((adelic_analysis_basis_statement k).alg _).1, ← X.inf, ← h1, e1]
  simp only [map_add, e1, Proofs₂.QuadraticExtensionData.ext_iota_einf_eq_einf_iotaE (adelic_analysis_basis_statement k) (adelic_analysis_basis_statement K), h2]
  exact congrArg (_ + infiniteInclusion ·) (DFunLike.congr_fun this e)
theorem embedding_realScalar_eq_finrank_mul (t : ℝ) : X.ιu (zr k t) = zr K (finrank k K * t) := Units.ext <| (adelic_analysis_basis_statement K).ext _ _ (by
    have : (finrank k K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    change pinf (X.ι _) = _
    rw [X.inf, ((adelic_analysis_logarithm_statement k).zr _).2.1, ((adelic_analysis_logarithm_statement K).zr _).2.1, AlgHom.commutes, ← Module.finrank_mul_finrank ℚ k K, Nat.cast_mul,
      mul_comm (finrank ℚ k : ℝ), mul_div_mul_left _ _ this]) fun w => by
  change pv w (X.ι _) = _
  rw [X.fin w _ rfl, ((adelic_analysis_logarithm_statement k).zr _).2.2, ((adelic_analysis_logarithm_statement K).zr _).2.2, map_one]
theorem card_placesAbove_of_splits {v : Pl k} (h : Splits K v) : Nat.card (Ov K v) = finrank k K := by
  let e : Ov K v ≃ v.asIdeal.primesOver (𝓞 K) := .ofBijective (fun w => ⟨w.1.asIdeal, w.1.isPrime, Proofs₂.AdelicExtensionEmbedding.lies w.1 v w.2⟩)
    ⟨fun a b e => Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val e)), fun ⟨P, h1, h2⟩ =>
      ⟨⟨⟨P, h1, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩, HeightOneSpectrum.ext h2.over.symm⟩, rfl⟩⟩
  have := Fintype.ofFinite (Ov K v)
  have := Fintype.ofEquiv _ e
  have s := Ideal.sum_ramification_inertia_eq_finrank (S := 𝓞 K) v.asIdeal
  rw [← e.sum_comp, Finset.sum_congr rfl (g := fun _ => 1) fun w _ => by
    change w.1.asIdeal.ramificationIdx _ * w.1.asIdeal.inertiaDeg _ = 1; rw [(h w.1 w.2).1, (h w.1 w.2).2]] at s
  rw [IsFractionRing.finrank_eq (𝓞 k) k (𝓞 K) K, ← s]; simp
theorem OV_isUnit_of_norm_eq_one {v : Pl k} (x : IntegersAbove K v) (h : ∀ w, ‖x.1 w‖ = 1) : IsUnit x :=
  .of_mul_eq_one ⟨fun w => (x.1 w)⁻¹, mem_integersAbove_iff.2 fun w => by simp [h]⟩
    (Subtype.ext (funext fun w => mul_inv_cancel₀ (norm_ne_zero_iff.1 (by rw [h]; exact one_ne_zero))))
theorem encard_maximal_OV_le (v : Pl k) : {I : Ideal (IntegersAbove K v) | I.IsMaximal}.encard ≤ Nat.card (Ov K v) := by
  have := Fintype.ofFinite (Ov K v)
  let M : Ov K v → Ideal (IntegersAbove K v) := fun w =>
    { carrier := {x | ‖x.1 w‖ < 1}
      zero_mem' := by simp
      add_mem' := fun h h' => (Proofs₂.AdeleNormBasics.nrm_add w.1 _ _).trans_lt (max_lt h h')
      smul_mem' := fun c x h => (norm_mul_le (c.1 w) (x.1 w)).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right (mem_integersAbove_iff.1 c.2 w) (norm_nonneg _) h) }
  refine (Set.encard_le_encard (t := M '' .univ) fun I hI => ?_).trans ((Set.encard_image_le _ _).trans (by simp))
  by_contra hc
  have : ∀ w, ∃ x ∈ I, ‖x.1 w‖ = 1 := fun w => by
    by_contra hx
    refine hc ⟨w, trivial, (hI.eq_of_le ((Ideal.ne_top_iff_one _).2 fun e => lt_irrefl _ (norm_one.ge.trans_lt e)) fun x h => ?_).symm⟩
    exact (mem_integersAbove_iff.1 x.2 w).lt_of_ne fun e => hx ⟨x, h, e⟩
  choose x hx hx' using this
  let e : Ov K v → IntegersAbove K v := fun w => ⟨Pi.single w 1, mem_integersAbove_iff.2 fun u => by
    rcases eq_or_ne u w with rfl | n
    exacts [by simp, by simp [Pi.single_eq_of_ne n]]⟩
  refine hI.ne_top (I.eq_top_of_isUnit_mem (I.sum_mem (t := Finset.univ) fun w _ => I.mul_mem_left (e w) (hx w)) (OV_isUnit_of_norm_eq_one _ fun w => ?_))
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single w (fun u _ n => by simp [e, Pi.single_eq_of_ne n.symm]) (by simp)]
  simp [e, hx']
theorem eventually_isUnit_OV {y : K} (h : y ≠ 0) : ∀ᶠ v : Pl k in cofinite, ∀ z : IntegersAbove K v, z.1 = ProjectionToCompletionsAbove v (algebraMap K _ y) → IsUnit z :=
  (eventually_Pv_mem_OV (algebraMap K _ y⁻¹)).mono fun v hv z e => .of_mul_eq_one ⟨_, hv⟩ (Subtype.ext (by
    change z.1 * _ = 1
    rw [e, ← map_mul, ← map_mul, mul_inv_cancel₀ h, map_one, map_one]))

end GeneralLinearForms.TwistedTrace
