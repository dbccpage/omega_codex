import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FieldTheory.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.MapToFibre

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.M
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension IntermediateField Polynomial
open ProPGrothendieck.SurfaceActionWeightCriterion (LiesOverGaussPoint ClosedProPSurfaceGroup)
open ProPGrothendieck.SenTheoryCharts (Qb)
open Cardinal in
theorem nonempty_Qb_ringEquiv_complex (p : ℕ) [Fact p.Prime] : Nonempty (Qb p ≃+* ℂ) :=
  IsAlgClosed.ringEquiv_of_equiv_of_charZero (aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_module ℚ_[p] _)) (Cardinal.eq.1 (mk_complex ▸ le_antisymm
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le (mk_quotient_le.trans ((mk_subtype_le _).trans (by simp))) aleph0_le_continuum)) (continuum_le_cardinal_of_module ℚ_[p] _)))
theorem finite_valuationSubring_poles {l : ℕ} [Fact l.Prime] {K : Type} [Field K] [Algebra (ZMod l) K] {t : K} (ht : Transcendental (ZMod l) t) (h : (ZMod l)⟮t⟯ = ⊤) (a : K) : {V : ValuationSubring K | t ∈ V ∧ a ∉ V}.Finite := by
  let _ := (aeval (R := ZMod l) t).toRingHom.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective (ZMod l)[X] K).2 (transcendental_iff_injective.1 ht)
  have := IsFractionRing.of_field (ZMod l)[X] K fun z => (mem_adjoin_simple_iff _ z).1 (h.ge trivial)
  refine ((IsDedekindDomain.HeightOneSpectrum.Support.finite (ZMod l)[X] a).image fun x => (x.valuation K).valuationSubring).subset fun V ⟨u, v⟩ => ?_
  obtain ⟨x, rfl⟩ := exists_eq_valuationSubring_heightOneSpectrum (B := (ZMod l)[X]) V (fun e => v (e.ge trivial)) fun f => show aeval t f ∈ V from aeval_eq_sum_range (p := f) t ▸ sum_mem fun i _ => by
    rw [← ZMod.natCast_zmod_val (f.coeff i), Nat.cast_smul_eq_nsmul]; exact nsmul_mem (pow_mem u i) _
  exact ⟨x, show 1 < x.valuation K a from not_le.1 v, rfl⟩
theorem metabelianQuotients_of_pullbackAndPushout (qu : PullbackAndPushout) (mm : MM) : DenseActionOverFiniteFieldCurve := by
  intro p g hp h2 hg H
  have := Fact.mk hp
  obtain ⟨l, hl, K, Ω, F, E, _, _, _, _, _, _, _, _, _, _, _, _, M, t, c, lp, ht, top, gd, zd⟩ := mm p g h2 hg
  obtain ⟨ι⟩ := nonempty_Qb_ringEquiv_complex p
  let X : HyperbolicMarkedExtension p g 0 := ⟨_, F, E, _, M, by omega, cyclotomicCharacter.continuous p _ _⟩
  obtain ⟨B, _, _, _, r, rs, rk⟩ := exists_profinite_quotient_ker_eq ((KernelConj M).ker.map M.π.toMonoidHom) (Subgroup.Normal.map inferInstance _ M.surj) (IsClosed.isCompact (by
    rw [show ((KernelConj M).ker : Set E) = ⋂ q, {e | KernelConj M e q = q} by ext e; simp [MulEquiv.ext_iff]]
    exact isClosed_iInter fun q => isClosed_eq (continuous_kernelConj_apply _ continuous_id continuous_const) continuous_const) |>.image M.π.continuous).isClosed
  have k : ∀ s, r s = 1 ↔ IsActionOfLift M s id := fun s => (SetLike.ext_iff.1 rk s).trans (exists_congr fun e => and_comm.trans (and_congr_right fun _ => MulEquiv.ext_iff.trans
    (forall_congr' fun q => by rw [← j_kernelConj, M.inj.eq_iff, eq_comm]; rfl)))
  obtain ⟨χ, e⟩ : ∃ χ : B →* ℤ_[p]ˣ, ∀ s, χ (r s) = cy p K Ω s := ⟨_, r.toMonoidHom.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv rs) ⟨cy p K Ω, fun s h =>
    ((k s).1 h).elim fun y u => unit_eq_one_of_inner (S := M.S) unitriangular_CU_holds surfaceGroupBasicProperties_holds X.hy 1 _ (by rw [map_one, ← u.1]; exact M.mark y _ u.2)⟩⟩
  obtain ⟨E', _, _, _, M', e1, e2⟩ := qu p g 0 X _ B (.id _) r χ rs e fun d => (k d).1
  have t0 : Transcendental (ZMod l) t⁻¹ := fun h => ht (IsAlgebraic.inv_iff.1 h)
  refine H p (ZMod l) K Ω (⋃ y ∈ c, ⋃ a ∈ (minpoly K y).coeffs, {V | a ∉ V}) B r ⟨_, ⊥, _, ι, χ⟩ (fun u => lp ((Nat.prime_dvd_prime_iff_eq hl.out hp).1 ((CharP.cast_eq_zero_iff _ l p).1 u)))
    ⟨{t}, by simpa using top⟩ ?_ (c.finite_toSet.biUnion fun y _ => (Finset.finite_toSet _).biUnion fun a _ => ((finite_valuationSubring_poles ht top a).union (finite_valuationSubring_poles t0 (top_le_iff.1 (top.ge.trans
      (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self _ _))))) a)).subset fun V u => (V.mem_or_inv_mem t).imp (⟨·, u⟩) (⟨·, u⟩)) rs (fun s ⟨A, _, u, v⟩ => (k s).2 (gd A (fun y m => ?_) s
      (by simpa [IsInertiaMap] using v))) rfl rfl rfl e rfl F E' M' X.hy ((r.continuous.isClosedMap.isQuotientMap r.continuous rs).continuous_iff.2 (X.ct.congr fun s => (e s).symm)) ((dn_iff _ _).2 ?_)
  · have i : AlgebraicIndependent (ZMod l) ![t] := algebraicIndependent_unique_type_iff.2 ht
    simpa using (i.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_adjoin_iff_top.1 (by
      rw [Matrix.range_cons_empty, top]; exact ⟨fun x => isAlgebraic_algebraMap (⟨x, trivial⟩ : (⊤ : IntermediateField (ZMod l) K))⟩))).cardinalMk_eq_trdeg.symm
  · simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_not] at u
    have i := minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) y)
    obtain ⟨f, a, -, b⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap A Ω) ((lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, show algebraMap K Ω ((minpoly K y).coeff n) ∈ A by
      by_cases z : (minpoly K y).coeff n = 0
      exacts [by simp [z], u y m _ (coeff_mem_coeffs z)]⟩, (coeff_map _ _).symm⟩) (i.map (algebraMap K Ω))
    obtain ⟨w, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral A y from ⟨f, b, by rw [eval₂_eq_eval_map, a, eval_map_algebraMap, minpoly.aeval]⟩)
    exact w.2
  · erw [e1]
    exact zd_mono zd fun κ ⟨s, a, b⟩ => ⟨r s, ⟨s, (_root_.mem_fixingSubgroup_iff _).2 b, rfl⟩, (e2 s κ).2 a⟩
end ProPGrothendieck.MarkedExtensions₂.M
