import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart09.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart01.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part04.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part04.Part04

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.V
open Module ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.I
set_option maxHeartbeats 400000 in
theorem rc_holds (p : ℕ) [Fact p.Prime] : CorrespondenceTracesRational p := by
  rintro K Ω F Γ _ _ _ _ _ _ _ _ _ _ _ r C π ρ - - ⟨σ, a, h1, -⟩ B ⟨i, j, b, N, f, hf, h⟩
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := Algebra.IsAlgebraic.trans ℚ K Ω
  have : Countable Ω := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ Ω).trans (by simp))
  have cv := fun i => (h1 i).1
  have := E.finite_curve_classes (p := p) cv
  let ι := (IsAlgClosed.lift : Ω →ₐ[ℚ] ℂ).toRingHom
  have de := fun i => dense_loops_of_complexCurvesConnected (ι := ι) dn_holds (cv i)
  obtain ⟨ν, hν⟩ := (Algebra.linearMap ℚ ℂ_[p]).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ _).injective)
  obtain ⟨μ, m1, m2⟩ : ∃ μ : ℂ_[p] →+ ℂ_[p], μ 1 = 1 ∧ ∀ z, ∃ t : ℚ, μ z = t := ⟨(Algebra.linearMap ℚ _ ∘ₗ ν).toAddMonoidHom, (congrArg (algebraMap ℚ _) (by simpa using LinearMap.congr_fun hν 1)).trans (map_one _), fun z => ⟨ν z, rfl⟩⟩
  choose Φ Φ1 Φ2 using fun (v : CurveHomProduct p C) i => classesTransferBetweenPrimes_holds Ω F ι _ p p μ (cv i) _ (hasTopPowerWeightCofinally_of_mem_span (v i))
  obtain ⟨Φ, Φ2⟩ : ∃ Φ : CurveHomProduct p C → CurveHomProduct p C, ∀ v i, ∀ u ∈ GeometricLoops ι (C i), (Φ v i).1 u = μ ((v i).1 u) := ⟨fun v i => ⟨_, Submodule.subset_span (Φ1 v i)⟩, fun v i u ⟨P, q⟩ => Φ2 v i P u q⟩
  obtain ⟨n, x, e, he⟩ := A.a_ev (fun y : Σ i, GeometricLoops ι (C i) => (.proj y.2.1 ∘ₗ Submodule.subtype _ ∘ₗ .proj y.1 : Dual ℂ_[p] (CurveHomProduct p C))) fun v o => funext fun i => span_hasTopPowerWeightCofinally_ext_dense (de i) fun u m => o ⟨i, u, m⟩
  replace he : ∀ v k, e.repr v k = (v (x k).1).1 (x k).2 := he
  have c : ∀ v, Φ v = v → Φ (B v) = B v := fun v o => funext fun k => by
    obtain rfl | n := eq_or_ne k j
    swap
    · exact span_hasTopPowerWeightCofinally_ext_dense (de k) fun u m => by rw [Φ2 _ _ u m, (h v).1 k n]; exact μ.map_zero
    have := (cv k).2.2.2.1
    have := compactSpace_Ge (C k)
    have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
    have pw : ∀ (w : CurveHomProduct p C) u (n : ℕ), (w k).1 (u ^ n) = n * (w k).1 u := fun w u n => n.rec (by simpa using (hasTopPowerWeightCofinally_of_mem_span _).2.2 _ (one_mem _)) fun n e => by rw [pow_succ, (hasTopPowerWeightCofinally_of_mem_span _).2.1, e]; simp [add_mul]
    suffices (Φ (B v) k).1 ∘ Subtype.val = (B v k).1 ∘ (Subtype.val : N → _) from Subtype.ext (funext fun u => mul_left_cancel₀ (Nat.cast_ne_zero.2 N.toSubgroup.index_ne_zero_of_finite)
      ((pw ..).symm.trans ((congrFun this ⟨_, N.toSubgroup.pow_index_mem u⟩).trans (pw ..))))
    refine ((hasTopPowerWeightCofinally_of_mem_span _).1.comp continuous_subtype_val).ext_on ((de k).preimage N.isOpen.isOpenMap_subtype_val) ((hasTopPowerWeightCofinally_of_mem_span _).1.comp continuous_subtype_val) fun u m => ?_
    rw [Function.comp, Function.comp, Φ2 _ _ _ m, (h v).2 u, μ.map_finsum (Set.toFinite _)]
    refine finsum_congr fun t => (Φ2 _ _ _ ?_).symm.trans (by rw [o])
    exact mem_loops_comp_of_intertwining (b := b.symm.toRingEquiv) (g := .id _) b.symm.commutes (b.surjective.forall.2 fun z => by simp [hf]) (mem_loops_comp_of_intertwining (b := t.out⁻¹.1.toRingEquiv) (g := .id _) (t.out⁻¹.1.restrictScalars Ω).commutes (u' := t.out * u.1 * t.out⁻¹) (by simp) m)
  choose t ht using m2
  refine ⟨∑ k, t (e.repr (B (e k)) k), ?_⟩
  rw [LinearMap.trace_eq_matrix_trace _ e, Rat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => (LinearMap.toMatrix_apply ..).trans ?_
  rw [← ht, he, ← Φ2 _ _ _ (x k).2.2, c _ (e.ext_elem fun l => by rw [he, Φ2 _ _ _ (x l).2.2, ← he]; simp [Finsupp.single_apply, apply_ite μ, m1])]
end ProPGrothendieck.MonodromyTensorLemmas.V
