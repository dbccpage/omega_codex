import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ConstantsQuadraticExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Matrix

section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω}
theorem apply_eq_self_on_adjoin_of_fixed {s : X.Au} (h : s t = t) (x : ℚ_[p]⟮t⟯) : s x = x := ringEquiv_fixes_adjoin_of_fixes_generators s.toRingEquiv {t} s.commutes (by simpa using h) _ x.2
theorem subsingleton_comap_image_poles {x : X.Ω} (hx : Transcendental (Qb p) x) (h : ∀ s : X.Au, s x = x → s t = t) :
    ((fun V : X.ValuationRings => V.comap (algebraMap ℚ_[p]⟮t⟯ X.Ω)) '' {V | IsPlaceTrivialOnConstants ℚ_[p] V ∧ x ∉ V}).Subsingleton := by
  rintro _ ⟨V, ⟨v, a⟩, rfl⟩ _ ⟨W, ⟨w, b⟩, rfl⟩
  obtain ⟨s, hs, rfl⟩ := exists_smul_eq_of_mem_PP_singleton (t := x⁻¹) (z := 0) (fun h => hx (IsAlgebraic.inv_iff.1 h)) ⟨v, inv_mem_and_ev_inv_eq_zero_of_notMem v a⟩ ⟨w, inv_mem_and_ev_inv_eq_zero_of_notMem w b⟩
  have := h s (by simpa using (mem_Fx_insert_Cs_iff.1 hs).1)
  ext y
  show (y : X.Ω) ∈ V ↔ (y : X.Ω) ∈ s • V
  rw [← apply_mem_smul_valuationSubring_iff (s := s), apply_eq_self_on_adjoin_of_fixed this]
end

theorem lineWithDoubleCover_of_ev : PlaceValuesAndConjugacy → LineWithDoubleCover := by
  intro ev p _ X hp u hu
  have : CharZero X.Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] X.Ω).injective
  have ht : Transcendental (Qb p) (u ^ 2) := hu.pow two_pos
  have ht' : Transcendental ℚ_[p] (u ^ 2) := fun h => ht (h.tower_top _)
  have u0 : u ≠ 0 := fun h => hu (h ▸ isAlgebraic_zero)
  have al := isAlgebraic_adjoin_simple_of_transcendental ht
  have m := mem_adjoin_simple_self ℚ_[p] (u ^ 2)
  have h1 : Algebra.trdeg ℚ_[p] X.Ω = 1 := by rw [← trdeg_add_eq ℚ_[p] (Qb p) (A := X.Ω), trdeg_eq_zero, zero_add, X.dim]
  have pm : ∀ s : X.Ω ≃ₐ[ℚ_[p]⟮u ^ 2⟯] X.Ω, ∃ n : ℤˣ, s u = (n : ℤ) * u := fun s =>
    (sq_eq_sq_iff_eq_or_eq_neg.1 ((map_pow s u 2).symm.trans (s.commutes ⟨_, m⟩))).elim (fun k => ⟨1, by simpa using k⟩) fun k => ⟨-1, by simpa using k⟩
  choose d hd using pm
  have uq : ∀ s (n : ℤˣ), s u = (n : ℤ) * u → d s = n := fun s n h => Units.ext (Int.cast_injective (mul_right_cancel₀ u0 ((hd s).symm.trans h)))
  let δ := MonoidHom.mk' d fun a b => uq _ _ (by simp only [AlgEquiv.mul_apply, hd b, map_mul, map_intCast, hd a, Units.val_mul, Int.cast_mul]; ring)
  let D := (fun V : X.ValuationRings => V.comap (algebraMap ℚ_[p]⟮u ^ 2⟯ X.Ω)) '' ({V | IsPlaceTrivialOnConstants ℚ_[p] V ∧ u ^ 2 ∉ V} ∪ {V | IsPlaceTrivialOnConstants ℚ_[p] V ∧ (u ^ 2)⁻¹ ∉ V})
  refine ⟨D, δ, ⟨fg_adjoin_of_finite (by simp), (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h1 _ m ht').1, algebraicClosure_adjoin_transcendental_eq_bot ht', al, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [D, Set.image_union]
    exact (subsingleton_comap_image_poles ht fun _ => id).finite.union (subsingleton_comap_image_poles (fun h => ht (IsAlgebraic.inv_iff.1 h)) fun s h => by rwa [map_inv₀, inv_inj] at h).finite
  · refine continuous_of_continuousAt_one δ ((continuousAt_const (y := 1)).congr ?_)
    filter_upwards [(isOpen_stabilizer_algEquiv ℚ_[p]⟮u ^ 2⟯ u).mem_nhds (x := 1) rfl] with s hs
    exact (uq s 1 (by simpa using hs)).symm
  · obtain ⟨V, v, a, b : _ = _⟩ := PP_singleton_nonempty hu 1
    obtain ⟨W, w, c, e : _ = _⟩ := PP_singleton_nonempty hu (-1)
    obtain ⟨s, hs, rfl⟩ := exists_smul_eq_of_mem_PP_singleton (z := 1) ht ⟨v, pow_mem a 2, by simp [place_ev_pow v a, b]⟩ ⟨w, pow_mem c 2, by simp [place_ev_pow w c, e]⟩
    obtain ⟨s1, s2⟩ := mem_Fx_insert_Cs_iff.1 hs
    refine ⟨{ s.toRingEquiv with commutes' := apply_eq_self_on_adjoin_of_fixed s1 }, (mem_Ge_iff_fixes_algebraic _ _).2 fun x hx => ?_, fun h => ?_⟩
    · obtain ⟨a, rfl⟩ := isAlgebraic_padic_iff_mem_Cs.1 hx
      exact s2 a
    · have k : s u = _ := hd { s.toRingEquiv with commutes' := apply_eq_self_on_adjoin_of_fixed s1 }
      rw [show d _ = 1 from h] at k
      have := ev_smul_apply_of_fixes_c v s2 a
      rw [k] at this
      simp only [Units.val_one, Int.cast_one, one_mul, b, e] at this
      norm_num at this
  · rintro V ⟨v, hD⟩ s hs h
    have a : u ^ 2 ∈ V := by_contra fun a => hD ⟨V, .inl ⟨v, a⟩, rfl⟩
    have b : (u ^ 2)⁻¹ ∈ V := by_contra fun a => hD ⟨V, .inr ⟨v, a⟩, rfl⟩
    have c : u ∈ V := (V.mem_or_inv_mem u).elim id fun c => by simpa [sq, u0] using mul_mem c a
    refine (Int.units_eq_one_or _).resolve_right fun (k : d s = -1) => ?_
    have e := ev_smul_apply_eq_res_ev v (s.restrictScalars ℚ_[p]) c
    rw [smul_valuationSubring_eq_iff₂.2 hs, show s.restrictScalars ℚ_[p] u = -u by simpa [k] using hd s, place_ev_neg v c, X.c.injective ((c_res_eq_apply_c _ _).trans h)] at e
    have := (ev_eq_zero_iff_valuation_lt_one v a).1 (by rw [place_ev_pow v c, CharZero.neg_eq_self_iff.1 e]; simp)
    simp [Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem, u0, -map_pow, b] at this
  · intro f _ tf ε hε
    have tf : Transcendental (Qb p) f := fun h => tf (h.restrictScalars _)
    have := (((ev p X hp).2 f tf).2.2 _ (pow_ne_zero 2 u0)).preimage (algebraMap ℚ_[p] (Qb p)).injective.injOn
    obtain ⟨q, q1, q2⟩ := ((infinite_of_mem_nhds (0 : ℚ_[p]) (Metric.ball_mem_nhds 0 hε)).diff this).nonempty
    obtain ⟨V, hV⟩ := PP_singleton_nonempty tf (algebraMap ℚ_[p] (Qb p) q)
    have k := not_not.1 q2 V hV
    have a : u ^ 2 ∈ V := V.mem_of_valuation_le_one _ k.le
    have b : (u ^ 2)⁻¹ ∈ V := V.mem_of_valuation_le_one _ (by rw [map_inv₀, k, inv_one])
    refine ⟨V, ⟨hV.1, ?_⟩, algebraMap ℚ_[p] _ q, by simpa [spectralNorm_extends] using q1, ?_⟩
    · rintro ⟨W, h | h, e⟩
      · exact h.2 ((SetLike.ext_iff.1 e ⟨_, m⟩).2 a)
      · exact h.2 ((SetLike.ext_iff.1 e ⟨_, inv_mem m⟩).2 b)
    · have := (mem_and_ev_eq_iff_valuation_sub_c_lt_one hV.1).1 hV.2
      rwa [c_eq_algebraMap₂, ← IsScalarTower.algebraMap_apply] at this
end ProPGrothendieck.SurfaceActionWeightCriterion
