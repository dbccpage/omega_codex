import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.LineFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.SignPullback
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Filter
open scoped Pointwise
theorem openImageExamples_of_openImageFamilyOverLine : PlaceValuesAndConjugacy → CurveCyclotomicOnHomology → OpenImageFamilyOverLine → ProPGrothendieck.SurfaceActionWeightCriterion.OpenImageExamples := fun _ hk fm p r hp h2 hr H => by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨X, c, -⟩ := me_holds₃ p
  obtain ⟨t, ht⟩ : ∃ t : X.Ω, Transcendental (Qb p) t := ⟨_, c.tr⟩
  obtain ⟨Y, Z, π, T, Φ, hg, ta, rg, ⟨N, oq⟩, ur⟩ := fm p X h2 t r ht hr
  have ht' : Transcendental ℚ_[p] t := fun h => ht (h.tower_top _)
  have al := isAlgebraic_adjoin_simple_of_transcendental ht
  have m := mem_adjoin_simple_self ℚ_[p] t
  have h1 : Algebra.trdeg ℚ_[p] X.Ω = 1 := by rw [← trdeg_add_eq ℚ_[p] (Qb p) (A := X.Ω), trdeg_eq_zero, zero_add, X.dim]
  have fx : ∀ e, π e t = t := fun e => mem_Fx_singleton_iff.1 (rg.le ⟨e, rfl⟩)
  let ρ : Z.E →* (X.Ω ≃ₐ[ℚ_[p]⟮t⟯] X.Ω) := MonoidHom.mk' (fun e => { (π e).toRingEquiv with commutes' := apply_eq_self_on_adjoin_of_fixed (fx e) }) fun a b =>
    AlgEquiv.ext fun z => DFunLike.congr_fun (π.map_mul a b) z
  have pr : ∀ e, Z.pr e = X.res (π e) := DFunLike.congr_fun ta.2.2.2.2.2
  let w : Fin (2 * r) → X.Ω := fun i => (t - ((i : ℕ) + 1))⁻¹
  have mw : ∀ i, w i ∈ ℚ_[p]⟮t⟯ := fun i => inv_mem (sub_mem m (add_mem (_root_.natCast_mem _ _) (one_mem _)))
  have cw : ∀ i : Fin (2 * r), X.c ((i : ℕ) + 1) = (i : ℕ) + 1 := fun i => by simp
  have tw : ∀ i, Transcendental (Qb p) (w i) := fun i h => ht (by
    simpa [← c_eq_algebraMap₂] using (IsAlgebraic.inv_iff.1 h).add (isAlgebraic_algebraMap (((i : ℕ) : Qb p) + 1)))
  let D := (fun V : X.ValuationRings => V.comap (algebraMap ℚ_[p]⟮t⟯ X.Ω)) '' ({V | IsPlaceTrivialOnConstants ℚ_[p] V ∧ t ∉ V} ∪ ⋃ i, {V | IsPlaceTrivialOnConstants ℚ_[p] V ∧ w i ∉ V})
  refine H p ℚ_[p] X.Ω Y.Q Z.E _ D Y.g Y.a Y.b Z.j ρ h2 ⟨fg_adjoin_of_finite (by simp), (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h1 _ m ht').1, algebraicClosure_adjoin_transcendental_eq_bot ht', al, ?_⟩ Y.sf Y.pro Z.con.1 Z.con.2.1
    (continuous_of_continuousAt_one ρ fun U h => ?_) (fun s => ?_) ?_ ?_ rfl hg (fun e => ?_) ⟨N, fun u v a b => ?_⟩
  · simp only [D, Set.image_union, Set.image_iUnion]
    exact (subsingleton_comap_image_poles ht fun _ => id).finite.union (Set.finite_iUnion fun i => (subsingleton_comap_image_poles (tw i) fun s h => by simpa [w] using h).finite)
  · rw [map_one, krullTopology_mem_nhds_one_iff] at h
    obtain ⟨E, d, h⟩ := h
    obtain ⟨S, rfl⟩ := E.fg_of_fg_toSubalgebra (Subalgebra.fg_of_fg_toSubmodule ((Submodule.fg_iff_finiteDimensional _).2 d))
    refine Filter.mem_map.2 <| mem_of_superset ((eventually_all_finset S).2 fun z _ => (ta.2.2.2.1 (algebraMap _ _ z)).mem_nhds (by simp))
      fun e k => h ((mem_fixingSubgroup_adjoin_iff _ _).2 fun z l => (algebraMap _ T.KK).injective (((ta.2.1 e).1 z).symm.trans (k z l)))
  · obtain ⟨e, k⟩ := rg.ge (mem_Fx_singleton_iff.2 (s.commutes ⟨t, m⟩) : s.restrictScalars ℚ_[p] ∈ _)
    exact ⟨e, AlgEquiv.ext fun z => (DFunLike.congr_fun k z :)⟩
  · exact Eq.trans (b := π.ker) (Subgroup.ext fun e => AlgEquiv.ext_iff.trans (AlgEquiv.ext_iff (f := π e) (g := 1)).symm) ta.2.2.2.2.1
  · rintro V ⟨v, hD⟩ s hs
    have a : t ∈ V := by_contra fun a => hD ⟨V, .inl ⟨v, a⟩, rfl⟩
    have b : ∀ i, w i ∈ V := fun i => by_contra fun a => hD ⟨V, .inr (Set.mem_iUnion.2 ⟨i, v, a⟩), rfl⟩
    obtain ⟨e, k, l⟩ := ur V ⟨v, a, fun ⟨i, n⟩ => (Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 ((mem_and_ev_eq_iff_valuation_sub_c_lt_one v).1 ⟨a, n.symm⟩)).elim (fun o => ht (sub_eq_zero.1 o ▸ isAlgebraic_algebraMap _))
      fun o => o (cw i ▸ b i)⟩ (s.restrictScalars ℚ_[p]) (mem_Fx_insert_Cs_iff.2 ⟨s.commutes ⟨t, m⟩, fun z => by
        have : V.valuation (s.restrictScalars ℚ_[p] (X.c z) - X.c z) < 1 := hs _ (c_mem_valuationSubring v z)
        rwa [← c_res_eq_apply_c, ← map_sub, valuation_c_lt_one_iff v, sub_eq_zero, ← X.c.injective.eq_iff, c_res_eq_apply_c] at this⟩) (smul_valuationSubring_eq_iff₂.2 (map_mem_iff_of_valuation_sub_lt_one V s hs))
    exact ⟨e, AlgEquiv.ext fun z => (DFunLike.congr_fun k z :), fun q => mul_inv_eq_iff_eq_mul.1 (by rw [← (Z.inn e q).1, l]; rfl)⟩
  · have := hk p Y Z X π T Φ ta e
    simpa only [conj_iff_eq_action, forall_eq, Ac.H2, h2_action_iff_forall_om_comp_eq_mul, cyclotomicCharacter_eq_padicCyclotomicChar_res X (π e) (ρ e).toRingEquiv fun _ => rfl, pr] using this
  · obtain ⟨e, k, l⟩ := oq u v (fun l m => a _ _ l.2 m.2) fun l => b _ l.2
    refine ⟨e, Z.κ e, (mem_Ge_iff_fixes_algebraic _ _).2 fun x hx => mem_Fx_iff_forall_apply_eq.1 (res_eq_one_iff_fixes_Cs.1 (pr e ▸ k)) x (isAlgebraic_padic_iff_mem_Cs.1 hx), fun q => (Z.inn e q).1, fun n o => l ⟨n, o⟩⟩
end ProPGrothendieck.SurfaceActionWeightCriterion
