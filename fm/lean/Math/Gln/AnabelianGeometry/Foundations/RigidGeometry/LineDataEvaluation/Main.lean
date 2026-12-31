import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LineDataEvaluation.EvaluatedDatum
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels

theorem productIdealsPointwise_holds (hL1 : L1) : ProductIdealsPointwise := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b S S' a ε E W n T α w hAl hG N hN ν u₂ v₂ hLv j z hz
  obtain ⟨k', hk, hwk⟩ := exists_finiteExtension_mem_of_isAlgebraic₂ k (w := b.j z) ((b.ok.2.2.2 (b.j z)).1 ⟨z, rfl⟩)
  have h00 : ‖(0 : ℂ_[l])‖ < 1 := by simp
  have hts := fun i => term_generator_module_change_of_point W hL1 (T i) (hG i) j hz
  have hB := coeff_sourceFactorsQuadruple_mem_B W hL1 T hG
  have hs : ∀ {y : ℂ_[l]} (hy : ‖y‖ < 1), Submodule.span S'.C.A (Set.range fun i => PT_ev W (FactorProducts N (SourceFactorsQuadruple T W) i) j y) =
      ∏ p : Fin n × Fin N, Submodule.span S'.C.A (Set.range ![1, PT_ev W ((T p.1).g W 1) j y, PT_ev W ((T p.1).g W 2) j y,
        PT_ev W ((T p.1).g W 1) j y * PT_ev W ((T p.1).g W 2) j y]) := by
    intro y hy
    have hF : (fun i q => PT_ev W (SourceFactorsQuadruple T W i q) j y) = fun i => ![1, PT_ev W ((T i).g W 1) j y,
        PT_ev W ((T i).g W 2) j y, PT_ev W ((T i).g W 1) j y * PT_ev W ((T i).g W 2) j y] :=
      funext fun i => eval_term_generators_eq_vec W hL1 T hG i j hy
    have htt : (fun q => PT_ev W (FactorProducts N (SourceFactorsQuadruple T W) q) j y) = FactorProducts N (fun i => ![1, PT_ev W ((T i).g W 1) j y,
        PT_ev W ((T i).g W 2) j y, PT_ev W ((T i).g W 1) j y * PT_ev W ((T i).g W 2) j y]) :=
      funext fun q => (doubleSeries_eval_factorProducts W hL1 N _ hB j hy q).trans (by rw [hF])
    rw [htt]
    exact span_factorProducts_eq_prod _ N _ (fun i => rfl)
  refine ⟨k', ∏ p : Fin n × Fin N, ep S' (T p.1).x (T p.1).y (S.C.ev ((T p.1).p 1).1 j 0) (S.C.ev ((T p.1).p 1).2 j 0)
      (S.C.ev ((T p.1).p 1).1 j (b.j z)) (S.C.ev ((T p.1).p 1).2 j (b.j z)),
    isLineDatum_eval_factorProducts W hL1 T hG N hLv j hz k' hk hwk, principalUnit_finset_prod S'.C.toCe _ _ (fun p _ => (hts p.1).2), ?_, ?_, ?_⟩
  ·
    have hK : ∀ i, ep S' (T i).x (T i).y (S.C.ev ((T i).p 1).1 j 0) (S.C.ev ((T i).p 1).2 j 0)
        (S.C.ev ((T i).p 1).1 j (b.j z)) (S.C.ev ((T i).p 1).2 j (b.j z)) ∈
        CoeffSubringSeries S'.C k'.1.toSubalgebra.toSubring (isClosed_field_toSubring k') := by
      intro i
      obtain ⟨hd0, -, hi0, -⟩ := coeff_termDenominator_and_g_at_point W hL1 (T i) (hG i) 1 (by decide) j h00
      have hev : ∀ (s : S.K) (hs : S.CoverSeriesCondition s) {y : ℂ_[l]} (hy : ‖y‖ < 1) (hyk : y ∈ k'.1), S.C.ev s j y ∈ k'.1 :=
        fun s hs y hy hyk => laurent_eval_mem_finiteExtension S.C.toLr k' (fun a b => hk (hs.2 a b)) hyk hy j
      have hR1 := ((T i).on 1).1
      have hR2 := ((T i).on 1).2.1
      unfold ep
      rw [ringInverse_eq_of_mul_eq_one₄ hd0]
      refine sub_mem (one_mem _) (mul_mem (mul_mem (const_mem_rational_series k' (div_mem (sub_mem (hev _ hR1 hz hwk) (hev _ hR1 h00 (zero_mem _)))
        (add_mem (hev _ hR2 hz hwk) (hev _ hR2 h00 (zero_mem _))))) (add_mem (fun a b => hk ((((T i).sh.1.2.2.2.2.2 a).1 b).2.1))
        (const_mem_rational_series k' (hev _ hR2 h00 (zero_mem _))))) ?_)
      exact fun j' m => coeff_doubleSeries_eval_mem_field W k' hk (fun a b => (hi0 a b).2.2) j h00 (zero_mem _) j' m
    exact prod_mem (fun (p : Fin n × Fin N) _ => hK p.1)
  ·
    rw [class_prod_of_principalUnit S'.C.toCe _ _ (fun p _ => (hts p.1).2), Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.smul_sum]
    rfl
  ·
    refine forall_mul_mem_iff_of_span_eq_mul_span S'.C.A _ _ _ ?_
    rw [hs h00, hs hz, Finset.prod_congr rfl fun p _ => (hts p.1).1, Finset.prod_mul_distrib, Submodule.prod_span_singleton]

end PadicSections.G.LocalCurveModels.Q
