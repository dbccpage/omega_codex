import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.LeadingTerms.SymplecticDerivations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.LieElements.Part01

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.A (dw freeAlgebraDerivation_one freeAlgebraDerivation_mul dw_generator)
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (M : OnePunctureMarking X)
theorem word_apply_loop_eq_zero (w : WordCombination X) (f : X.F) : ev w f M.x = 0 := by
  have z : ∀ e (f : X.F) s, (∀ k : ℕ, f (M.u (.ofAdd (X.χ (e ^ k) * s))) = f (M.u (.ofAdd s))) → ActionLogarithm₂ e f (M.u (.ofAdd s)) = 0 := fun e f s h =>
    Tendsto.limUnder_eq (by simpa only [M.lop.2, h, sub_self, mul_zero] using tendsto_const_nhds)
  have a : ∀ (w : FreeMagma X.E) (f : X.F), HasGeometricLetter₂ w ∨ (∀ s, f (M.u (.ofAdd s)) = 0) → ∀ s, wd w f (M.u (.ofAdd s)) = 0 := fun w => by
    induction w with
    | ih1 e => exact fun f h s => z e f s fun k => h.elim (fun g => by rw [show X.χ (e ^ k) = 1 from X.geo.2.2.1 (pow_mem g k), Units.val_one, one_mul]) fun g => by rw [g, g]
    | ih2 u v i j =>
      intro f h s
      show wd v (wd u f) _ - wd u (wd v f) _ = 0
      rcases h with (h | h) | h
      · rw [j _ (.inr (i f (.inl h))), i _ (.inl h), sub_self]
      · rw [i _ (.inr (j f (.inl h))), j _ (.inl h), sub_self]
      · rw [j _ (.inr (i f (.inr h))), i _ (.inr (j f (.inr h))), sub_self]
  have b : ∀ w : FreeMagma X.E, HasTwoGeometricLetters w → HasGeometricLetter₂ w := fun w => by
    induction w with
    | ih1 e => exact False.elim
    | ih2 u v i j => exact fun h => h.elim (.inl ·.1) (Or.imp i j)
  rw [ev, Finsupp.sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun u _ => by rw [Pi.smul_apply, a _ f (.inl (b _ u.2)), smul_zero]
theorem loop_leading_term_mem_levelLoweringOperators : rightTranslationHom₂ M.x - 1 - rightDifferenceAction X (mu M.ι M.ι) ∈ levelLoweringOperators X 3 := by
  have := surfaceRelation_leading_mem_filtration_three (fun i => (levelLoweringOperators X i).toAddSubgroup) levelLoweringOperators_one (fun a b => levelLoweringOperators_mul a b le_rfl) (fun e a => levelLoweringOperators_mono a e) rightTranslationHom₂ levelLoweringOperators_R M.z
  rw [show M.x = _ from M.lop.1]
  simp only [mu, map_sum, map_sub, map_mul, Function.comp_apply, rightDifferenceAction_i]
  exact this
theorem leadingTermCalculus_holds : LeadingTermCalculus := by
  intro p _ X M
  have an := unipotent_an_holds
  have fm := onePunctureLie_FM_of_AN_RP an unipotent_rp_holds
  obtain ⟨-, -, -, -, k1, -, -, -, k3⟩ := unipotent_k0_holds p X
  refine ⟨(exists_eu_eq_self_and_hs_zero_of_mem_sp 0 (multiplierAndOpenImage_holds M)).1, (exists_eu_eq_self_and_hs_zero_of_mem_sp 0 (multiplierAndOpenImage_holds M)).2, fun m δ δ' c ⟨⟨w, s⟩, d⟩ ⟨⟨w', s'⟩, d'⟩ => ⟨⟨w + c • w', Sy_iff_ev_eq_rightDifferenceAction.2 fun f h i => ?_⟩, fun i => add_mem (d i) (Submodule.smul_mem _ c (d' i))⟩,
    fun m m' δ δ' ⟨⟨w, s⟩, d⟩ ⟨⟨w', s'⟩, d'⟩ => ?_, fun m δ ⟨⟨w, s⟩, d⟩ => ?_, fun w f _ => word_apply_loop_eq_zero M w f⟩
  · simp [k3, Sy_iff_ev_eq_rightDifferenceAction.1 s f h, Sy_iff_ev_eq_rightDifferenceAction.1 s' f h]
  · obtain ⟨v, e⟩ := k1 w' w
    refine ⟨⟨v, Sy_iff_ev_eq_rightDifferenceAction.2 fun f h i => ?_⟩, fun i => sub_mem (dw_mem_freeAlgebraHomogeneousPart d (d' i)) (add_comm m' m ▸ dw_mem_freeAlgebraHomogeneousPart d' (d i))⟩
    obtain ⟨a, b⟩ := word_lowers_level_and_dual_derivation an s d (k := m' + 1) h
    obtain ⟨a', b'⟩ := word_lowers_level_and_dual_derivation an s' d' (k := m + 1) (unipotent_mono h le_rfl (by omega))
    rw [e f (mem_evS_of_unipotent an isOpen_univ h), Pi.sub_apply, Sy_iff_ev_eq_rightDifferenceAction.1 s' _ a, Sy_iff_ev_eq_rightDifferenceAction.1 s _ a', b _ (d' i), b' _ (d i), map_sub]
    rfl
  · have o : mu M.ι M.ι ∈ freeAlgebraHomogeneousPart X 2 := Submodule.sum_mem _ fun i _ => sub_mem (freeAlgebraHomogeneousPart_mul_mem (generator_mem_homogeneousPart_one _) (generator_mem_homogeneousPart_one _) rfl) (freeAlgebraHomogeneousPart_mul_mem (generator_mem_homogeneousPart_one _) (generator_mem_homogeneousPart_one _) rfl)
    have := congrFun (fm p X (m + 1) _ (fun _ => dw_mem_freeAlgebraHomogeneousPart d o) (Sy_iff_ev_eq_rightDifferenceAction.2 fun f h i => by
      obtain ⟨a, b⟩ := word_lowers_level_and_dual_derivation an s d (k := 2) h
      have := congrFun (levelLoweringOperators_kill (loop_leading_term_mem_levelLoweringOperators M) a) 1
      simp only [LinearMap.sub_apply, Pi.sub_apply, rightTranslationHom₂_apply, one_mul, word_apply_loop_eq_zero, Module.End.one_apply, evOp_apply_one_eq_zero an (ev_ev an w) h, sub_self, zero_sub, Pi.zero_apply, neg_eq_zero] at this
      rw [← b _ o, this, show ev 0 f = 0 from Finsupp.sum_zero_index]
      rfl)) (Classical.arbitrary _)
    refine .trans ?_ this
    simp only [mu, map_sum, map_sub, freeAlgebraDerivation_mul, Function.comp, dw_generator, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by abel
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
