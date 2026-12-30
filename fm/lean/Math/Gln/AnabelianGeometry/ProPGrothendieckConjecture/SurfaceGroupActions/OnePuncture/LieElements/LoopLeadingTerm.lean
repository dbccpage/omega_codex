import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.LieElements.DualOperator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter
open ProPGrothendieck.SurfaceGroupOuterActions.A (dw freeAlgebraDerivation_one freeAlgebraDerivation_mul dw_generator)
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem apply_mul_add_of_second_difference_zero {Q : Type} [Group Q] {f : Q → ℂ_[p]} (h : ∀ l : List Q, l.length = 2 → (∀ x ∈ l, x ∈ (⊤ : Subgroup Q)) → IteratedDifference₂ l f = 0) (x y) : f (x * y) + f 1 = f x + f y := by
  have := congrFun (h [y, x] rfl fun _ _ => trivial) 1
  simp only [IteratedDifference₂, mul_one, Pi.zero_apply] at this
  linear_combination this
variable (M : OnePunctureFrame X)
theorem affine_factors_through_closed_surface {f : X.F} (h : IsKilledByIteratedDifferences ⊤ 2 f) : ∃ g, SurfaceGroupOuterActions.IsKilledByAugmentationPower ⊤ 2 g ∧ f = g ∘ M.q := by
  obtain ⟨l, a, -⟩ := A.padicCharacterCoordinates_holds p M.C.Q M.C.g M.C.a M.C.b M.C.pro M.C.sf
  let g : M.C.F := fun y => ∑ i, ((l i y).toAdd : ℚ_[p]) • (f (M.z i) - f 1)
  have c : Continuous g := continuous_finsetSum _ fun i _ => (continuous_subtype_val.comp (continuous_toAdd.comp (a i).1)).smul continuous_const
  have m : ∀ x y, g (x * y) = g x + g y := fun x y => by simp [g, add_smul, Finset.sum_add_distrib, -Fintype.sum_sum_type]
  refine ⟨g + fun _ => f 1, (SurfaceGroupOuterActions.evP ⊤ 2).add_mem ((A.pl_top_two_iff_pv_two g).2 (A.polynomial_two_of_additive c m)) (SurfaceGroupOuterActions.polynomialOnSubgroup_mono (A.sk_const _) le_rfl one_le_two), funext fun y => ?_⟩
  refine mem_closed_submonoid_of_generators₂ X.pro X.fr ⟨⟨{y | f y = g (M.q y) + f 1}, fun {x y} (s : _ = _) (t : _ = _) => show _ = _ by
    rw [map_mul, m]; linear_combination apply_mul_add_of_second_difference_zero h.2 x y + s + t⟩, show _ = _ by simp [g]⟩ (isClosed_eq h.1 ((c.comp M.con.2.1).add continuous_const)) (fun i => show _ = _ from ?_) y
  obtain ⟨k, rfl⟩ := M.e.surjective i
  have : ∀ i, (l i (M.q (X.z (M.e k)))).toAdd = if i = k then 1 else 0 := fun i => (congrArg (fun y => (l i y).toAdd) (congrFun M.cap.1 k)).trans ((a i).2 k)
  simp only [g, this]
  rw [Finset.sum_eq_single k (fun i _ hi => by rw [if_neg hi, PadicInt.coe_zero, zero_smul]) (by simp), if_pos rfl, PadicInt.coe_one, one_smul, sub_add_cancel]
  rfl
theorem exists_letter_lift_Lg (u : M.C.E) : ∃ a : X.E, (u ∈ M.C.G → a ∈ X.G) ∧ ∀ g, SurfaceGroupOuterActions.IsKilledByAugmentationPower ⊤ 2 g → ActionLogarithm₂ a (g ∘ M.q) = SurfaceGroupOuterActions.ActionLogarithm u g ∘ M.q := by
  have n : M.C.j.range.Normal := ⟨by rintro _ ⟨c, rfl⟩ e; exact ⟨_, (M.C.inn e c).1⟩⟩
  obtain ⟨a, b, z, d, rfl⟩ : ∃ a : X.E, (u ∈ M.C.G → a ∈ X.G) ∧ ∃ z ∈ M.C.j.range, M.ψ a * z = u := by
    by_cases h : u ∈ M.C.G
    · obtain ⟨_, ⟨a, b, rfl⟩, d⟩ := Subgroup.mem_sup_of_normal_right.1 (M.cap.2.2.2.1.ge h)
      exact ⟨a, fun _ => b, d⟩
    · obtain ⟨_, ⟨a, rfl⟩, d⟩ := Subgroup.mem_sup_of_normal_right.1 (M.cap.2.2.2.2.ge (Subgroup.mem_top u))
      exact ⟨a, fun b => absurd b h, d⟩
  refine ⟨a, b, fun g h => funext fun y => congrArg (limUnder atTop) (funext fun k => ?_)⟩
  obtain ⟨c, e⟩ : (M.ψ (a ^ p ^ k))⁻¹ * (M.ψ a * z) ^ p ^ k ∈ M.C.j.range := QuotientGroup.eq.1 (by
    simp [(QuotientGroup.eq_one_iff z).2 d])
  rw [eq_inv_mul_iff_mul_eq.1 e |>.symm, map_mul, (M.C.inn 1 c).2.1]
  simp only [Function.comp, M.cap.2.1, MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv]
  generalize M.C.κ (M.ψ (a ^ p ^ k)) c = s
  generalize M.C.κ (M.ψ (a ^ p ^ k)) (M.q y) = t
  have := apply_mul_add_of_second_difference_zero h.2 (s * t) s⁻¹
  have := apply_mul_add_of_second_difference_zero h.2 s⁻¹ (s * t)
  rw [inv_mul_cancel_left] at this
  rw [show g (s * t * s⁻¹) = g t by grind]
theorem exists_word_lift_ev : (∀ e : M.C.E →₀ ℚ_[p], ∃ e', ∀ g, SurfaceGroupOuterActions.IsKilledByAugmentationPower ⊤ 2 g → eu e' (g ∘ M.q) = A.eu e g ∘ M.q) ∧
    ∀ w : SurfaceGroupOuterActions.GeometricWordSpace M.C, ∃ w', ∀ g, SurfaceGroupOuterActions.IsKilledByAugmentationPower ⊤ 2 g → ev w' (g ∘ M.q) = SurfaceGroupOuterActions.ev w g ∘ M.q := by
  choose s a b using exists_letter_lift_Lg M
  have c : ∀ w g, SurfaceGroupOuterActions.IsKilledByAugmentationPower ⊤ 2 g → wd (FreeMagma.map s w) (g ∘ M.q) = SurfaceGroupOuterActions.wd w g ∘ M.q := fun w => by
    induction w with
    | ih1 e => exact b e
    | ih2 u v i j =>
      intro g h
      show wd (FreeMagma.map s v) (wd (FreeMagma.map s u) _) - wd (FreeMagma.map s u) (wd (FreeMagma.map s v) _) = _
      rw [i g h, j g h, i _ ((SurfaceGroupOuterActions.ev_wd an_holds₂ v).pl ⊤ 2 g isOpen_univ h), j _ ((SurfaceGroupOuterActions.ev_wd an_holds₂ u).pl ⊤ 2 g isOpen_univ h)]
      rfl
  have d : ∀ w, (SurfaceGroupOuterActions.HasGeometricLetter w → HasGeometricLetter₂ (FreeMagma.map s w)) ∧ (SurfaceGroupOuterActions.HasGeometricBracket w → HasTwoGeometricLetters (FreeMagma.map s w)) := fun w => by
    induction w with
    | ih1 e => exact ⟨a e, id⟩
    | ih2 u v i j => exact ⟨Or.imp i.1 j.1, Or.imp (And.imp i.1 j.1) (Or.imp i.2 j.2)⟩
  refine ⟨fun e => ⟨e.mapDomain s, fun g h => ?_⟩, fun w => ⟨w.mapDomain fun u => ⟨_, (d u.1).2 u.2⟩, fun g h => ?_⟩⟩
  · rw [eu, Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
    funext y
    simp [A.eu, Finsupp.sum, b _ g h]
  · rw [ev, Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
    funext y
    simp [SurfaceGroupOuterActions.ev, Finsupp.sum, c _ g h]
theorem ev_word_loop_eq_zero (w : WordCombination X) (f : X.F) : ev w f M.x = 0 := by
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
theorem surfaceRelation_leading_mem_filtration_three {R Q : Type} [Ring R] [Group Q] {g : ℕ} (F : ℕ → AddSubgroup R) (o : 1 ∈ F 0) (m : ∀ {i j a b}, a ∈ F i → b ∈ F j → a * b ∈ F (i + j)) (n : ∀ {i j a}, i ≤ j → a ∈ F j → a ∈ F i)
    (ρ : Q →* R) (h : ∀ x, ρ x - 1 ∈ F 1) (z : Fin g ⊕ Fin g → Q) : ρ (rel (z ∘ .inl) (z ∘ .inr)) - 1 - mu (fun k => ρ (z k) - 1) (fun k => ρ (z k) - 1) ∈ F 3 := by
  let S : Subring R := { F 0 with mul_mem' := fun a b => m a b, one_mem' := o }
  let Φ : A.descendingRingFiltration S := ⟨fun i => (F i).comap S.subtype.toAddMonoidHom, fun a => a.2, fun a b => m a b, fun e a => n e a⟩
  let r : Q →* Sˣ := (ρ.codRestrict S fun x => sub_add_cancel (ρ x) 1 ▸ (F 0).add_mem (n zero_le_one (h x)) o).toHomUnits
  have := Φ.rel (e := 1) (u := r ∘ 1) (u' := r ∘ z) fun k => ⟨h _, h _, show ρ _ - ρ 1 ∈ F 1 from map_one ρ ▸ h _⟩
  rw [Function.comp_assoc, Function.comp_assoc, Function.comp_assoc r, Function.comp_assoc r, ← ProSigmaSurfaceGroups.map_surfaceRel, ← ProSigmaSurfaceGroups.map_surfaceRel] at this
  convert AddSubgroup.mem_comap.1 this using 1
  rw [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe]
  simp only [map_sub, mu, map_sum, map_mul, Function.comp, Pi.one_apply, map_one, sub_self, Finset.sum_const_zero, sub_zero]
  congr 2
  · simp [rel]
  · funext i
    show _ = ρ _ * ρ _ - ρ _ * ρ _
    noncomm_ring
theorem loop_leadingTerm_mem_levelLowering : rightTranslationHom₂ M.x - 1 - rightDifferenceAction X (mu M.ι M.ι) ∈ levelLoweringOperators X 3 := by
  have := surfaceRelation_leading_mem_filtration_three (fun i => (levelLoweringOperators X i).toAddSubgroup) levelLoweringOperators_one (fun a b => levelLoweringOperators_mul a b le_rfl) (fun e a => levelLoweringOperators_mono a e) rightTranslationHom₂ levelLoweringOperators_R M.z
  rw [show M.x = _ from M.lop.1]
  simp only [mu, map_sum, map_sub, map_mul, Function.comp_apply, rightDifferenceAction_i]
  exact this
theorem loopLeadingTerm_of_AN_LI_K0_RP_FM : LogarithmConvergenceBounds₂ → WordsAreLogarithmCombinations₂ → K0 → FamiliesFromGenerators₂ → GradedRingFree → LeadingTermCalculusVariant := by
  intro an _ k0 _ fm p _ X M
  obtain ⟨-, -, -, -, k1, -, -, -, k3⟩ := k0 p X
  obtain ⟨⟨e, a⟩, b⟩ := A.groupAlgebraDegreeOneProjector_of an_holds₂ (A.k0_of an_holds₂) A.padicCharacterCoordinates_holds (A.actionBySymplecticSimilitudes_of_characterCoordinates A.padicCharacterCoordinates_holds) sp_holds₃ p M.C
  refine ⟨?_, fun A c δ d => ⟨?_, fun i => ?_⟩, fun m δ δ' c ⟨⟨w, s⟩, d⟩ ⟨⟨w', s'⟩, d'⟩ => ⟨⟨w + c • w', Sy_iff_ev_eq_rightDifferenceAction.2 fun f h i => ?_⟩, fun i => add_mem (d i) (Submodule.smul_mem _ c (d' i))⟩,
    fun m m' δ δ' ⟨⟨w, s⟩, d⟩ ⟨⟨w', s'⟩, d'⟩ => ?_, fun m δ ⟨⟨w, s⟩, d⟩ => ?_, fun w f _ => ev_word_loop_eq_zero M w f⟩
  · obtain ⟨e', c⟩ := (exists_word_lift_ev M).1 e
    refine ⟨e', fun f h o => ?_⟩
    obtain ⟨g, k, rfl⟩ := affine_factors_through_closed_surface M h
    rw [c g k, a g k (by simpa using o)]
  · obtain ⟨w, s⟩ := (b A c).1
    obtain ⟨w', t⟩ := (exists_word_lift_ev M).2 w
    refine ⟨w', Sy_iff_ev_eq_rightDifferenceAction.2 fun f h i => ?_⟩
    obtain ⟨g, k, rfl⟩ := affine_factors_through_closed_surface M h
    obtain ⟨i, rfl⟩ := M.e.surjective i
    have z : ∀ i, M.q (X.z (M.e i)) = M.C.z i := congrFun M.cap.1
    rw [t g k, Function.comp_apply, z, SurfaceGroupOuterActions.A.symbol_iff_eval_eq_rightDifferenceHom.1 s g k, d]
    simp only [map_sum, map_smul, Function.comp, rightDifferenceAction_i, SurfaceGroupOuterActions.A.rightDifferenceHom_generator, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply, LinearMap.sub_apply,
      Pi.sub_apply, rightTranslationHom₂_apply, SurfaceGroupOuterActions.A.rightTranslation_apply₃, Module.End.one_apply, one_mul, z, map_one]
  · obtain ⟨i, rfl⟩ := M.e.surjective i
    exact d i ▸ Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (generator_mem_homogeneousPart_one _)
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
      have := congrFun (levelLoweringOperators_kill (loop_leadingTerm_mem_levelLowering M) a) 1
      simp only [LinearMap.sub_apply, Pi.sub_apply, rightTranslationHom₂_apply, one_mul, ev_word_loop_eq_zero, Module.End.one_apply, evOp_apply_one_eq_zero an (ev_ev an w) h, sub_self, zero_sub, Pi.zero_apply, neg_eq_zero] at this
      rw [← b _ o, this, show ev 0 f = 0 from Finsupp.sum_zero_index]
      rfl)) (Classical.arbitrary _)
    refine .trans ?_ this
    simp only [mu, map_sum, map_sub, freeAlgebraDerivation_mul, Function.comp, dw_generator, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by abel
end ProPGrothendieck.SurfaceGroupOuterActions.K
