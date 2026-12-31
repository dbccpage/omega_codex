import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Frame.LineScaling

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter Topology Module ProPGrothendieck.MarkedExtensions₂.B ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C ProPGrothendieck.SO.F MulAut Multiplicative
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {U O : Subgroup Y.Q} {s : MulAut Y.Q} {τ : Multiplicative ℤ_[p] →* MulAut Y.Q} {q u : ℤ_[p]ˣ}
theorem hom_eq_of_eq_on_open_subgroup {m₁ m₂ : Y.Q → ℂ_[p]} (o : IsOpen (O : Set Y.Q)) (le : O ≤ U) (h1 : IsZeroExtendedHom U m₁) (h2 : IsZeroExtendedHom U m₂) (e : ∀ y ∈ O, m₁ y = m₂ y) : m₁ = m₂ :=
  sub_eq_zero.1 ((Ho_indicator_and_eq_zero_of_restrict ((formSubmodule U).sub_mem h1 h2) o le).2 fun y a => sub_eq_zero.2 (e y a))
variable (tp : IsInfiniteTwistedPairMultiplier τ s q u) (hs : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) (ht : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (τ (ofAdd 1))) (nq : ‖(q : ℤ_[p]) - 1‖ < 1)
include tp hs ht nq
theorem log_line_linear_on_characteristic_layer (cr : IsOpenCharacteristicSubgroup O) : (∀ m : Y.Q → ℂ_[p], IsZeroExtendedHom O m → lg (τ (ofAdd 1)) (lg s m) - lg s (lg (τ (ofAdd 1)) m) = lm p (zC p q) • lg (τ (ofAdd 1)) m) ∧ (∀ m : Y.Q → ℂ_[p], IsZeroExtendedHom O m → lg (τ (ofAdd 1)) (m ∘ s) = zC p q • (lg (τ (ofAdd 1)) m ∘ s)) ∧
    (∀ (z : ℤ_[p]) (m : Y.Q → ℂ_[p]), IsZeroExtendedHom O m → lg (τ (ofAdd z)) m = zC p z • lg (τ (ofAdd 1)) m) ∧ ∀ z : ℤ_[p], ∃ (j : ℕ) (N : _), IsUnipotentLogarithm O (τ (ofAdd z) ^ p ^ j) N := by
  obtain ⟨_, x, l, -, b⟩ := exists_surface_generators_dual_basis Y cr.1
  have ke : ∀ {k : MulAut Y.Q}, Continuous k → IsOpenInvariant k O := Ke_of_Cr cr
  have cτ := continuous_line_element tp
  obtain ⟨A, a⟩ := fr_ex b ht (ke ht.1)
  obtain ⟨lz, rel⟩ := fr_rel tp hs.1 cr b a
  obtain ⟨B, hB⟩ := fr_ex b hs (ke hs.1)
  obtain ⟨L₀, lq, eL, zL⟩ := fr_q nq
  have pw : ∀ n : ℕ, frP l _ s ^ n * A = ((q : ℤ_[p]) : ℚ_[p]) ^ n • (A * frP l _ s ^ n) := fun n => by
    induction n with
    | zero => simp
    | succ n i => rw [pow_succ, mul_assoc, rel, mul_smul_comm, ← mul_assoc, i, smul_mul_assoc, mul_assoc, smul_smul, ← pow_succ']
  have br := commutator_log_eq_smul hB lq pw
  have nil := fr_nil (fun z => tp.2.2.1 (zL.1 z)) br
  refine ⟨fun m h => ?_, fun m h => ?_, fun z m h => ?_, fun z => ?_⟩
  · rw [lg_eq_frA b hs.1 (ke hs.1) hB h, lg_eq_frA b ht.1 (ke ht.1) a h, lg_eq_frA b ht.1 (ke ht.1) a (hom_frame_action b _ _), lg_eq_frA b hs.1 (ke hs.1) hB (hom_frame_action b _ _), frame_action_frame_action b, frame_action_frame_action b, ← frame_action_sub, br, frame_action_smul, eL]
  · rw [lg_eq_frA b ht.1 (ke ht.1) a h, comp_eq_frame_action_frame_matrix b (hom_frame_action b _ _) hs.1 (ke hs.1), comp_eq_frame_action_frame_matrix b h hs.1 (ke hs.1), lg_eq_frA b ht.1 (ke ht.1) a (hom_frame_action b _ _), frame_action_frame_action b, frame_action_frame_action b, rel, frame_action_smul]; rfl
  · rw [lg_eq_frA b (cτ _) (ke (cτ _)) (lz z) h, frame_action_smul, ← lg_eq_frA b ht.1 (ke ht.1) a h]; rfl
  · obtain ⟨j, e, z0⟩ := fr_uni (lz z) (nil.smul _)
    refine ⟨j, _, e, fun m h => ?_, rfl⟩
    rw [pb_sub_one_pow_eq_frA b (continuous_coe_pow (cτ _) _) (ke (continuous_coe_pow (cτ _) _)) e h, fr_pow b (cτ _) (ke (cτ _)), z0, ← sub_self (1 : SenTheoryCharts.Mx _ ℚ_[p]), frame_action_sub, sub_self]; rfl
theorem fr_op (o : IsOpen (U : Set Y.Q)) : (∀ m : Y.Q → ℂ_[p], IsZeroExtendedHom U m → lg (τ (ofAdd 1)) (lg s m) - lg s (lg (τ (ofAdd 1)) m) = lm p (zC p q) • lg (τ (ofAdd 1)) m) ∧ (IsOpenInvariant s U → ∀ m : Y.Q → ℂ_[p], IsZeroExtendedHom U m → lg (τ (ofAdd 1)) (m ∘ s) = zC p q • (lg (τ (ofAdd 1)) m ∘ s)) ∧
    ∀ (z : ℤ_[p]) (m : Y.Q → ℂ_[p]), IsZeroExtendedHom U m → lg (τ (ofAdd z)) m = zC p z • lg (τ (ofAdd 1)) m := by
  obtain ⟨O, le, cr⟩ := exists_cr_le_of_isOpen o
  obtain ⟨c1, c2, c3, -⟩ := log_line_linear_on_characteristic_layer tp hs ht nq cr
  have H := fun {k} (sm : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) {m} (h : IsZeroExtendedHom U m) => log_form_isForm sm o h
  refine ⟨fun m h => hom_eq_of_eq_on_open_subgroup cr.1 le ((formSubmodule U).sub_mem (H ht (H hs h)) (H hs (H ht h))) ((formSubmodule U).smul_mem _ (H ht h)) fun y a => ?_,
    fun ke m h => hom_eq_of_eq_on_open_subgroup cr.1 le (H ht (isForm_comp_of_isOpenInvariant h hs.1 ke)) ((formSubmodule U).smul_mem _ (isForm_comp_of_isOpenInvariant (H ht h) hs.1 ke)) fun y a => ?_, fun z m h => hom_eq_of_eq_on_open_subgroup cr.1 le (H (small_line_element_of_small_generator tp ht _) h) ((formSubmodule U).smul_mem _ (H ht h)) fun y a => ?_⟩
  · have := congrFun (c1 _ (Ho_indicator_and_eq_zero_of_restrict h cr.1 le).1) y
    rw [lg_indicator₂ hs cr.1, lg_indicator₂ ht cr.1, lg_indicator₂ ht cr.1, lg_indicator₂ hs cr.1] at this
    simpa [Set.indicator_of_mem (show y ∈ (O : Set Y.Q) from a)] using this
  · have := congrFun (c2 _ (Ho_indicator_and_eq_zero_of_restrict h cr.1 le).1) y
    rw [show Set.indicator O m ∘ s = Set.indicator O (m ∘ s) from funext fun y => by simp [Set.indicator_apply, (Ke_of_Cr cr hs.1).2], lg_indicator₂ ht cr.1, lg_indicator₂ ht cr.1] at this
    simpa [Set.indicator_of_mem (show y ∈ (O : Set Y.Q) from a), Set.indicator_of_mem (show s y ∈ (O : Set Y.Q) from cr.2 s hs.1 y a)] using this
  · have := congrFun (c3 z _ (Ho_indicator_and_eq_zero_of_restrict h cr.1 le).1) y
    rw [lg_indicator₂ (small_line_element_of_small_generator tp ht _) cr.1, lg_indicator₂ ht cr.1] at this
    simpa [Set.indicator_of_mem (show y ∈ (O : Set Y.Q) from a)] using this
end ProPGrothendieck.SO.A
