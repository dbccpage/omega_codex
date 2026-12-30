import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PrimePowerLengths.RankAtOneLevel
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.LengthModule

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP Classical ValLat PeriodBoundConeSystems.Gw PeriodBoundGradedLattices.Gr PeriodBoundJetGap.Gq
open PeriodBoundJetGap.Lq (zM cast_integralMatrix_eq_rationalMatrix)
namespace Ww
section
variable {R G ι : Type} [CommRing R] [Group G] [Fintype ι] {M : FiniteLengthSystem.{0} R} {d : ι → ℕ} {k : ℕ} {Y : M.Sub ι}
def GradedSubobjectCondition (d : ι → ℕ) (k : ℕ) (Y : M.Sub ι) : Prop := ∀ c, Y.map (pjR R fun a => d a / 2 ^ k = c) ≤ Y
def ctR (E : ι → Prop) (Y : M.Sub ι) : M.Sub ι := Y ⊓ vanishingOnSubmodule M E ⊔ Y.map (pjR R E)
theorem mem_of_apply_eq₂ {x y} (h : x ∈ Y.1) (e : ∀ a, y a = x a) : y ∈ Y.1 := (funext e : y = x) ▸ h
theorem heightTerm_top_of_lt_two_pow (h : ∀ a, d a < 2 ^ k) : GradedSubobjectCondition d k Y := by
  rintro c _ ⟨x, hx, rfl⟩
  by_cases e : 0 = c
  · refine mem_of_apply_eq₂ (hx) fun a => ?_; simp [act_pjR, Nat.div_eq_of_lt (h a), e]
  · refine mem_of_apply_eq₂ (Y.1.zero_mem) fun a => ?_; simp [act_pjR, Nat.div_eq_of_lt (h a), e]
theorem GradedSubobjectCondition.ct (h : GradedSubobjectCondition d (k + 1) Y) : GradedSubobjectCondition d k (ctR (fun a => d a / 2 ^ k % 2 = 0) Y) := fun c => by
  rw [ctR, Sub.map_sup]
  refine sup_le_sup ?_ ?_
  · rintro _ ⟨x, ⟨hx, z⟩, rfl⟩
    replace z := mem_vanishingOnSubmodule.1 z
    refine ⟨?_, mem_vanishingOnSubmodule.2 fun a e => by rw [act_pjR, z a e, ite_self]⟩
    by_cases e : c % 2 = 0
    · refine mem_of_apply_eq₂ (Y.1.zero_mem) fun a => ?_
      rw [act_pjR]; split_ifs with k
      exacts [z a (k ▸ e), rfl]
    · refine mem_of_apply_eq₂ (h (c / 2) ⟨x, hx, rfl⟩) fun a => ?_
      simp only [act_pjR, dv]; split_ifs with k k' k'
      exacts [rfl, by omega, (z a (by omega)).symm, rfl]
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    by_cases e : c % 2 = 0
    · refine ⟨_, h (c / 2) ⟨x, hx, rfl⟩, funext fun a => ?_⟩
      simp only [act_pjR, dv]; split_ifs <;> first | rfl | omega
    · refine mem_of_apply_eq₂ (Submodule.zero_mem _) fun a => ?_
      simp only [act_pjR]; split_ifs <;> first | rfl | omega
theorem GradedSubobjectCondition.pc (h : GradedSubobjectCondition d (k + 1) Y) (c) : pcR d c Y ≤ pcR d c (ctR (fun a => d a / 2 ^ k % 2 = 0) Y) := fun y hy => by
  obtain ⟨x, hx, z, e⟩ := mem_gradedPiece_iff.1 hy
  by_cases p : c / 2 ^ k % 2 = 0
  · refine mem_gradedPiece_iff.2 ⟨_, Submodule.mem_sup_right ⟨x, hx, rfl⟩, fun a l => by rw [act_pjR, z a l, ite_self], fun a => ?_⟩
    rw [e, act_pjR]; split_ifs with k k'
    exacts [rfl, (k' (k ▸ p)).elim, rfl]
  · refine mem_gradedPiece_iff.2 ⟨_, Submodule.mem_sup_left ⟨h (c / 2 ^ (k + 1)) ⟨x, hx, rfl⟩, mem_vanishingOnSubmodule.2 fun a l => ?_⟩,
      fun a l => by rw [act_pjR, z a l, ite_self], fun a => ?_⟩
    · rw [act_pjR]; split_ifs with q
      · rw [dv, dv] at q
        exact z a (Nat.lt_of_div_lt_div (c := 2 ^ k) (by omega))
      · rfl
    · rw [e, act_pjR]; split_ifs with k k'
      exacts [rfl, (k' (k ▸ rfl)).elim, rfl]
theorem length_sup_map_coordProjection {E : ι → Prop} {Z : M.Sub ι} (h : Z ≤ vanishingOnSubmodule M E) : lg (Z ⊔ Y.map (pjR R E) : M.Sub ι) = lg Z + lg (Y.map (pjR R E) : M.Sub ι) := by
  rw [← length_modular₂, show Z ⊓ Y.map (pjR R E) = ⊥ from bot_unique ?_, length_bot₂, add_zero]
  rintro _ ⟨a, y, -, rfl⟩
  funext i
  have := mem_vanishingOnSubmodule.1 (h a) i
  rw [act_pjR] at this ⊢
  split_ifs at this ⊢ with k
  exacts [this k, rfl]
theorem length_cut_eq (E : ι → Prop) : lg (ctR E Y) = lg Y := (length_sup_map_coordProjection inf_le_right).trans ((add_comm _ _).trans (length_eq_map_add_ker _ _).symm)
theorem GradedSubobjectCondition.gr (h : GradedSubobjectCondition d (k + 1) Y) (α : FiniteLengthSystem.Act G M) {s : ι → G} (f : ∀ a a', d a = d a' → s a = s a') :
    gradedTranslateSubmodule α d s Y = gradedTranslateSubmodule α d s (ctR (fun a => d a / 2 ^ k % 2 = 0) Y) :=
  eq_of_le_of_val_le (iSup_mono fun _ => Hom.mono _ (h.pc _)) ((length_graded_over_ring f).trans ((length_cut_eq _).trans (length_graded_over_ring f).symm)).le
omit [Fintype ι] in
theorem coordinateProjection_map {R' : Type} [CommRing R'] (f : R →+* R') (E : ι → Prop) : (pjR R E).map f = pjR R' E := by
  ext a c; simp [pjR, apply_ite f]
end
variable {L O : Type} [Field L] [NumberField L] [CommRing O] {A : Arith} {ι κ : Type} [Fintype ι] [Fintype κ] {v : Plc L} {d : ℕ}
  {ρ : 𝓞 L →+* O} {mo : StableSubobjectModule A.toLeveledPartitionPartyModel (FieldMatrixRepresentation.nf L)} (w : OneLevelWindow v d mo ρ)
omit [Fintype ι] in
theorem integerMatrix_coordinateProjection (E : ι → Prop) : zM (pjR (𝓞 L) E) = pz fun x : ι × B L => E x.1 := by
  rw [← restrictedMatrix_eq_integerMatrix]
  ext ⟨a, x⟩ ⟨c, y⟩
  by_cases h : a = c ∧ E a
  · simp [mm, pjR, pz, h.1, h.1 ▸ h.2, one_apply]
  · rw [mm, pjR, if_neg h, map_zero, pz, of_apply, if_neg fun e => h ⟨congrArg Prod.fst e.1, e.2⟩]; rfl
theorem underlying_cut (E : ι → Prop) (x : mo.M.Sub ι) : mo.ε ι (ctR E x) = cut (fun p => E p.1) (mo.ε ι x) := by
  have e : (FieldMatrixRepresentation.nf L).m (pjR L E) = prj fun p : ι × B L => E p.1 := by
    rw [FieldMatrixRepresentation.nf_m, ← coordinateProjection_map (algebraMap (𝓞 L) L), ← cast_integralMatrix_eq_rationalMatrix, integerMatrix_coordinateProjection]; rfl
  rw [ctR, SupHomClass.map_sup, InfHomClass.map_inf, vanishingOnSubmodule, mo.ε_comap, mo.ε_map, BotHomClass.map_bot, e]; rfl
theorem OneLevelWindow.pj (E : ι → Prop) (x) : (w.r ι x).map (pjR O E) ≤ w.r ι (x.map (pjR L E)) := by
  have := w.r_map (pjR _ E) x
  rwa [PeriodBoundConeSystems.up, coordinateProjection_map, coordinateProjection_map] at this
theorem OneLevelWindow.pow (U) : w.r ι (Sub.pow ι U) = (w.r _ U).pow ι := eq_of_le_of_val_le (fun x hx => Sub.mem_pow.2 fun i => by
  have := w.r_map (sel _ fun _ : Unit => i) (Sub.pow ι U)
  rw [PeriodBoundConeSystems.up, selectionMatrix_map₄, selectionMatrix_map₄] at this
  exact (this.trans ((w.r _).monotone ((Sub.map_pow_le _ _).trans (Sub.pow_unit _).le))) (Sub.mem_map_selection_iff.2 ⟨x, hx, rfl⟩))
  (show lg _ ≤ lg _ by rw [w.preserves_length, length_pow₃, length_pow₃, w.preserves_length])
variable (v d) in
def dc (e : ι → ℕ) : ℕ → A.M.Sub (ι × B L) → ℝ
  | 0, _ => 0
  | k + 1, S => df (av v) d (A.bar v.p (Arith.img (pz (PeriodBoundGradedLattices.Gr.ev e _ k)) S)) ((A.bar v.p S).map (pz (PeriodBoundGradedLattices.Gr.ev e _ k))) + dc e k (cut (PeriodBoundGradedLattices.Gr.ev e _ k) S)
theorem levelDefect_nonneg (e : ι → ℕ) : ∀ k (S : A.M.Sub (ι × B L)), 0 ≤ dc v d e k S
  | 0, _ => le_rfl
  | k + 1, _ => add_nonneg ENNReal.toReal_nonneg (levelDefect_nonneg e k _)
theorem OneLevelWindow.gr {e : ι → ℕ} {s : ι → GG Name} (f : ∀ a a', e a = e a' → s a = s a') : ∀ k (x : mo.M.Sub ι), GradedSubobjectCondition e k x →
    d1 (gradedTranslateSubmodule w.α e s (w.r ι x)) (w.r ι (gradedTranslateSubmodule mo.a e s x)) ≤ 2 * (cw v d * dc v d e k (mo.ε ι x))
  | 0, x, i => by
    rw [eq_of_le_of_val_le (a := gradedTranslateSubmodule w.α e s (w.r ι x)) (b := w.r ι (gradedTranslateSubmodule mo.a e s x)) (iSup_le fun a => (Hom.mono _
      ((Sub.map_mono _ inf_le_left).trans ((w.pj _ x).trans ((w.r ι).monotone (le_gradedPiece (by simpa using i (e a)) (by
        rintro _ ⟨y, -, rfl⟩; exact mem_vanishingOnSubmodule.2 fun c n => (act_pjR _ _ _).trans (if_neg n))))))).trans
      ((w.r_act ι _ _).ge.trans ((w.r ι).monotone (le_grR a)))) (show lg _ ≤ lg _ by rw [w.preserves_length, length_graded_over_ring f, length_graded_over_ring f, w.preserves_length]), d1_self]
    simp [dc]
  | k + 1, x, i => by
    have ih := OneLevelWindow.gr f k _ i.ct
    have i' : GradedSubobjectCondition e (k + 1) (w.r ι x) := fun c => (w.pj _ x).trans ((w.r ι).monotone (i c))
    let E := fun a => e a / 2 ^ k % 2 = 0
    have z : w.r ι (x ⊓ vanishingOnSubmodule _ E) ≤ vanishingOnSubmodule _ E := Sub.map_le_iff.1 ((w.pj E _).trans (((w.r ι).monotone (Sub.map_le_iff.2 inf_le_right)).trans w.bot.le))
    have t := (d1_map_le (f := gradedTranslateSubmodule w.α e s) (fun _ _ => gradedTranslateSubmodule_mono) (fun _ => length_graded_over_ring f) _ _).trans (latticeDist_le_val_add_val_sub (L := w.M.Sub ι) (a := ctR E (w.r ι x))
      (b := w.r ι (ctR E x)) (sup_le_sup_right (le_inf ((w.r ι).monotone inf_le_left) z) _)
      ((sup_le_sup_left (w.pj E x) _).trans ((w.r ι).monotone.le_map_sup _ _)))
    have q := w.d_map (pjR _ E) x
    have l := length_eq_map_add_ker (pjR L E) x
    simp only [val_eq_length] at t
    rw [length_sup_map_coordProjection z, length_cut_eq, w.preserves_length, w.preserves_length, w.preserves_length, length_cut_eq, vanishingOnSubmodule] at t
    rw [PeriodBoundConeSystems.up, coordinateProjection_map, coordinateProjection_map, integerMatrix_coordinateProjection, w.preserves_length] at q
    rw [underlying_cut] at ih
    rw [i'.gr _ f, i.gr _ f, dc, mul_add]
    refine (d1_triangle _ _ _).trans ((add_le_add t ih).trans ?_)
    refine (add_le_add (le_trans ?_ (congrArg (HMul.hMul 2) q).le) le_rfl).trans_eq (mul_add _ _ _).symm
    linarith
variable (dg : Degree A) (Q : Finset (Plc L)) {S S' : A.M.Sub (ι × B L)}
include dg
theorem sum_map (θ : Matrix κ ι (𝓞 L)) (s : Stable S) (h : A.Word S) :
    ∑ v ∈ Q, Real.log v.p.1 * df (av v) d (A.bar v.p (Arith.img (zM θ) S)) ((A.bar v.p S).map (zM θ)) ≤
      ∑ P ∈ Q.image (·.p), Real.log P.1 * A.tauAt P (zM θ) S :=
  sum_df Q (fun P => A.bar P (Arith.img (zM θ) S)) (fun P => (A.bar P S).map (zM θ)) (fun P => A.tauAtE P (zM θ) S) fun P =>
    ⟨stable_at_prime_of_stable (by rw [Arith.img, cast_integralMatrix_eq_rationalMatrix, ← FieldMatrixRepresentation.nf_m]; exact Gw.stable_iff_for_grading.1 ((Gw.stable_iff_for_grading.2 s).map _)), (stable_at_prime_of_stable s).map θ, bar_o _, le_rfl,
      Arith.tauAtE_ne_top P (dg.summable _ _ h)⟩
theorem le_tau (Ps : Finset Nat.Primes) (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.Word S) : ∑ P ∈ Ps, Real.log P.1 * A.tauAt P t S ≤ A.tau t S :=
  (Arith.summable_tau (dg.summable _ _ h)).sum_le_tsum _ fun P _ => mul_nonneg (Real.log_natCast_nonneg _) (tauAt_nonneg _ _ _)
theorem sum_placeTerms_le_sum_log_mul (e : ι → ℕ) : ∀ k (S : A.M.Sub (ι × B L)), Stable S → A.Word S →
    ∑ v ∈ Q, Real.log v.p.1 * dc v d e k S ≤ ∑ P ∈ Q.image (·.p), Real.log P.1 * tc P (PeriodBoundGradedLattices.Gr.ev e _) k S
  | 0, _, _, _ => by simp [dc, tc]
  | k + 1, S, s, h => by
    have := sum_map (d := d) dg Q (pjR _ fun a => e a / 2 ^ k % 2 = 0) s h
    rw [integerMatrix_coordinateProjection] at this
    simp only [dc, tc, mul_add, Finset.sum_add_distrib]
    exact add_le_add this (sum_placeTerms_le_sum_log_mul e k _ (cut_st dg e s k) (cut_word h))
omit dg in
variable (v d) in
def csW (S S' : A.M.Sub (ι × B L)) : ℝ := df (av v) d (A.bar v.p (S ⊔ S')) (A.bar v.p S ⊔ A.bar v.p S')
omit dg in
theorem bar_dif (P) (S S' : A.M.Sub κ) : (A.pl P).T.rel (A.bar P (S ⊔ S')) (A.bar P S ⊔ A.bar P S') ≤
    A.tauAtE P (fromCols (1 : Matrix κ κ ℤ) (-1 : Matrix κ κ ℤ)) (Arith.subDirectSum S S') := by
  rw [Arith.tauAtE, cast_dif, map_dif, A.bar_oplus, Sub.map_fromCols, Sub.map_one]
  refine (A.pl P).T.rel_anti_right _ (sup_le_sup_left ?_ _)
  rw [← neg_one_smul ℤ]; exact (Sub.map_smul_le _ _ _).trans (Sub.map_one _).le
theorem sum_cs {C} (T : TauLaws dg) (H : HtLaws dg C) (s : Stable S) (h : A.Word S) (s' : Stable S') (h' : A.Word S') :
    ∑ v ∈ Q, Real.log v.p.1 * csW v d S S' + HeightForForm dg (S ⊔ S') (EmbeddingNormSqForm L ι) + HeightForForm dg (S ⊓ S') (EmbeddingNormSqForm L ι) ≤
      HeightForForm dg S (EmbeddingNormSqForm L ι) + HeightForForm dg S' (EmbeddingNormSqForm L ι) + 40 * C * mu (card (ι × B L)) := by
  have o := Arith.word_osum_of_word h h'
  exact le_trans (add_le_add (add_le_add ((sum_df Q (fun P => A.bar P (S ⊔ S')) (fun P => A.bar P S ⊔ A.bar P S')
    (fun P => A.tauAtE P _ _) fun P => ⟨stable_at_prime_of_stable fun α => (Sub.map_sup _ _ _).trans_le (sup_le_sup (s α) (s' α)), (stable_at_prime_of_stable s).sup (stable_at_prime_of_stable s'),
      bar_o _, bar_dif P S S', Arith.tauAtE_ne_top P (dg.summable _ _ o)⟩).trans (le_tau dg _ _ o)) le_rfl) le_rfl) (tau_dif T H h h' (chartLaws_holds.pos _))
end Ww

end JetModuleSystems
