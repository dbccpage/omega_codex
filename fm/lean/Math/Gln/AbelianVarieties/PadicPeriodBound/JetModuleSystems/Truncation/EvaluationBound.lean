import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Truncation.FiltrationApproximation
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Truncation.OrthogonalDegrees
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Truncation.ScaledForms
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.FoundationStatement

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP PeriodBoundConeSystems.Ga Ct Scale Sight
namespace TruncationEvaluationBound
variable {A : Arith} {dg : Degree A}
theorem mor_ev {L P ι ι' κ : Type} [Field L] [NumberField L] [Fintype P] [Fintype ι] [Fintype ι'] [Fintype κ] [DecidableEq ι] [DecidableEq ι']
    {σ : P → L →+* ℂ} (dg : Degree A) (h : Places σ) {S : A.M.Sub (ι × B L)} {S' : A.M.Sub (ι' × B L)} (o : (redL σ S).IsAdmissibleObject) (o' : (redL σ S').IsAdmissibleObject) (s : Stable S')
    {θ : Matrix ι' ι L} (m : S.map (ratM θ) ≤ S') {a : P → Matrix κ ι' ℂ} {t : P → Matrix κ ι ℂ} {r c : ℝ} (r0 : 0 ≤ r) (c0 : 0 ≤ c)
    (k : ∀ p, Up 0 c (θ.map (σ p)) ∧ Up 0 0 (a p) ∧ Up 0 (c - r) (a p * θ.map (σ p) - t p)) :
    Obj.Mor r (c + 1 + (c + 1 + (0 + 2 + 0 + 1) + 1) + 1) ((redL σ S).map (realMatrixOfComplexFamily t)) ((redL σ S').map (realMatrixOfComplexFamily a)) := by
  obtain ⟨-, ⟨C, -, FL⟩, -⟩ := head.2.2.2 A dg
  have M := morLaws formLaws A
  have M' := mapLaws formLaws A
  have K := chartLaws L
  have bd : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {t : P → Matrix κ ι ℂ} {c}, (∀ p, Up 0 c (t p)) → HeightLimitLattices.Bd c (realMatrixOfComplexFamily t) :=
    fun k => K.real_bd _ _ fun p v => (all_rel (k p) v).trans_eq (by rw [one_mulVec]; rfl)
  obtain ⟨φ, x, y⟩ := (FL L).off σ θ S S' _ (0 : Matrix Empty _ ℝ) r 0 h r0 le_rfl s m fun v _ => by
    rw [sub_self, zero_mulVec, map_zero]; exact mul_nonneg (Real.exp_pos _).le (euclideanForm_nonneg _)
  refine M.trans (M.ok_map _ o) (by linarith) (by linarith) (M'.close o r0 c0 ?_) (M.trans (M.ok_map _ o) (by linarith) (by linarith)
    (M'.mul _ r o c0 (bd fun p => (k p).1)).2 (M'.map (M.ok_map _ o) o' le_rfl (bd fun p => (k p).2.1) ⟨φ, x, fun v => y v (Subsingleton.elim _ _)⟩))
  rw [← K.real_mul, ← K.real_sub]
  exact bd fun p => neg_sub _ (t p) ▸ rel_neg (k p).2.2
theorem val_tw {s : Scale} {k : s.Amb} (Λ : Lim dg k) {X Y : Seq A k} (x : Adm X) (y : Adm Y) {e : ∀ j, k.k j → ℕ} {D : ∀ j, (X j).ι → ℕ} {D' : ∀ j, (Y j).ι → ℕ}
    (g : ∀ᶠ j in (s.U : Filter ℕ), IsGradedObject (e j) (X j) (D j) ∧ IsGradedObject (e j) (Y j) (D' j)) (ρ : ℕ → ℕ → GG Name) :
    val (Λ.cls (fun j => twO (ρ j) (X j) (D j)) ⊔ Λ.cls fun j => twO (ρ j) (Y j) (D' j)) =
      val (Λ.cls (fun j => twO 1 (X j) (D j)) ⊔ Λ.cls fun j => twO 1 (Y j) (D' j)) := by
  have M := morLaws formLaws A
  have ad : ∀ {X : Seq A k} (ρ : ℕ → ℕ → GG Name) (D : ∀ j, (X j).ι → ℕ), Adm X → Adm (k := k) fun j => twO (ρ j) (X j) (D j) := fun _ _ x =>
    ⟨x.1.mono fun _ o => ⟨GB.gr_word _ _ o.word, o.pos, o.le⟩, x.2⟩
  obtain ⟨C, h⟩ := len_tw dg
  rw [← Λ.cls_add _ _ (ad _ _ x) (ad _ _ y), ← Λ.cls_add _ _ (ad (fun _ => 1) _ x) (ad (fun _ => 1) _ y)]
  simp only [tw_add]
  exact (Λ.val_cls _ (ad _ _ (x.add M y))).unique ((Λ.val_cls _ (ad (fun _ => 1) _ (x.add M y))).of_near ((x.add M y).sm.mu C)
    (((x.add M y).1.and g).mono fun j k => h _ _ k.1 (k.2.1.add k.2.2)))
variable {b : Base} {F : Fld} {W : BoundedHeightWordSystem dg b F} {W₀ : BoundedHeightWordSystem dg b PeriodBoundConeSystems.Rat} {S : Sight b F} {ι₀ ι κ : ExponentialSizeIndexSets b} {fit : (lo S).Fit} (Λ : ∀ ι, Lim dg (amb fit ι))
theorem exists_em (V : LV W W₀ S) (ι) : ∃ e : LengthPreservingMonotoneMap (V.Λ ι).W (Λ ι).W, ∀ X, Adm X → e.f ((V.Λ ι).cls X) = (Λ ι).cls X := by
  have M := morLaws formLaws A
  have LL := fun s => ((head.2.2.2 A dg).2.2 s).2
  have hv : ∀ X, Adm (k := amb V.fit ι) X → val ((Λ ι).cls X) = val ((V.Λ ι).cls X) := fun X x =>
    tendsto_nhds_unique ((Λ ι).val_cls X (adm_lo (S := S) x)) ((V.Λ ι).val_cls X x)
  have mo : ∀ X Y, Adm (k := amb V.fit ι) X → Adm (k := amb V.fit ι) Y → (V.Λ ι).cls X ≤ (V.Λ ι).cls Y → (Λ ι).cls X ≤ (Λ ι).cls Y := fun X Y x y l =>
    le_sup_left.trans (ValLat.eq_of_le_of_val_le le_sup_right (by
      rw [← (Λ ι).cls_add _ _ (adm_lo (S := S) x) (adm_lo (S := S) y), hv _ (x.add M y), (V.Λ ι).cls_add _ _ x y, sup_eq_right.2 l, hv _ y])).ge
  have r := (V.Λ ι).rep_adm
  have c := (V.Λ ι).cls_rep
  have hw : ∀ x, val ((Λ ι).cls ((V.Λ ι).rep x)) = val x := fun x => by rw [hv _ (r x), c]
  exact ⟨⟨⟨_, fun x y l => mo _ _ (r x) (r y) (by rwa [c, c])⟩, hw, RkLat.eq_top_of_val ((mass_one LL Λ ι).trans ((mass_one LL V.Λ ι).symm.trans (hw ⊤).symm)).le⟩,
    fun X x => le_antisymm (mo _ _ (r _) x (c _).le) (mo _ _ x (r _) (c _).ge)⟩
theorem mp_mp {j} (s : Matrix (κ.ι j) (ι.ι j) (F.L j)) (t : Matrix (ι.ι j) (ι₀.ι j) (F.L j)) (x) : W.L.mp s (W.L.mp t x) = W.L.mp (s * t) x :=
  W.L.ext' (by simp only [W.L.e_mp]; exact FieldMatrixRepresentation.map_map (W := A.toLeveledPartitionPartyModel) _ _ _ _)
theorem w_mp {j} (t : Matrix (ι.ι j) (ι₀.ι j) (F.L j)) {x} (h : A.Word (W.L.e x)) : A.Word (W.L.e (W.L.mp t x)) := by
  rw [W.L.e_mp]; exact Arith.word_map _ h
theorem e_le {j} {t : Matrix (ι.ι j) (ι₀.ι j) (F.L j)} {x y} (h : W.L.mp t x ≤ y) : (W.L.e x).map (ratM t) ≤ W.L.e y := by
  rw [← FieldMatrixRepresentation.nf_m, ← W.L.e_mp]; exact OrderHomClass.mono _ h
theorem admissible_reduction_of_word {j} {x : W.L.T ι j} (h : A.Word (W.L.e x)) : (redL (S.σ j) (W.L.e x)).IsAdmissibleObject :=
  ⟨h, embeddingForm_posDef, fun v => (le_mul_of_one_le_left (euclideanForm_nonneg _) one_le_two).trans (two_mul_euclideanForm_embedding_le (S.places j) v)⟩
theorem hull_w (m : LevelwiseModuleStructure W.L) {j} (𝒜 : Subalgebra (F.L j) (Matrix (ι.ι j) (ι.ι j) (F.L j))) (φ : Matrix (ι.ι j) (ι₀.ι j) (F.L j)) {u : W.L.T ι₀ j} {H}
    (h : ∀ s ∈ 𝒜, W.L.mp (s * φ) u ≤ H) {ε : ℝ} (p : 0 < ε) : ∃ w U, A.Word (W.L.e w) ∧ ValLat.rel u w ≤ ε ∧ ValLat.rel U H ≤ ε ∧ W.L.mp φ w ≤ U ∧
      A.Word (W.L.e U) ∧ ∀ s ∈ 𝒜, W.L.mp s U ≤ U := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian 𝒜.toSubmodule
  have n := ι₀.pos j
  have n' : (1 : ℝ) ≤ card (ι.ι j) := Nat.one_le_cast.2 card_pos
  obtain ⟨w, hw, d⟩ := (W.dense ι₀ j).ge (Set.mem_univ u) (ε / (s.card * card (ι₀.ι j) + 1)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at d
  have d0 := ValLat.d1_nonneg u w
  have sp : ∀ a ∈ 𝒜, W.L.mp (a * φ) w ≤ s.sup fun a => W.L.mp (a * φ) w := fun a ha => m.ms.le_of (by
    erw [m.e_mp, ← Sub.map_map]
    refine sub_map_le_of_mem_span (s := s) (fun t ht => ?_) (hs.ge ha)
    rw [Sub.map_map, ← m.e_mp]
    exact m.e.monotone (Finset.le_sup (f := fun a => W.L.mp (a * φ) w) ht))
  have im : ∀ a ∈ s, a ∈ 𝒜 := fun a ha => hs.le (Submodule.subset_span ha)
  refine ⟨w, _, hw, ?_, ?_, Matrix.one_mul φ ▸ sp 1 (one_mem _), Finset.sup_induction (p := fun U => A.Word (W.L.e U)) ?_
    (fun _ x _ y => (wd W ι j).sup_mem x y) fun _ _ => w_mp _ hw, fun a ha => ?_⟩
  · have := ValLat.d1_eq u w
    nlinarith [ValLat.rel_nonneg w u, mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) n.le]
  · have := valDist_finset_sup_le s (fun a => W.L.mp (a * φ) u) (fun a => W.L.mp (a * φ) w) (card (ι₀.ι j) * ValLat.d1 u w) fun a => by
      have k := d1_map (a * φ) (m.e u) (m.e w)
      have k' := ValLat.d1_nonneg (L := (m.mo j).M.Sub _) ((m.e u).map (a * φ)) ((m.e w).map (a * φ))
      simp only [ValLat.d1, m.val_e, OrderIso.map_sup, OrderIso.map_inf, m.e_mp, ← mul_sub, mul_inv_cancel_left₀ n.ne'] at k k' ⊢
      exact (mul_le_of_le_one_left k' (inv_le_one_of_one_le₀ n')).trans k
    rw [ValLat.d1_eq] at this
    refine (ValLat.rel_anti_right _ (Finset.sup_le fun a ha => h a (im a ha))).trans ?_
    nlinarith [ValLat.rel_nonneg (s.sup fun a => W.L.mp (a * φ) u) (s.sup fun a => W.L.mp (a * φ) w)]
  · rw [BotHomClass.map_bot]; exact Word.bot _
  · refine Finset.sup_induction (p := fun U => W.L.mp a U ≤ _) (m.ms.le_of ?_) (fun _ x _ y => (m.ms.mp_sup _ _ _).trans_le (sup_le x y)) fun t ht => ?_
    · erw [m.e_mp, OrderIso.map_bot, Sub.map_bot]; exact bot_le
    · rw [mp_mp, ← Matrix.mul_assoc]; exact sp _ (mul_mem ha (im t ht))
variable (χ : Chart S κ ι)
abbrev EvaluationObjectSequence (u : ∀ j, W.L.T ι j) : Seq A (amb fit κ) := fun j => (redL (S.σ j) (W.L.e (u j))).map (realMatrixOfComplexFamily (χ.a j))
def EvaluationBoundCondition (u : ∀ j, W.L.T ι j) : Prop := ∀ᶠ j in (b.U : Filter ℕ), A.Word (W.L.e (u j)) ∧ ∀ s ∈ χ.alg j, W.L.mp s (u j) ≤ u j
theorem to_h : (sc fit κ).NormalizedTendsto (fun j => χ.h j * card (ι.ι j × B (F.L j))) 0 := Tendsto.congr (fun j => by
  have : (card (S.P j × Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
  beta_reduce
  rw [card_eq (S := S)]
  simp only [card_prod (κ.ι j), card_prod (ι.ι j)]; push_cast
  rw [div_div, ← mul_assoc, ← mul_assoc, mul_div_mul_right _ _ this]) χ.small
theorem h_ge : ∀ᶠ j in (b.U : Filter ℕ), b.H₀ j ^ 2 ≤ χ.h j := χ.ok.mono fun j k => by
  linarith [k.2.2.1, Real.log_nonneg ((S.one_le_placeWeight j).trans (S.le j))]
variable {χ} {u u' : ∀ j, W.L.T ι j}
theorem EvaluationBoundCondition.adm (h : EvaluationBoundCondition χ u) : Adm (EvaluationObjectSequence (fit := fit) χ u) := by
  refine ⟨h.mono fun j k => (morLaws formLaws A).ok_map _ (admissible_reduction_of_word k.1), ?_⟩
  obtain ⟨c, c0, k⟩ := Ga.exists_small_and_log_card_le (S := lo S) W.small ι
  refine ((to_h χ).mul₀ (1 + c)).squeeze ((k.and (h_ge χ)).mono fun j k => ?_)
  rw [abs_of_nonneg (errorTerm_nonneg (sq_nonneg _) _)]
  change b.H₀ j ^ 2 * (card (ι.ι j × B (F.L j)) : ℝ) + card (ι.ι j × B (F.L j)) * Real.log (2 * card (ι.ι j × B (F.L j)) + 2) ≤ _
  have n := Nat.cast_nonneg (α := ℝ) (card (ι.ι j × B (F.L j)))
  nlinarith [mul_le_mul_of_nonneg_left (k.1.2.trans (mul_le_mul_of_nonneg_left k.2 c0)) n, mul_le_mul_of_nonneg_left k.2 n]
theorem EvaluationBoundCondition.val (h : EvaluationBoundCondition χ u) : val ((Λ κ).cls (EvaluationObjectSequence χ u)) ≤ val ((W.L.U ι).cls u) := by
  obtain ⟨T, ⟨C, H, FL⟩, -⟩ := head.2.2.2 A dg
  refine le_of_forall_pos_le_add fun ε p => ((Λ κ).val_cls _ h.adm).le ((to_of_tendsto (s := sc fit κ) ((W.L.U ι).tendsto_val u)).add (to_const _ ε))
    ((to_h χ).mul₀ 4) ?_
  filter_upwards [h, χ.ok, χ.tor ε p, h_ge χ] with j k o t g
  have n := ι.pos j
  refine (ev_len T H (FL _) (S.places j) (S.all j) o.1 (admissible_reduction_of_word k.1) (stable W _) (fun f => e_le (k.2 _ ?_)) (r_pos j).le fun q =>
    ⟨(o.2.2.2 q).2.1, (le_div_iff₀ n).2 (t q), (o.2.2.2 q).2.2⟩).trans ?_
  · exact Algebra.adjoin_mono (by simp) (Polynomial.aeval_mem_adjoin_singleton _ _)
  have l := sub_length_le_card A.mass (W.L.e (u j))
  have l0 := sub_length_nonneg (W.L.e (u j))
  have h1 := (one_le_pow₀ (n := 2) (b.ge j)).trans g
  have v := RkLat.val_le_mass (u j)
  have q : (0 : ℝ) < card (S.P j × Bool) := Nat.cast_pos.2 card_pos
  have e : S.r j * card (κ.ι j) / card (ι.ι j) * lg (W.L.e (u j)) = S.r j * card (κ.ι j × S.P j × Bool) * AbcFoundations.val (u j) := by
    rw [W.L.val_e]; erw [card_eq (S := S)]
    simp only [card_prod (κ.ι j), card_prod (ι.ι j)]; push_cast; field_simp
  rw [mass_T W] at v
  have z := mul_le_mul_of_nonneg_left v (mul_pos p ((sc fit κ).rw_pos j)).le
  rw [add_assoc, add_mul, mul_assoc, mul_div_assoc, mul_assoc, e]
  change _ ≤ S.r j * card (κ.ι j × S.P j × Bool) * _ + ε * (S.r j * card (κ.ι j × S.P j × Bool)) + _
  change ε * (S.r j * card (κ.ι j × S.P j × Bool)) * _ ≤ ε * (S.r j * card (κ.ι j × S.P j × Bool)) * _ at z
  nlinarith [mul_le_mul (show χ.h j + 3 ≤ 4 * χ.h j by linarith) l l0 (by linarith)]
end TruncationEvaluationBound

end JetModuleSystems
