import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Truncation.EvaluationBound

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP PeriodBoundConeSystems.Ga Ct Scale Sight
namespace TruncationEvaluationBound
variable {A : Arith} {dg : Degree A} {b : Base} {F : Fld} {W : BoundedHeightWordSystem dg b F} {W₀ : BoundedHeightWordSystem dg b PeriodBoundConeSystems.Rat} {S : Sight b F} {ι₀ ι κ : ExponentialSizeIndexSets b}
  {fit : (lo S).Fit} (Λ : ∀ ι, Lim dg (amb fit ι)) {χ : Chart S κ ι} {u u' : ∀ j, W.L.T ι j}
theorem le_evaluation_operator (h : EvaluationBoundCondition χ u) {w : ∀ j, W.L.T ι₀ j} {θ : Mat F.L ι ι₀} {t : S.Mat κ ι₀} {X} (x : Adm (k := amb fit κ) X)
    (bd : Sight.Bd (S := S) fun j p => (θ j).map (S.σ j p)) (C : ℝ) (k : ∀ᶠ j in (b.U : Filter ℕ), A.Word (W.L.e (w j)) ∧ W.L.mp (θ j) (w j) ≤ u j ∧
      Obj.Mor (S.r j) 0 (X j) ((redL (S.σ j) (W.L.e (w j))).map (realMatrixOfComplexFamily (t j))) ∧
        ∀ p, Up 0 (C * S.et j - S.r j) (χ.a j p * (θ j).map (S.σ j p) - t j p)) : (Λ κ).cls X ≤ (Λ κ).cls (EvaluationObjectSequence χ u) := by
  obtain ⟨C', bd⟩ := bd
  have M := morLaws formLaws A
  refine big_le (Λ κ) ((lt_et (C := 2 * (|C| + |C'|)) (by positivity) κ).add (c := 8) (by norm_num)) x h.adm ?_
  filter_upwards [k, bd, h, χ.ok, x.1] with j k bd h o ok
  have e := (et_pos (S := S) j).le
  have a := mul_le_mul_of_nonneg_right (le_abs_self C) e
  have a' := mul_le_mul_of_nonneg_right (le_abs_self C') e
  have p := mul_nonneg (abs_nonneg C) e
  have p' := mul_nonneg (abs_nonneg C') e
  exact M.mono ok (le_of_eq (by ring)) (M.trans ok le_rfl (by positivity) k.2.2.1 (mor_ev dg (S.places j) (admissible_reduction_of_word k.1) (admissible_reduction_of_word h.1) (stable W _) (e_le k.2.1)
    (r_pos j).le (c := (|C| + |C'|) * S.et j) (by positivity) fun q =>
      ⟨rel_mono le_rfl (by linarith) (bd q), (o.2.2.2 q).2.2.1, rel_mono le_rfl (by linarith) (k.2.2.2 q)⟩))
theorem evaluationObject_class_mono (h : EvaluationBoundCondition χ u) (h' : EvaluationBoundCondition χ u') (l : ∀ j, u j ≤ u' j) : (Λ κ).cls (EvaluationObjectSequence χ u) ≤ (Λ κ).cls (EvaluationObjectSequence χ u') :=
  have M := morLaws formLaws A
  (Λ κ).le_of_mor _ _ h.adm h'.adm (Mor.const M h.adm le_rfl ((h.adm (fit := fit)).1.mono fun j o => M.on _ o (OrderHomClass.mono W.L.e (l j))))
theorem degree_eq_of_mem_alg_of_ne_zero {j} (o : ∀ i' i, χ.y j i' i ≠ 0 → χ.d j i' = χ.d j i) {s} (h : s ∈ χ.alg j) (i' i) (n : s i' i ≠ 0) : χ.d j i' = χ.d j i := by
  let D : Matrix _ _ (F.L j) := diagonal fun a => (χ.d j a : F.L j)
  have k : ∀ s, D * s = s * D ↔ ∀ i' i, s i' i ≠ 0 → χ.d j i' = χ.d j i := fun s => by
    simp only [← Matrix.ext_iff, D, diagonal_mul, mul_diagonal, mul_comm (s _ _), mul_eq_mul_right_iff, Nat.cast_inj, or_iff_not_imp_right]
  refine (k s).1 (Algebra.commute_of_mem_adjoin_of_forall_mem_commute h ?_) i' i n
  rintro _ (rfl | ⟨c, rfl⟩)
  exacts [(k _).2 o, commute_diagonal _ _]
theorem gr_stab {ι : Type} [Fintype ι] (d : ι → ℕ) (s : ℕ → GG Name) {t : Matrix ι ι ℚ} (q : ∀ a' a, t a' a ≠ 0 → d a' = d a) {U : A.M.Sub ι}
    (h : U.map t ≤ U) : (grS (W := A.toLeveledPartitionPartyModel) d (fun a => s (d a)) U).map t ≤ grS (W := A.toLeveledPartitionPartyModel) d (fun a => s (d a)) U :=
  (graded_map_le (fun _ _ => congrArg s) (GB.tri_self q) fun a' a z => congrArg s (q a' a z)).trans (graded_mono₂ h)
theorem gr_self {ι : Type} [Fintype ι] (d : ι → ℕ) {U : A.M.Sub ι} (h : ∀ a, U.map (pj ℚ (d · = d a)) ≤ U) :
    grS (W := A.toLeveledPartitionPartyModel) d (fun _ => 1) U = U := ValLat.eq_of_le_of_val_le (L := A.M.Sub ι)
  (iSup_le fun a => (A.act.one _ _).trans_le ((Sub.map_mono _ inf_le_left).trans (h a))) (length_gradedSubobject (ρ := fun _ => 1) fun _ _ _ => rfl).ge
variable {Λ} {V : LV W W₀ S}
def IsChartReading (em : ∀ ι, LengthPreservingMonotoneMap (V.Λ ι).W (Λ ι).W) {ι κ : ExponentialSizeIndexSets b} (χ : Chart S κ ι) (U : W.L.X ι) (y : V.Y κ) : Prop := (∀ c, val (y.step c) = val (U.step c)) ∧
  ∀ c' c, c' < c → ∃ u, EvaluationBoundCondition χ u ∧ (W.L.U ι).cls u ≤ U.step c' ∧ (em κ).f (y.step c) ≤ (Λ κ).cls (EvaluationObjectSequence χ u)
theorem chartReading_graded_twist {em : ∀ ι, LengthPreservingMonotoneMap (V.Λ ι).W (Λ ι).W} (he : ∀ ι X, Adm X → (em ι).f ((V.Λ ι).cls X) = (Λ ι).cls X) {d : ∀ j, ι₀.ι j → ℕ} {t : S.Mat κ ι₀}
    (tt : Sight.Tame t) (bt : Sight.Bd t) (kt : ∀ᶠ j in (b.U : Filter ℕ), ∀ p a' a, t j p a' a ≠ 0 → χ.e j a' = d j a) (ρ : ℕ → ℕ → GG Name) {x U}
    (h : IsChartReading em χ U (V.act t (V.red (W.S.gr d 1 x)))) :
    IsChartReading em χ (W.S.gr χ.d (fun j a => ρ j (χ.d j a)) U) (V.act t (V.red (W.S.gr d (fun j a => ρ j (d j a)) x))) := by
  have LL := fun s => ((head.2.2.2 A dg).2.2 s).2
  rw [act_eq tt] at h ⊢
  have f : ∀ {ι : ExponentialSizeIndexSets b} (d : ∀ j, ι.ι j → ℕ), Fib d fun j a => ρ j (d j a) := fun d j _ _ => congrArg (ρ j)
  have v : ∀ ρ c, val (((V.ac t tt).fil (V.red (W.S.gr d ρ x))).step c) = val (Fil.step (L := W.L.N ι₀) x c) := fun _ _ =>
    (LengthPreservingMonotoneMap.hv _ _).trans ((LengthPreservingMonotoneMap.hv _ _).trans (LengthPreservingMonotoneMap.hv _ _))
  refine ⟨fun c => (v _ c).trans ((v _ c).symm.trans ((h.1 c).trans (LengthPreservingMonotoneMap.hv _ _).symm)), fun c' c l => ?_⟩
  obtain ⟨u, s, y, z⟩ := h.2 c' c l
  have s' : EvaluationBoundCondition χ fun j => (W.L.grV ι j (χ.d j) fun a => ρ j (χ.d j a)).f (u j) := (s.and χ.ok).mono fun j k =>
    ⟨by rw [W.L.e_gr _ _ _ (f _ j)]; exact GB.gr_word _ _ k.1.1, fun t n => W.L.le_of (by
      have := gr_stab (fun p : ι.ι j × B (F.L j) => χ.d j p.1) (ρ j) (t := ratM t) (U := W.L.e (u j)) (fun a' a z => degree_eq_of_mem_alg_of_ne_zero k.2.2.1 n a'.1 a.1
        fun e => z (by simp [ratM, e])) (e_le (k.1.2 t n))
      beta_reduce
      rw [W.L.e_mp, W.L.e_gr _ _ _ (f _ j), FieldMatrixRepresentation.nf_m]
      exact this)⟩
  refine ⟨_, s', (ultraproductMap_class _ _ _ _).ge.trans (OrderHom.monotone _ y), ?_⟩
  obtain ⟨w, e, ww⟩ := GB.rep_w W (Fil.step (L := W.L.N ι₀) x c)
  have k : ∀ ρ : ℕ → ℕ → GG Name, (em κ).f (((V.ac t tt).fil (V.red (W.S.gr d (fun j a => ρ j (d j a)) x))).step c) =
      (Λ κ).cls fun j => twO (ρ j) ((redL (S.σ j) (W.L.e (w j))).map (realMatrixOfComplexFamily (t j))) fun a => d j a.1 := fun ρ => by
    obtain ⟨a₁, e₁⟩ := GB.graded_class_eq V (d := d) (ρ := fun j a => ρ j (d j a)) (fun j _ _ => congrArg (ρ j)) (.of_forall ww)
    obtain ⟨a₂, e₂⟩ := V.ac_cls t t tt bt off_refl _ a₁
    rw [e] at e₁
    exact ((congrArg _ ((congrArg _ e₁).trans e₂)).trans (he _ _ a₂))
  have a₁ := adm_lo (S := S) (fit := fit) (V.ac_cls t t tt bt off_refl _ (V.reduction_class₂ _ _ (.of_forall ww)).1).1
  have g₂ : ∀ᶠ j in (b.U : Filter ℕ), IsGradedObject (fun a => χ.e j a.1) (EvaluationObjectSequence (fit := fit) χ u j) fun a => χ.d j a.1 :=
    χ.ok.mono fun j o => (isGradedObject_reduction _ _ _).map (IsDegreeCompatibleMatrix.real fun p => (o.2.2.2 p).1)
  have v₁ := val_tw (Λ κ) a₁ s.adm ((kt.and g₂).mono fun j o => ⟨(isGradedObject_reduction _ _ (d j)).map (IsDegreeCompatibleMatrix.real o.1), o.2⟩) ρ
  have v₂ := val_tw (Λ κ) s.adm s.adm (g₂.mono fun j o => ⟨o, o⟩) ρ
  have q : (Λ κ).cls (EvaluationObjectSequence χ u) = (Λ κ).cls fun j => twO 1 (EvaluationObjectSequence (fit := fit) χ u j) fun a => χ.d j a.1 := (LL _).cls_congr _ _ _ s.adm (s.mono fun j o => by
    refine congrArg (EvaluationObjectSequence (fit := fit) χ u j).on (gr_self (fun p : ι.ι j × B (F.L j) => χ.d j p.1) fun a => le_trans (le_of_eq (congrArg (Sub.map · _) ?_))
      (e_le (o.2 _ (Algebra.subset_adjoin (.inr ⟨Pi.single (χ.d j a.1) 1, rfl⟩))))).symm
    rw [← FieldMatrixRepresentation.nf_m]
    ext ⟨i, p⟩ ⟨i', p'⟩
    by_cases z : i = i' <;> by_cases z' : χ.d j i' = χ.d j a.1 <;> simp [pj, FieldMatrixRepresentation.m, z, z', one_apply])
  rw [sup_idem, sup_idem] at v₂
  rw [k, show EvaluationObjectSequence (fit := fit) χ _ = fun j => twO (ρ j) (EvaluationObjectSequence (fit := fit) χ u j) fun a => χ.d j a.1 from funext fun j => by
    simp only [EvaluationObjectSequence, W.L.e_gr _ _ _ (f _ j)]; rfl]
  replace v₁ := v₁.trans (congrArg val (sup_eq_right.2 ((k fun _ => 1).ge.trans (z.trans q.le))))
  exact le_sup_left.trans (ValLat.eq_of_le_of_val_le le_sup_right (v₁.trans v₂.symm).le).ge
theorem evaluationStatement_holds : EvStmt := by
  intro A dg b F W m _ W₀ S V _ _ a _
  have M := morLaws formLaws A
  have LL := fun s => ((head.2.2.2 A dg).2.2 s).2
  have fit : (lo S).Fit := fit_of W.small
  have Λ := fun ι => (((head.2.2.2 A dg).2.2 _).1 (amb fit ι)).some
  choose em he using exists_em Λ V
  have es : ∀ ι x y, val (x ⊔ y) = val ((em ι).f x ⊔ (em ι).f y) := fun ι x y => by
    have r := (V.Λ ι).rep_adm
    rw [← (V.Λ ι).cls_rep x, ← (V.Λ ι).cls_rep y, he _ _ (r x), he _ _ (r y), ← (V.Λ ι).cls_add _ _ (r x) (r y),
      ← (Λ ι).cls_add _ _ (adm_lo (S := S) (r x)) (adm_lo (S := S) (r y)), ← he _ _ ((r x).add M (r y)), LengthPreservingMonotoneMap.hv]
  refine ⟨⟨IsChartReading em, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro ι₀ ι κ χ φ t u U h mn tt bd o
    rw [act_eq tt]
    refine (fun k => ⟨val_eq (mass_one LL V.Λ κ) m.ms.mass_N (fun c' c l => let ⟨_, s, x, y⟩ := k c' c l
      ((LengthPreservingMonotoneMap.hv _ _).ge.trans (ValLat.val_mono y)).trans ((s.val Λ).trans (ValLat.val_mono x))) (by rwa [LV.red, mean_fil, mean_fil]), k⟩) fun c' c l => ?_
    obtain ⟨u₀, x, y⟩ := h c' c l
    choose w u' w₁ w₂ w₃ w₄ w₅ using fun j => hull_w m (χ.alg j) (φ j) (u := u₀ j) (H := m.ms.hull _ u₀ j) (fun s k => m.ms.le_of (by
      have := m.ms.hull_le.1 (le_refl (m.ms.e (m.ms.hull (RenamingMatrixPairSets.of fun j => {t | ∃ s ∈ χ.alg j, t = s * φ j}) u₀ j))) (1, _) ⟨rfl, s, k, rfl⟩
      rwa [rnR, (m.ms.a j).one, ← m.ms.e_mp] at this)) (Nat.one_div_pos_of_nat (n := j))
    have z : ∀ ε > (0 : ℝ), ∀ᶠ j : ℕ in (b.U : Filter ℕ), 1 / ((j : ℝ) + 1) ≤ ε := fun ε p =>
      b.le (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p)
    have s : EvaluationBoundCondition χ u' := .of_forall w₅
    refine ⟨u', s, (cls_near _ fun ε p => (z ε p).mono fun j k => (w₃ j).trans k).trans y, ?_⟩
    replace x := x.trans (cls_near _ fun ε p => (z ε p).mono fun j k => (w₂ j).trans k)
    obtain ⟨a₁, e₁⟩ := V.reduction_class₂ ι₀ w (.of_forall w₁)
    obtain ⟨a₂, e₂⟩ := V.ac_cls t _ tt (bd_mul (t := χ.a) ⟨0, χ.ok.mono fun j k p => by simpa using (k.2.2.2 p).2.2.1⟩ bd) o _ a₁
    refine (((em κ).comp ((V.ac t tt).comp (V.rd ι₀))).f.monotone x).trans ?_
    change (em κ).f ((V.ac t tt).f ((V.rd ι₀).f ((W.L.U ι₀).cls w))) ≤ _
    rw [e₁, e₂, he _ _ a₂]
    exact le_evaluation_operator Λ s (adm_lo (S := S) a₂) bd 0 (a₂.1.mono fun j k => ⟨w₁ j, w₄ j, M.refl _ k, fun p => by rw [mul, sub_self]; exact rel_zero⟩)
  · intro ι κ χ U U' y y' h h'
    refine PeriodBoundGradedLattices.joinProperty_holds y y' U U' ((mass_one LL V.Λ κ).trans m.ms.mass_N.symm) h.1 h'.1 fun c e => le_sup fun c' l e' l' => ?_
    obtain ⟨u, s, x, z⟩ := h.2 c' c l
    obtain ⟨u', s', x', z'⟩ := h'.2 e' e l'
    have k : EvaluationBoundCondition χ (u ⊔ u') := (s.and s').mono fun j k => ⟨(wd W ι j).sup_mem k.1.1 k.2.1, fun t n =>
      (m.ms.mp_sup _ _ _).trans_le (sup_le_sup (k.1.2 t n) (k.2.2 t n))⟩
    refine ((es _ _ _).trans_le (ValLat.val_mono (sup_le (z.trans (evaluationObject_class_mono Λ s k fun _ => le_sup_left))
      (z'.trans (evaluationObject_class_mono Λ s' k fun _ => le_sup_right))))).trans ((k.val Λ).trans (ValLat.val_mono ?_))
    rw [SupHomClass.map_sup]; exact sup_le_sup x x'
  · intro ι κ ι' κ' χ χ' θ t C U y q tt bt bd k h
    rw [act_eq tt, Ga.op_eq W q]
    refine ⟨fun c => (LengthPreservingMonotoneMap.hv _ _).trans ((h.1 c).trans (LengthPreservingMonotoneMap.hv _ _).symm), fun c' c l => ?_⟩
    obtain ⟨u, s, x, z⟩ := h.2 c' c l
    have s' : EvaluationBoundCondition χ' fun j => W.L.mp (θ j) (u j) := (s.and k).mono fun j k => ⟨w_mp _ k.1.1, fun t n => by
      obtain ⟨t', n', e⟩ := k.2.1 t n
      rw [mp_mp, e, ← mp_mp]; exact OrderHom.monotone _ (k.1.2 _ n')⟩
    refine ⟨_, s', (W.L.op_cls _ q _).ge.trans ((W.L.opV θ q).f.monotone x), ?_⟩
    obtain ⟨e, -, e₁⟩ := Ct.exists_ac Λ tt
    have r := (V.Λ κ).rep_adm (y.step c)
    obtain ⟨a₂, e₂⟩ := V.ac_cls t t tt bt off_refl _ r
    rw [← (V.Λ κ).cls_rep (y.step c), he _ _ r] at z
    rw [LengthPreservingMonotoneMap.fil_step, ← (V.Λ κ).cls_rep (y.step c), e₂, he _ _ a₂, ← e₁ t off_refl _ (adm_lo (S := S) r)]
    refine (e.f.monotone z).trans ((e₁ t off_refl _ s.adm).trans_le (le_evaluation_operator Λ s' (w := u) (t := mul t χ.a) (adm_map (S := lo S) (Ga.tame_iff.1 tt).1 s.adm t) bd C ?_))
    filter_upwards [s, k, χ.ok] with j s k o
    refine ⟨s.1, le_rfl, ?_, k.2⟩
    rw [show realMatrixOfComplexFamily (mul t χ.a j) = _ from (chartLaws ℚ).real_mul _ _]
    exact ((mapLaws formLaws A).mul _ _ (admissible_reduction_of_word s.1) le_rfl ((chartLaws ℚ).real_bd _ _ fun p v =>
      (all_rel (o.2.2.2 p).2.2.1 v).trans_eq (by rw [one_mulVec]; rfl))).1
  · intro ι κ χ g U y h
    refine ⟨fun c => (LengthPreservingMonotoneMap.hv _ _).trans ((h.1 c).trans (LengthPreservingMonotoneMap.hv _ _).symm), fun c' c l => ?_⟩
    obtain ⟨u, s, x, z⟩ := h.2 c' c l
    refine ⟨fun j => (W.L.rnV ι j (g j)).f (u j), s.mono fun j k => ⟨by rw [W.L.e_rn]; exact Arith.word_act _ k.1, fun t n => W.L.le_of ?_⟩,
      (ultraproductMap_class _ _ _ _).ge.trans (OrderHom.monotone _ x), ?_⟩
    · rw [W.L.e_mp, W.L.e_rn, ← Hom.app_map, ← W.L.e_mp]; exact Hom.mono _ (OrderHomClass.mono _ (k.2 t n))
    obtain ⟨e, -, -, e₁⟩ := (LL _).ren (Λ κ) g
    have r := (V.Λ κ).rep_adm (y.step c)
    rw [← (V.Λ κ).cls_rep (y.step c), he _ _ r] at z
    rw [LV.renameLocal, LengthPreservingMonotoneMap.fil_step, ← (V.Λ κ).cls_rep (y.step c), V.renameMap_class _ _ _ r,
      he _ _ (r.admissible_relabel g), ← e₁ _ (adm_lo (S := S) r)]
    refine (e.monotone z).trans ((e₁ _ s.adm).trans (congrArg _ (funext fun j => ?_))).le
    simp only [EvaluationObjectSequence, W.L.e_rn]; rfl
  · exact fun χ d t ρ x U k h => chartReading_graded_twist he k.1 k.2.1 k.2.2 ρ h
end TruncationEvaluationBound

end JetModuleSystems
