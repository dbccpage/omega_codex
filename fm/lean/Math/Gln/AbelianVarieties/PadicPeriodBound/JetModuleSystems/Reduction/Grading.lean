import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConesExist

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP Classical PeriodBoundGradedLattices.Gr PeriodBoundConeSystems.GB
namespace ReductionNearSupport
theorem join₃ {N N' : Type} {L : Type 1} [RkLat N] [RkLat N'] [RkLat L] {K : Sublattice N} {K' : Sublattice N'} (f f' : LengthPreservingMonotoneMap N L) (g g' : LengthPreservingMonotoneMap N' L)
    (h : ∀ a ∈ K, ∀ c ∈ K', val (f.f a ⊔ g.f c) ≤ val (f'.f a ⊔ g'.f c)) {x y} (hx : x ∈ St K) (hy : y ∈ St K') :
    dist (f.fil x) (g.fil y) ≤ dist (f'.fil x) (g'.fil y) :=
  PeriodBoundGradedLattices.joinProperty_holds _ _ _ _ rfl (fun _ => (f.hv _).trans (f'.hv _).symm) (fun _ => (g.hv _).trans (g'.hv _).symm) fun a c =>
    PeriodBoundGradedLattices.Ov.cl_join f f' _ _ (fun x hx => by
      rw [sup_comm, sup_comm (f'.f x)]
      exact PeriodBoundGradedLattices.Ov.cl_join g g' _ _ (fun y hy => by rw [sup_comm, sup_comm (g'.f y)]; exact h x hx y hy) (hy c)) (hx a)
section
variable {A : Arith} {dg : Degree A} {C : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem cuts_two {E : ℕ → ι → Prop} {E' : ℕ → κ → Prop} : ∀ k (S : A.M.Sub ι) (Z : A.M.Sub κ),
    cuts (fun i => Sum.elim (E i) (E' i)) k (S.oplus Z : A.M.Sub (ι ⊕ κ)) = (cuts E k S).oplus (cuts E' k Z)
  | 0, _, _ => rfl
  | k + 1, S, Z => by rw [cuts, cut_oplus, cuts_two k, cuts, cuts]
theorem len_cuts' {E : ℕ → ι → Prop} {S : A.M.Sub ι} (T : TauLaws dg) (H : HtLaws dg C) {Q : Form ι} (hQ : Q.PosDef) {E' : ℕ → κ → Prop}
    {M : ℕ → Matrix κ ι ℝ} (q : ∀ i x, Q (pv (E i) x) ≤ Q x) (m₁ : ∀ i x, M i *ᵥ pv (E i) x = pv (E' i) (M (i + 1) *ᵥ x))
    (m₂ : ∀ i x, pv (E i) x = 0 → M i *ᵥ x = M (i + 1) *ᵥ x) {μ : Type} [Fintype μ] {Z : A.M.Sub μ} {Q' : Form μ} {N : Matrix κ μ ℝ}
    {E'' : ℕ → μ → Prop} (hZ : A.Word Z) (hQ' : Q'.PosDef) (q' : ∀ i x, Q' (pv (E'' i) x) ≤ Q' x) (m₃ : ∀ i x, N *ᵥ pv (E'' i) x = pv (E' i) (N *ᵥ x))
    (hS : A.Word S) (k : ℕ) (r : ℝ) {h : ℝ} (h0 : 0 ≤ h)
    (b : ∀ x, euc κ (M k *ᵥ x) ≤ Real.exp (2 * h) * Q x) :
    ((ob Q (M 0) (cuts E k S)).add ⟨μ, cuts E'' k Z, Q', N⟩).len dg r ≤ ((ob Q (M k) S).add ⟨μ, Z, Q', N⟩).len dg r +
      (HeightForForm dg S Q - HeightForForm dg (cuts E k S) Q + (HeightForForm dg Z Q' - HeightForForm dg (cuts E'' k Z) Q')) + (h + 1) * card ι + (4 * k + 2) * (C * mu (2 * card (ι ⊕ μ))) := by
  have C0 : 0 ≤ C := zero_le_one.trans H.one_le
  have p₀ : ∀ i, (Q + normSqForm (M i)).PosDef := fun i => posDef_add hQ fun _ => euclideanForm_nonneg _
  have p₁ : ∀ i, (orthogonalSumForm (Q + normSqForm (M i)) Q').PosDef := fun i => posDef_orthogonalSumForm (p₀ i) hQ'
  let F : ℕ → Form (ι ⊕ μ) := fun i => (2 : ℝ) • orthogonalSumForm (Q + normSqForm (M i)) Q' + Real.exp (2 * r) • normSqForm (fromCols (M i) N)
  have Fa : ∀ i x, F i x = 2 * (Q (fun a => x (.inl a)) + euc κ (M i *ᵥ fun a => x (.inl a)) + Q' fun a => x (.inr a)) +
      Real.exp (2 * r) * euc κ ((M i *ᵥ fun a => x (.inl a)) + N *ᵥ fun a => x (.inr a)) := fun i x => by
    simp [F, fromCols_mulVec, Function.comp_def]
  have key := ht_cuts (E := fun i => Sum.elim (E i) (E'' i)) (Q := F) T H
    (fun i => posDef_add ((p₁ i).smul two_pos) fun _ => mul_nonneg (Real.exp_pos _).le (euclideanForm_nonneg _)) (fun i x => by
      rw [Fa, Fa]
      change 2 * (Q (pv (E i) fun a => x (.inl a)) + euc κ (M i *ᵥ pv (E i) fun a => x (.inl a)) +
        Q' (pv (E'' i) fun a => x (.inr a))) + _ * euc κ ((M i *ᵥ pv (E i) fun a => x (.inl a)) + N *ᵥ pv (E'' i) fun a => x (.inr a)) ≤ _
      rw [m₁, m₃, show ∀ u v : κ → ℝ, pv (E' i) u + pv (E' i) v = pv (E' i) (u + v) from fun u v => funext fun a => by
        simp only [pv, Pi.add_apply]; split_ifs <;> simp]
      gcongr
      exacts [q _ _, euclideanForm_coordProj_le _ _, q' _ _, euclideanForm_coordProj_le _ _])
    (fun i x e => by rw [Fa, Fa, m₂ i _ (funext fun a => congrFun e (.inl a))]) k _ (Word.oplus hS hZ)
  rw [cuts_two] at key
  have w' := cuts_word (E := E'') k hZ
  have w := cuts_word (E := E) k hS
  have two : (2 : ℝ) = Real.exp (2 * (Real.log 2 / 2)) := by rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log two_pos]
  have s₁ := H.scale _ _ (Real.log 2 / 2) (Word.oplus hS hZ) (p₁ k)
  have s₂ := H.scale _ _ (Real.log 2 / 2) (Word.oplus w w') (p₁ 0)
  rw [← two, length_oplus] at s₁ s₂
  rw [length_cuts, length_cuts] at s₂
  have o₁ := (abs_le.1 (H.osum _ _ _ _ hS hZ (p₀ k) hQ')).2
  have o₂ := (abs_le.1 (H.osum _ _ _ _ w w' (p₀ 0) hQ')).1
  have n₁ := H.mono S _ Q (h + 1) hS (p₀ k) hQ fun x => by
    have := b x
    have a := hQ.nonneg x
    have c := mul_le_mul_of_nonneg_right (Real.one_le_exp (by linarith : 0 ≤ 2 * h)) a
    rw [mul_add, Real.exp_add, mul_right_comm]
    change Q x + euc κ (M k *ᵥ x) ≤ _
    nlinarith [four_le_exp]
  have n₂ := H.mono _ Q _ 0 w hQ (p₀ 0) fun x => by simpa using euclideanForm_nonneg _
  have l := mul_le_mul_of_nonneg_left (length_le_card₃ S) (by linarith : 0 ≤ h + 1)
  have c := mul_le_mul_of_nonneg_left (mu_mono (show card ι + card μ ≤ 2 * card (ι ⊕ μ) by rw [card_sum]; omega)) C0
  change HeightForForm dg _ (F 0) - HeightForForm dg ((cuts E k S).oplus (cuts E'' k Z) : A.M.Sub (ι ⊕ μ)) ((2 : ℝ) • orthogonalSumForm (Q + normSqForm (M 0)) Q') ≤
    HeightForForm dg _ (F k) - HeightForForm dg (S.oplus Z : A.M.Sub (ι ⊕ μ)) ((2 : ℝ) • orthogonalSumForm (Q + normSqForm (M k)) Q') + _ + _ + _
  change HeightForForm dg ((cuts E k S).oplus (cuts E'' k Z) : A.M.Sub (ι ⊕ μ)) _ - _ ≤ HeightForForm dg (S.oplus Z : A.M.Sub (ι ⊕ μ)) _ - _ + _ + _ + _
  linarith
theorem gr_cuts {d : ι → ℕ} {k : ℕ} (h : ∀ a, d a < 2 ^ k) (S : A.M.Sub ι) :
    grS (W := A.toLeveledPartitionPartyModel) d 1 S = cuts (fun i a => d a / 2 ^ i % 2 = 0) k S := by
  refine ValLat.eq_of_le_of_val_le ?_ ((length_cuts _).trans (length_gradedSubobject fun _ _ _ => rfl).symm).le
  refine iSup_le fun a => (A.act.one _ _).le.trans fun y hy => ?_
  obtain ⟨x, hx, l, e⟩ := mem_gradedPiece.1 hy
  refine Set.mem_of_eq_of_mem (funext fun p => ?_)
    (le_cuts d (d a) _ S x hx l fun p k => (k ((Nat.div_eq_of_lt (h _)).trans (Nat.div_eq_of_lt (h _)).symm)).elim)
  rw [e, pv]; congr
theorem up_diag' [DecidableEq ι] {d : ι → ℕ} {d' : κ → ℕ} {t t₀ : Matrix κ ι ℂ} {h} (k : Tri d' d t t₀) (u : Up 0 h t) : Up 0 h t₀ := Ga.rel_all fun v => by
  let D := Finset.univ.image (Sum.elim d d')
  have s : ∀ {ι : Type} [Fintype ι] (d : ι → ℕ), (∀ a, d a ∈ D) → ∀ y : ι → ℂ, MumfordTateTateForms.N.n2 y = ∑ c ∈ D, MumfordTateTateForms.N.n2 (pv (d · = c) y) := fun d m y => by
    simp only [MumfordTateTateForms.N.n2]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => by
      rw [Finset.sum_eq_single (d a) (fun c _ n => by simp [pv, n.symm]) (fun n => (n (m a)).elim)]; simp [pv]
  rw [one_mulVec, s d' fun a => Finset.mem_image.2 ⟨.inr a, Finset.mem_univ _, rfl⟩,
    s d (fun a => Finset.mem_image.2 ⟨.inl a, Finset.mem_univ _, rfl⟩) v, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => le_trans (Finset.sum_le_sum fun a _ => ?_) ((Ga.all_rel u _).trans_eq (by rw [one_mulVec]))
  by_cases e : d' a = c
  · refine le_of_eq (congrArg (‖·‖ ^ 2) ((if_pos e).trans (Finset.sum_congr rfl fun x _ => ?_)))
    subst e
    simp [(k a x).2, pv, eq_comm]
  · simp [pv, e]

end
open Sight Scale
variable {A : Arith} {dg : Degree A} {b : Base} {F : Fld} {W : BoundedHeightWordSystem dg b F} {W₀ : BoundedHeightWordSystem dg b PeriodBoundConeSystems.Rat} {S : Sight b F} (V : LV W W₀ S)
  {ι κ : ExponentialSizeIndexSets b} {d : ∀ j, ι.ι j → ℕ} {d' : ∀ j, κ.ι j → ℕ}
theorem bd_diag {θ θ₀ : S.Mat κ ι} (bθ : Sight.Bd θ) (tri : ∀ᶠ j in (b.U : Filter ℕ), ∀ p, Tri (d' j) (d j) (θ j p) (θ₀ j p)) : Sight.Bd θ₀ :=
  bθ.imp fun _ k => (k.and tri).mono fun _ k p => up_diag' (k.2 p) (k.1 p)
def bl' {ι κ P : Type} (d : ι → ℕ) (d' : κ → ℕ) (θ : P → Matrix κ ι ℂ) (i : ℕ) (p : P) : Matrix κ ι ℂ :=
  fun a b => if d' a / 2 ^ i = d b / 2 ^ i then θ p a b else 0
theorem realMatrix_block_succ_entries {ι κ P : Type} {d : ι → ℕ} {d' : κ → ℕ} {θ θ₀ : P → Matrix κ ι ℂ} (tri : ∀ p, Tri d' d (θ p) (θ₀ p)) (i a b) :
    ((if PeriodBoundGradedLattices.Gr.ev d _ i b then realMatrixOfComplexFamily (bl' d d' θ i) a b else 0) = if PeriodBoundGradedLattices.Gr.ev d' _ i a then realMatrixOfComplexFamily (bl' d d' θ (i + 1)) a b else 0) ∧
      (¬PeriodBoundGradedLattices.Gr.ev d _ i b → realMatrixOfComplexFamily (bl' d d' θ i) a b = realMatrixOfComplexFamily (bl' d d' θ (i + 1)) a b) := by
  have e : ∀ i, realMatrixOfComplexFamily (bl' d d' θ i) a b = if d' a.1 / 2 ^ i = d b.1 / 2 ^ i then realMatrixOfComplexFamily θ a b else 0 := fun i => by
    split_ifs with c <;> simp [realMatrixOfComplexFamily, bl', c, realOrImaginaryPart]
  rw [e, e]
  unfold PeriodBoundGradedLattices.Gr.ev
  rcases lt_or_ge (d' a.1) (d b.1) with l | l
  · simp [realMatrixOfComplexFamily, realOrImaginaryPart, (tri _ _ _).1 l]
  have := Nat.div_le_div_right (c := 2 ^ i) l
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  refine ⟨?_, fun _ => ?_⟩ <;> split_ifs <;> first | rfl | omega
theorem grade_i {ι κ P L : Type} [Fintype ι] [Fintype κ] [Fintype P] [Field L] [NumberField L] {C h : ℝ} (Ta : TauLaws dg) (H : HtLaws dg C)
    {σ : P → L →+* ℂ} (pl : Places σ) {d : ι → ℕ} {d' : κ → ℕ} {θ θ₀ : P → Matrix κ ι ℂ} (tri : ∀ p, Tri d' d (θ p) (θ₀ p)) (h0 : 0 ≤ h)
    (bt : HeightLimitLattices.Bd h (realMatrixOfComplexFamily θ)) {k : ℕ} (hk : ∀ a, d a < 2 ^ k) (hk' : ∀ a, d' a < 2 ^ k) {x : A.M.Sub (ι × B L)} {y : A.M.Sub (κ × B L)} (w : A.Word x) (w' : A.Word y) (r) :
    (((redL σ (grS (W := A.toLeveledPartitionPartyModel) (fun p => d p.1) 1 x)).map (realMatrixOfComplexFamily θ₀)).add (redL σ (grS (W := A.toLeveledPartitionPartyModel) (fun p => d' p.1) 1 y))).len dg r ≤
      (((redL σ x).map (realMatrixOfComplexFamily θ)).add (redL σ y)).len dg r +
      ((HeightForForm dg x (EmbeddingNormSqForm L ι) - HeightForForm dg (grS (W := A.toLeveledPartitionPartyModel) (fun p => d p.1) 1 x) (EmbeddingNormSqForm L ι) +
      (HeightForForm dg y (EmbeddingNormSqForm L κ) - HeightForForm dg (grS (W := A.toLeveledPartitionPartyModel) (fun p => d' p.1) 1 y) (EmbeddingNormSqForm L κ))) + ((h + 1) * card (ι × B L) +
        (4 * k + 2) * (C * mu (2 * card (ι × B L ⊕ κ × B L))))) := by
  have e₀ : bl' d d' θ 0 = θ₀ := by
    ext p a b; simp [bl', (tri p a b).2]
  have e₁ : bl' d d' θ k = θ := by
    ext p a b; simp [bl', Nat.div_eq_of_lt (hk _), Nat.div_eq_of_lt (hk' _)]
  have ky := len_cuts' (E := PeriodBoundGradedLattices.Gr.ev d _) (E' := PeriodBoundGradedLattices.Gr.ev d' _) (M := fun i => realMatrixOfComplexFamily (bl' d d' θ i) * embM σ ι) Ta H embeddingForm_posDef numberFieldForm_coordProj_le
    (fun i x => by rw [← mulVec_mulVec, ← mulVec_mulVec, embeddingMatrix_mulVec_coordProj]; exact mulVec_coordProj (fun a b => (realMatrix_block_succ_entries tri i a b).1) _)
    (fun i x e => by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      exact mul_off (E := PeriodBoundGradedLattices.Gr.ev d _ i) (fun a b => (realMatrix_block_succ_entries tri i a b).2) (by rw [← embeddingMatrix_mulVec_coordProj, e, mulVec_zero]))
    w' embeddingForm_posDef numberFieldForm_coordProj_le (embeddingMatrix_mulVec_coordProj σ) w k r h0 fun v => by
      rw [e₁, ← mulVec_mulVec]
      refine (bt _).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      exact (le_mul_of_one_le_left (euclideanForm_nonneg _) one_le_two).trans ((chartLaws L).le _ _ pl v)
  simp only [e₀, e₁] at ky
  have o : ∀ (t : Matrix (κ × P × Bool) _ ℝ) (S : A.M.Sub _), (redL σ S).map t = ob (EmbeddingNormSqForm L ι) (t * embM σ ι) S := fun _ _ => rfl
  rw [o, o, gr_cuts (fun _ => hk _) x, gr_cuts (fun _ => hk' _) y, redL, redL]
  unfold PeriodBoundGradedLattices.Gr.ev at ky
  linarith
theorem grade_j {ι κ P L : Type} [Fintype ι] [Fintype κ] [Fintype P] [Field L] [NumberField L] {C h : ℝ} (Ta : TauLaws dg) (H : HtLaws dg C)
    {σ : P → L →+* ℂ} (pl : Places σ) {d : ι → ℕ} {d' : κ → ℕ} {θ θ₀ : P → Matrix κ ι ℂ} (tri : ∀ p, Tri d' d (θ p) (θ₀ p)) (h0 : 0 ≤ h)
    (bt : HeightLimitLattices.Bd h (realMatrixOfComplexFamily θ)) {k : ℕ} (sm : card (ι ⊕ κ) ≤ 2 ^ k) {x : A.M.Sub (ι × B L)} {y : A.M.Sub (κ × B L)} (w : A.Word x) (w' : A.Word y) (r) :
    (((redL σ (grS (W := A.toLeveledPartitionPartyModel) (fun p => d p.1) 1 x)).map (realMatrixOfComplexFamily θ₀)).add (redL σ (grS (W := A.toLeveledPartitionPartyModel) (fun p => d' p.1) 1 y))).len dg r ≤
      (((redL σ x).map (realMatrixOfComplexFamily θ)).add (redL σ y)).len dg r +
      ((HeightForForm dg x (EmbeddingNormSqForm L ι) - HeightForForm dg (grS (W := A.toLeveledPartitionPartyModel) (fun p => d p.1) 1 x) (EmbeddingNormSqForm L ι) +
      (HeightForForm dg y (EmbeddingNormSqForm L κ) - HeightForForm dg (grS (W := A.toLeveledPartitionPartyModel) (fun p => d' p.1) 1 y) (EmbeddingNormSqForm L κ))) + ((h + 1) * card (ι × B L) +
        (4 * k + 2) * (C * mu (2 * card (ι × B L ⊕ κ × B L))))) := by
  obtain ⟨D, hd, od, -⟩ := cutGoal (A := A) (Sum.elim d d')
  have eq : ∀ a a', D (.inr a) = D (.inl a') ↔ d' a = d a' := fun a a' => by simp only [le_antisymm_iff, od]; rfl
  rw [← grS_congr (d := fun p : ι × B L => d p.1) (d' := fun p => D (.inl p.1)) fun _ _ => od _ _,
    ← grS_congr (d := fun p : κ × B L => d' p.1) (d' := fun p => D (.inr p.1)) fun _ _ => od _ _]
  exact grade_i (d := fun a => D (.inl a)) (d' := fun a => D (.inr a)) Ta H pl (fun p a b => ⟨fun l => (tri p a b).1 (lt_of_not_ge fun g =>
    l.not_ge ((od (.inl b) (.inr a)).2 g)), by simp only [eq, (tri p a b).2]⟩) h0 bt (fun _ => (hd _).trans_le sm) (fun _ => (hd _).trans_le sm) w w' r
theorem grade {θ θ₀ : S.Mat κ ι} (tθ : Sight.Tame θ) (tθ₀ : Sight.Tame θ₀) (bθ : Sight.Bd θ)
    (tri : ∀ᶠ j in (b.U : Filter ℕ), ∀ p, Tri (d' j) (d j) (θ j p) (θ₀ j p)) {x} (hx : x ∈ W.K S.et ι) {y} (hy : y ∈ W.K S.et κ) :
    dist (V.act θ₀ (V.red (W.L.gr d 1 x))) (V.red (W.L.gr d' 1 y)) ≤ dist (V.act θ (V.red x)) (V.red y) := by
  rw [LV.act, LV.act, dif_pos tθ, dif_pos tθ₀]
  refine join₃ ((V.ac θ₀ tθ₀).comp ((V.rd ι).comp (gU W d 1))) ((V.ac θ tθ).comp (V.rd ι)) ((V.rd κ).comp (gU W d' 1))
    (V.rd κ) ?_ hx hy
  rintro _ ⟨x, a, rfl, hx⟩ _ ⟨c, a', rfl, hy⟩
  replace hy := hy.mono fun _ => mem_K W
  obtain ⟨c₂, bu'⟩ := exists_eventually_size_bound W.small κ
  obtain ⟨a₆, e₆⟩ := V.reduction_class₂ κ c (hy.mono fun _ h => h.1)
  replace hx := hx.mono fun _ => mem_K W
  obtain ⟨-, -, K, h⟩ := head
  obtain ⟨Ta, ⟨C, H, Fl⟩, -⟩ := h A dg
  have C0 : 0 ≤ C := zero_le_one.trans H.one_le
  have M := morLaws formLaws A
  obtain ⟨c₁, bu⟩ := exists_eventually_size_bound W.small ι
  obtain ⟨a₁, e₁⟩ := graded_class_eq V (fib_one (d := d)) (hx.mono fun _ h => h.1)
  obtain ⟨a₂, e₂⟩ := V.reduction_class₂ ι x (hx.mono fun _ h => h.1)
  obtain ⟨a₃, e₃⟩ := graded_class_eq V (fib_one (d := d')) (hy.mono fun _ h => h.1)
  obtain ⟨a₄, e₄⟩ := V.ac_cls θ₀ θ₀ tθ₀ (bd_diag bθ tri) (.of_eq (.of_forall fun _ _ => rfl)) _ a₁
  obtain ⟨a₅, e₅⟩ := V.ac_cls θ θ tθ bθ (.of_eq (.of_forall fun _ _ => rfl)) _ a₂
  change val ((V.ac θ₀ tθ₀).f ((V.rd ι).f ((gU W d 1).f _)) ⊔ (V.rd κ).f ((gU W d' 1).f _)) ≤
    val ((V.ac θ tθ).f ((V.rd ι).f _) ⊔ (V.rd κ).f _)
  rw [e₁, e₂, e₃, e₄, e₅, e₆, ← (V.Λ κ).cls_add _ _ a₄ a₃, ← (V.Λ κ).cls_add _ _ a₅ a₆]
  obtain ⟨Ct, Ct0, bt⟩ := Ga.bd_real bθ
  refine ((V.Λ κ).val_cls _ (a₄.add M a₃)).le ((V.Λ κ).val_cls _ (a₅.add M a₆))
    (NormalizedTendsto.add₀ ((deep V κ).mul₀ (a' + C * (2 * c₂))) (NormalizedTendsto.mul₀ a₅.sm |a + C * (2 * c₁) + 3 * ((8 * c₁ + 6) * (C * (64 * c₁))) + Ct + 1|)) ?_
  filter_upwards [hx, bu, bt, tri, (Ga.cmp_iff.2 tθ.1).le, hy, bu'] with j ⟨w, l⟩ q bt tri sm ⟨w', l'⟩ q'
  replace sm : card (κ.ι j) ≤ 2 * card (ι.ι j) := by exact_mod_cast sm
  have et := S.one_le_placeWeight j
  have m := marg q (S.bud j) C0 (n := card (ι.ι j × B (F.L j) ⊕ κ.ι j × B (F.L j))) (by
    rw [card_sum, card_prod, card_prod]; nlinarith [Nat.mul_le_mul_right (card (B (F.L j))) sm])
  have lo := q.lower C0 (Fl _) _ (gr_word (fun p => d j p.1) 1 w)
  have c0 : 0 ≤ c₁ := nonneg_of_mul_nonneg_left q.cH (one_pos.trans_le q.one)
  have hh : C * (2 * c₁ * (b.H₀ j * card (ι.ι j × B (F.L j)))) ≤ C * (2 * c₁ * (S.et j * card (ι.ι j × B (F.L j)))) := by
    gcongr; exact (S.et_ge j).1
  have lo' := q'.lower C0 (Fl _) _ (gr_word (fun p => d' j p.1) 1 w')
  have c0' : 0 ≤ c₂ := nonneg_of_mul_nonneg_left q'.cH (one_pos.trans_le q'.one)
  have hh' : C * (2 * c₂ * (b.H₀ j * card (κ.ι j × B (F.L j)))) ≤ C * (2 * c₂ * (S.et j * card (κ.ι j × B (F.L j)))) := by
    gcongr; exact (S.et_ge j).1
  refine le_trans (grade_j Ta H (S.places j) tri (mul_nonneg Ct0 (zero_le_one.trans et)) bt (k := Nat.log 2 (card (ι.ι j)) + 1 + 2) (by
    have := Nat.lt_pow_succ_log_self one_lt_two (card (ι.ι j))
    rw [card_sum, pow_add]; omega) w w' _)
    (add_le_add le_rfl (le_trans ?_ (add_le_add le_rfl (mul_le_mul (le_abs_self _) (le_add_of_nonneg_right (mu_nonneg _)) (mul_nonneg (zero_le_one.trans et) (Nat.cast_nonneg _)) (abs_nonneg _)))))
  have n1 := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (card (ι.ι j × B (F.L j)))) et
  have n2 := mul_nonneg C0 (mu_nonneg (2 * card (ι.ι j × B (F.L j) ⊕ κ.ι j × B (F.L j))))
  have n3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.log 2 (card (ι.ι j)))) n2
  change _ ≤ _ + _ * (S.et j * card (ι.ι j × B (F.L j)))
  push_cast at m ⊢
  linarith

end ReductionNearSupport

end JetModuleSystems
