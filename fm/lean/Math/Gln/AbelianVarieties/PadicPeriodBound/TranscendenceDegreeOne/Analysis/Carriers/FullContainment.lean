import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.RowLemmas
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.FramesAndShears
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.FrameInvariants

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetTheory (NameSampleSpace Ren coord variableMap₂ Loc Indep FunOf pair finsetBoxSum)
open JetModuleSystems MumfordTateTateForms.LG Classical Cx Function
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
open JetTheory.FiniteVariables
variable {v : Win c.F} {σ σ' σ₁ σ₂ τ : Type} [Fintype σ] [Fintype σ'] [Fintype σ₁] [Fintype σ₂] [Fintype τ] {Γ Δ : ℕ → Type} {Y : Vr Γ} {Y' : Vr Δ} {N N' m M R R' D s μ : ℕ → ℕ}
  {ν ν' : σ → ℕ → ℕ} {ρ : ∀ j, σ → c.LevelRowIndex j} {B : σ → Prop} {h h' : c.IntegralMapPair} {p : σ → LetterRow g δ × ℕ} {X X' : Set ℕ} {f f' : ℕ → ℕ} {b i a x x' : ℕ} {y y' : Lt}
abbrev p1 (g δ i a x : ℕ) (α : ShapedRows g δ i a) : LetterRow g δ × ℕ := (α.1, x)
abbrev pT (g δ i a : ℕ) (cp : τ → ℕ) (q : τ × ShapedRows g δ i a) : LetterRow g δ × ℕ := (q.2.1, cp q.1)
abbrev k1 (v : Win c.F) (N μ : ℕ → ℕ) (i a x : ℕ) (B : Prop) := kw v N (fun _ => μ) (p1 g δ i a x) fun _ => B
theorem p1_inj : Injective (p1 g δ i a x) := fun _ _ e => Subtype.ext (congrArg Prod.fst e)
theorem pT_inj {cp : τ → ℕ} (q : Injective cp) : Injective (pT g δ i a cp) := fun _ _ e => Prod.ext (q (congrArg Prod.snd e)) (Subtype.ext (congrArg Prod.fst e))
theorem sum_elim_injective_of_ne {p' : σ' → LetterRow g δ × ℕ} (q : Injective p) (q' : Injective p') (o : ∀ α β, (p α).2 ≠ (p' β).2) : Injective (Sum.elim p p') :=
  q.sumElim q' fun α β e => o α β (congrArg Prod.snd e)
theorem lr : (Sum.elim Sum.inl Sum.inr : σ ⊕ σ' → σ ⊕ σ').Bijective := by rw [Sum.elim_inl_inr]; exact bijective_id
theorem rl : (Sum.elim Sum.inr Sum.inl : σ' ⊕ σ → σ ⊕ σ').Bijective := (Equiv.sumComm σ' σ).bijective
theorem arrowMatrix_mul_arrowMatrix_eq_zero {J} [NeZero J] {z z' t t'} (l₁ : y.c < J) (l₂ : z'.c < J) (o : z'.c ≠ y.c) : (arr y y' t * arr z z' t' : RowCopyMatrix g δ J) = 0 :=
  mul_nil fun _ _ _ n => if_neg fun q => o (((of_iff l₂ _).1 q.2.2.1).symm.trans ((of_iff l₁ _).1 (arrowMatrix_support n).2.2.2))
theorem arrow_row_eq_zero_of_ne {J} [NeZero J] {t} {q : LetterRow g δ × ℕ} (l₁ : q.2 < J) (l₂ : y'.c < J) (o : q.2 ≠ y'.c) : (arr y y' t : RowCopyMatrix g δ J) (at' J q) = 0 :=
  funext fun _ => if_neg fun e => o ((at_val l₁).symm.trans ((of_iff l₂ _).1 e.2.2.1))
theorem nilpotentShift_mul_self_eq_zero_and_abs_lt {z z' : TT g → Lt} {U} (o : ∀ t t', (z' t).c ≠ (z t').c) (q : Sml c m) : ∀ᶠ j in c.UU, nS c z z' U m j * nS c z z' U m j = 0 ∧ ∀ x y, |nS c z z' U m j x y| < c.LP 1 j := by
  obtain ⟨C, a⟩ := mu_bd U
  obtain ⟨C', a'⟩ := exists_abs_arrowMatrix_le_mul δ Φ.E
  filter_upwards [q (card (TT g) * (C' * C)), big c fun t => (z t).c, big c fun t => (z' t).c] with j q l₁ l₂
  simp only [nS, nil_one, Finset.sum_mul_sum, Matrix.sum_apply]
  refine ⟨Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun t' _ => arrowMatrix_mul_arrowMatrix_eq_zero (l₁ t) (l₂ t') (o t' t), fun x y => ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_card_nsmul _ _ _ fun t _ => a' _ _ _ _ _ (a m t j · q.1) x y)).trans_lt (lt_of_eq_of_lt ?_ (Nat.cast_lt.2 q.2))⟩
  rw [nsmul_eq_mul, Finset.card_univ]; push_cast; ring
theorem cell_comparison_of_powerInCellRange {p' : σ' → LetterRow g δ × ℕ} {ν' : σ' → ℕ → ℕ} (d : IsPowerInCellRange (c := c) N) (i : Injective p) (i' : Injective p') (L : FrameInvariantSequenceCondition c R m) (C : ℝ) (q : ∀ᶠ j in c.UU, (∀ α, ν α j ∣ N j) ∧ (∀ α, ν' α j ∣ N j) ∧
    ∑ α, Real.log (N j / ν α j) = ∑ α, Real.log (N j / ν' α j) + C * Real.log (R j / m j)) : nrm (pp v (ce N ν (ra c p) 1)) ^ 2 = nrm (pp v (ce N ν' (ra c p') 1)) ^ 2 :=
  tendsto_nhds_unique (cell_limit_of_powerInCellRange d (inj i) (q.mono fun _ q => q.1)) (by
    simpa using ((cell_limit_of_powerInCellRange (v := v) d (inj i') (q.mono fun _ q => q.2.1)).add (L.const_mul C)).congr' (q.mono fun _ q => by simp only [q.2.2]; ring))
theorem toUnit_eq_self_or_eq_one {S : Type} [Monoid S] (a : S) : (PeriodBoundGradedLattices.unitOrOne₂ a : S) = a ∨ (PeriodBoundGradedLattices.unitOrOne₂ a : S) = 1 := (_root_.em (IsUnit a)).imp coe_toUnit_of_isUnit fun n => by rw [PeriodBoundGradedLattices.unitOrOne₂, dif_neg n]; rfl
theorem tens_unit {S C : Type} [CommRing S] {J} [NeZero J] (t : (Mx g S)ˣ × Sˣ) : IsUnit (tens t.1.1 t.2.1 : Aff (LtJ g δ J) C S) :=
  ⟨⟨tens t.1.1 t.2.1, tens t.1⁻¹.1 t.2⁻¹.1, by rw [← tens_mul]; simpa using tens_one, by rw [← tens_mul]; simpa using tens_one⟩, rfl⟩
variable (H : c.Regs) (I : c.WindowInRange v)
include H I
theorem atomPoint_eq_of_forall (i : Inj ρ) (q : ∀ α, B α) : xm v N ρ B 1 = xa v (c.sg ρ) fun j α ω => -(tf N ρ 1 j α ω : ℤ) := by
  have := (xa_join H I (small_rows_atomShift (N := N) (B := B) (h' := 1) sl_one i) (i₁ := fun α => ⟨α, q α⟩) (i₂ := Empty.elim)
    ⟨by rintro (x | ⟨⟨⟩⟩) (y | ⟨⟨⟩⟩) e; exact congrArg Sum.inl (congrArg Subtype.val e), fun α => ⟨.inl α.1, rfl⟩⟩ rfl (xa_nil H I).symm).1
  rw [xm, this, box_zero]
  simp only [rw', ng, Pi.one_apply, one_row]
  rfl
theorem kap_eq : kap v N μ ⟨i, a, x⟩ = k1 v N μ i a x True := by
  rw [k1, kw, km, atomPoint_eq_of_forall H I (inj p1_inj) fun _ => trivial]
  unfold ce
  simp only [transformedResidue_one]
  rfl
theorem rowCarrier_congr_cell (i : Injective p) (q : ∀ᶠ j in c.UU, ∀ α, ν α j = ν' α j) : kw v N ν p B = kw v N ν' p B :=
  cellPoint_congr H I sl_one (inj i) sl_one (inj i) (q.mono fun _ q α => ⟨fun _ => rfl, rfl, q α⟩)
theorem rowCarrier_on_image (i : Injective p) : DependsOnlyOnCopies v (Finset.univ.image fun α => (p α).2) (kw v N ν p B) :=
  carrier_on_finset_of_copies H I (inj i) (.of_forall fun _ α => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ α), rfl⟩)
theorem rowCarrier_sum_elim_and_inner_eq_zero {p' : σ' → LetterRow g δ × ℕ} {ν' B'} (i : Injective (Sum.elim p p')) : kw v N (Sum.elim ν ν') (Sum.elim p p') (Sum.elim B B') = kw v N ν p B ⊞₂ kw v N ν' p' B' ∧
    ip (kw v N ν p B) (kw v N ν' p' B') = 0 := carrier_sum_of_bijective H I lr (inj i) rfl rfl
omit H I in
def cellPointOfType (v : Win c.F) (N : ℕ → ℕ) (i a : ℕ) (cp : τ → ℕ) (μ : τ → ℕ → ℕ) (B : τ → Prop) := kw v N (fun q => μ q.1) (pT g δ i a cp) fun q => B q.1
theorem copiesCarrier_comp_equiv (e : σ ≃ τ) {cp : τ → ℕ} {μ B} (q : Injective cp) : cellPointOfType v N i a cp μ B = cellPointOfType v N i a (cp ∘ e) (μ ∘ e) (B ∘ e) :=
  carrier_comp_bijective H I (i₁ := fun x : σ × ShapedRows g δ i a => (e x.1, x.2)) (e.prodCongr (Equiv.refl _)).bijective (inj (pT_inj q))
theorem copiesCarrier_option {cp : Option τ → ℕ} {μ B} (q : Injective cp) :
    cellPointOfType v N i a cp μ B = k1 v N (μ none) i a (cp none) (B none) ⊞₂ cellPointOfType v N i a (cp ∘ some) (μ ∘ some) (B ∘ some) :=
  (carrier_sum_of_bijective H I (i₁ := fun x : ShapedRows g δ i a => (none, x)) (i₂ := fun x : τ × ShapedRows g δ i a => (some x.1, x.2)) ⟨by rintro (x | x) (y | y) <;> simp [Prod.ext_iff], by
    rintro ⟨_ | t, x⟩; exacts [⟨.inl x, rfl⟩, ⟨.inr (t, x), rfl⟩]⟩ (inj (pT_inj q)) rfl rfl).1
theorem rowCarrier_of_forall_single_mem {S : Set (c.S.X (P v))} (k : IsClosedUnderAddSmul S) {cp : τ → ℕ} {μ : τ → ℕ → ℕ} {B : τ → Prop} (q : Injective cp) (o : ∀ t, k1 v N (μ t) i a (cp t) (B t) ∈ S) :
    kw v N (fun q => μ q.1) (pT g δ i a cp) (fun q => B q.1) ∈ S := show cellPointOfType v N i a cp μ B ∈ S from
  Fintype.induction_empty_option (P := fun τ _ => ∀ (cp : τ → ℕ) μ B, Injective cp → (∀ t, k1 v N (μ t) i a (cp t) (B t) ∈ S) → cellPointOfType v N i a cp μ B ∈ S)
    (fun α β _ e r cp μ B q o => letI := Fintype.ofEquiv β e.symm
      Set.mem_of_eq_of_mem (copiesCarrier_comp_equiv H I e q) (r (cp ∘ e) (μ ∘ e) (B ∘ e) (q.comp e.injective) fun t => o (e t)))
    (fun _ _ _ _ _ => by rw [cellPointOfType, kw, carrier_eq_zero_of_isEmpty H I]; exact k.zero)
    (fun α _ r cp μ B q o => Set.mem_of_eq_of_mem (copiesCarrier_option H I q) (k.box (o none) (r (cp ∘ some) (μ ∘ some) (B ∘ some) (q.comp (Option.some_injective _)) fun t => o (some t)))) τ cp μ B q o
variable (Mo : More v)
include Mo
theorem fixed_by_move (d : IsPowerInCellRange (c := c) N) (i : Injective p) (n : y'.c ≠ y.c) (r : Le' (c := c) 2 (M ·) (R ·)) (r' : Sml c R) (q : ∀ᶠ j in c.UU, ∀ α, ν α j ∣ N j)
    (o : ∀ α r, (p α).2 = y'.c → y.Has r → ∃ γ, p γ = (r, y.c) ∧ (B α → B γ) ∧ ∀ᶠ j in c.UU, R j * ν γ j ≤ ν α j) : IsFixedByMove v [(1, y, y')] M (kw v N ν p B) := fun μ u => by
  obtain ⟨C, a⟩ := exists_abs_arrowMatrix_le_mul δ Φ.E
  have o' : ∀ᶠ j in c.UU, ∀ α r, (p α).2 = y'.c → y.Has r → ∃ γ, p γ = (r, y.c) ∧ (B α → B γ) ∧ R j * ν γ j ≤ ν α j := by
    simp only [eventually_all]
    exact fun α r e m => let ⟨γ, a, b, d⟩ := o α r e m; d.mono fun _ d => ⟨γ, a, b, d⟩
  have k : IsSmallAgainstCells N ν (ra c p) B fun j => SignedMove.nil [(1, y, y')] Φ.E (μ j) := ⟨d, by
    filter_upwards [o', q, r, r' 1, c.τ_top.eventually_ge_atTop C, c.J_top.eventually_gt_atTop y.c, c.J_top.eventually_gt_atTop y'.c, big c fun α => (p α).2] with j o q r r' t l₁ l₂ l₃
    have r : M j * c.τ j ^ 2 ≤ R j := by exact_mod_cast r
    have b : ∀ x x', |(arr y y' (fl Φ.E (μ j)) : RowCopyMatrix g δ (c.J j)) x x'| ≤ R j := fun x x' => (a _ _ _ _ (M j * c.τ j) (by simpa using u j) x x').trans (by
      exact_mod_cast (Nat.mul_le_mul_right _ t).trans (le_of_eq_of_le (by ring) r))
    rw [nil_one]
    refine ⟨arrowMatrix_mul_arrowMatrix_eq_zero l₁ l₂ n, fun x x' => (b x x').trans_lt (by exact_mod_cast (by omega : R j < c.LP 1 j)), fun α => ⟨q α, fun z e => ?_⟩⟩
    obtain ⟨γ, e₁, e₂, e₃⟩ := o α z.1 ((at_val (l₃ α)).symm.trans ((of_iff l₂ _).1 (arrowMatrix_support e).2.2.1)) (arrowMatrix_support e).2.1
    exact ⟨γ, by rw [ra, e₁]; exact Prod.ext rfl (arrowMatrix_support e).2.2.2.symm, (mul_le_mul_of_nonneg_right (b _ _) (Nat.cast_nonneg _)).trans (by exact_mod_cast e₃), e₂⟩⟩
  exact ((carrierMove_carrier_one H I Mo k.sl (inj i)).trans (cellPoint_one_add_eq H I k (inj i))).subst (motive := CarriesTo v _ _) (Mo.to1 _ _ k.sl.1)
theorem con_base {B} : Con v (k1 v N μ 0 0 x B) := have k := cellPoint_fixed_of_identity_rows (N := N) (ν := fun _ => μ) (B := fun _ => B) H I (inj (p1_inj (i := 0) (a := 0) (x := x)))
  ⟨fun σ => (Mo.pm _ _).trans (congrArg _ (k.1 _ (.of_forall fun j α => by
      rcases toUnit_eq_self_or_eq_one (θ j (σ j)) with e | e <;> rw [e]
      exacts [⟨tens_base α.2, rfl⟩, ⟨funext fun y => (one_apply.trans (by simp [Pi.single_apply, eq_comm])), rfl⟩]))),
    fun o t => k.2 o _ (Mo.unit o _ (.of_forall fun j => tens_unit (t j))) (.of_forall fun j α => ⟨tens_base α.2, rfl⟩)⟩
theorem con_all {B} (hB : ∀ α, B α) (d : IsPowerInCellRange (c := c) N) : Con v (kw v N (fun _ => 1) (p1 g δ i a x) B) := by
  have j₁ := inj (c := c) (p1_inj (g := g) (δ := δ) (i := i) (a := a) (x := x))
  have s : c.Sm' (rw' (ra c (p1 g δ i a x)) B 1) 0 := small_of_bounded_function sl_one j₁ (.of_forall fun _ _ => ⟨fun _ _ _ => rfl, fun _ => by simp⟩)
  have t : ∀ {S C : Type} [CommRing S] {j} {T : Mx g S} {u} (α : ShapedRows g δ i a) y, (tens (C := C) T u).a (ra c (p1 g δ i a x) j α) y ≠ 0 → ∃ γ, ra c (p1 g δ i a x) j γ = y :=
    fun α y n => ⟨⟨y.1, (tens_ne n).2.1 α.2⟩, Prod.ext rfl (tens_ne (y := ⟨0, 0, 0⟩) n).1⟩
  rw [kw, km, xm, xa_shift H I s (small_rows_atomShift sl_one j₁) cell_variable_property (.of_forall fun j α ω ω' e => by simpa [ce] using congrFun e α)]
  refine ⟨fun σ => (Mo.pm _ _).trans (congrArg _ ?_), fun o u => xa_op (Mo.unit o _ (.of_forall fun j => tens_unit (u j))) (fun r l =>
    (H.hon v I _ r l _ _ s).2.span o _ (Mo.unit o _ (.of_forall fun j => tens_unit (u j))) ((sl_one (c := c)).2.mono fun j q α => ⟨fun y => (q _ y).trans_eq (by simp [Rc.LP]), vecMul_zero _, ?_⟩)) small_cell₂⟩
  · have f : ∀ᶠ j in c.UU, FunOf (ce N (fun _ => 1) (ra c (p1 g δ i a x)) 1 j ∘ (c.π j (PeriodBoundGradedLattices.unitOrOne₂ (θ j (σ j)))).1) (ce N (fun _ => 1) (ra c (p1 g δ i a x)) 1 j) :=
      (d.and (pos_N d)).mono fun j ⟨d, o⟩ ω ω' e => funext fun α => by
        haveI : NeZero (N j) := ⟨o.ne'⟩
        obtain ⟨ξ, e₁⟩ := coordinateVector_unit_action_eq_mulVec_add j (PeriodBoundGradedLattices.unitOrOne₂ (θ j (σ j))) ω
        obtain ⟨ξ', e₂⟩ := coordinateVector_unit_action_eq_mulVec_add j (PeriodBoundGradedLattices.unitOrOne₂ (θ j (σ j))) ω'
        have e := congrFun e
        simp only [Function.comp, ce, transformedResidue_one, e₁, e₂, Pi.one_apply, Nat.div_one, ← val_cast d, (ZMod.val_injective _).eq_iff] at e ⊢
        rcases toUnit_eq_self_or_eq_one (θ j (σ j)) with q | q <;> rw [q]
        · simp only [show (θ j (σ j)).b = 0 from rfl, zero_mulVec, add_zero, mulVec, dotProduct, map_sum, map_mul]
          exact Finset.sum_congr rfl fun y _ => (_root_.em _).elim (fun z : (θ j (σ j)).a _ y = 0 => by simp [z]) fun z => let ⟨γ, w⟩ := t α y z; w ▸ congrArg _ (e γ)
        · simpa [show (1 : c.AffineMapsAtLevel j).b = 0 from rfl, show (1 : c.AffineMapsAtLevel j).a = 1 from rfl] using e α
    have w := rename_boxSum_of_small H I s s (small_cell₂ (N := N) (ν := fun _ => 1) (ρ := ra c (p1 g δ i a x)) (h := 1)) (fun j => PeriodBoundGradedLattices.unitOrOne₂ (θ j (σ j))) (.of_forall fun _ => rfl)
    have e := ren_pt (S := c.K.S) (ι := P v) (small_cell₂ (N := N) (ν := fun _ => 1) (ρ := ra c (p1 g δ i a x)) (h := 1)) fun j => (c.π j (PeriodBoundGradedLattices.unitOrOne₂ (θ j (σ j))))⁻¹
    exact w.trans (congrArg (· ⊞₂ _) (eq_of_le ((parts_lemma124 small_cell₂ f).symm.trans (coneInner_comm _ _)).le (((c.K.S.rename_iso _).nrm_eq _).symm.trans (congrArg nrm e)).le))
  · rw [row_one, single_one_vecMul, pi_eq_sum_univ' (row _ _)]
    refine Submodule.sum_mem _ fun y _ => ?_
    by_cases z : ∃ γ, ra c (p1 g δ i a x) j γ = y
    · obtain ⟨γ, rfl⟩ := z
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨γ, hB γ⟩, rfl, row_one _ _⟩)
    · rw [row, Matrix.sub_apply, not_not.1 (mt (t α y) z), one_apply_ne fun e => z ⟨α, e⟩, sub_zero, _root_.zero_smul]; exact zero_mem _
theorem con_full (d : IsPowerInCellRange (c := c) N) : Con v (k1 v N 1 i a x True) := con_all H I Mo (fun _ => trivial) d

end TranscendenceDegreeOne.E.Ca
