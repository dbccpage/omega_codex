import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.UpwardStep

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
variable {e e' e₀ : BoxSides c.b c.V} {s' s₀ M' : ℕ → ℕ} {w w' : c.S.X (P v)} {q : SignedMove}
attribute [local instance] Und.met Und.had Und.cone
variable {S : Set (c.S.X (P v))} {F : c.S.X (P v) → CarrierSpace v e} {cp : TT g → ℕ} {o : ℕ} {u u' : Bool → ℕ → ℤ} {μ' : ℕ → ℕ}
variable (c) in
abbrev sg (x x' : ℕ) : c.IntegralMapPair := sh c {x} (fun _ => x') 1
theorem const_notMem_singleton_of_ne (n : x ≠ x') : ∀ y ∈ ({x} : Set ℕ), (fun _ => x') y ∉ ({x} : Set ℕ) := fun _ _ => n.symm
theorem one_lt' (n : x < b) : ∀ y ∈ ({x} : Set ℕ), y < b := fun _ a => a ▸ n
theorem shear_action_comm (a : IntegralMapPairCondition (sh c X f u)) (a' : IntegralMapPairCondition (sh c X' f' u')) (q : ∀ x ∈ X, f x ∉ X') (q' : ∀ x ∈ X', f' x ∉ X) (y) :
    Tm v e (sh c X f u) (Tm v e (sh c X' f' u') y) = Tm v e (sh c X' f' u') (Tm v e (sh c X f u) y) := move_comp_eq_of_mul_eq a' a a a' (.of_forall fun j t => by
  simp only [sh, mul_add, add_mul, one_mul, mul_one, smul_mul_smul_comm, shift_mul_shift_eq_zero q, shift_mul_shift_eq_zero q', _root_.smul_zero, add_zero]; abel) y
theorem unit_family_shift_spareCopy (a : IsBoundedMultiplier₂ c u) (o : ∀ x ∈ X, x < b) (n) : IntegralMapPairCondition (sh c X (sp b n) u) := (sh_sl a (spareCopy_notMem o)).1
theorem perp_orb {y y' : CarrierSpace v e} (a : IsBoundedMultiplier₂ c u) (o : ∀ x ∈ X, x < b) (o' : ∀ x ∈ X', x < b) (k : InClosedConvexHull (fun n => Tm v e (sh c X (sp b n) 1) y) 0)
    (q : ∀ n, Tm v e (sh c X (sp b n) 1) y' = y') (q' : ∀ n, Tm v e (sh c X' (sp b n) u) y = y) (r : ip y y' = 0) : Perp {y} (Set.range fun n => Tm v e (sh c X' (sp b n) u) y') :=
  InClosedConvexHull.perp (fun n => transport_isometry (unit_family_shift_spareCopy boundedMultiplier_one o n)) k (by
    rintro _ ⟨n, rfl⟩
    exact ⟨fun n' => by rw [shear_action_comm (unit_family_shift_spareCopy boundedMultiplier_one o n') (unit_family_shift_spareCopy a o' n) (spareCopy_notMem o') (spareCopy_notMem o), q], (r.symm.trans (((transport_isometry (unit_family_shift_spareCopy a o' n)).cone_inner_map_map y y').symm.trans (by rw [q']))).le⟩)
theorem arrow_left_of_chain_shears {y y' y'' : CarrierSpace v e} (t : Arr (Tm v e (sg c x x')) y y') (n : x ≠ x') (l₁ : x < b) (l₂ : x' < b) (a : IsBoundedMultiplier₂ c u) (o : ∀ x ∈ X, x < b) (m : x' ∉ X)
    (k : InClosedConvexHull (fun n => Tm v e (sh c {x'} (sp b n) 1) y') 0) (q : ∀ n, Tm v e (sh c {x'} (sp b n) 1) y = y) (q' : ∀ n, Tm v e (sh c X (sp b n) u) y' = y')
    (r : InClosedConvexHull (fun n => Tm v e (sh c X (sp b n) u) y) y'') : Arr (Tm v e (sg c x x')) y'' y' :=
  r.left (fun i => q' i ▸ t.move (transport_isometry (unit_family_shift_spareCopy a o i)) (shear_action_comm (sh_sl boundedMultiplier_one (const_notMem_singleton_of_ne n)).1 (unit_family_shift_spareCopy a o i) (fun _ _ => m) (spareCopy_notMem (one_lt' l₁))))
    (perp_orb a (one_lt' l₂) o k q q' ((coneInner_comm _ _).trans t.perp))
theorem admissible_move_pair {x₁ x₂ : ℕ} (hi : i < 2 * δ) (n : x ≠ x' ∨ x₁ ≠ x₂) : SignedMove.IsAdmissibleMove δ [(1, ⟨i + 1, i + 1, x⟩, ⟨i, i, x₁⟩), (-1, ⟨i + 1, i + 1, x'⟩, ⟨i, i, x₂⟩)] := by
  simp [SignedMove.IsAdmissibleMove, Lt.IsAdmissibleLetter₃]; omega
variable (v) in
def NestingStageCondition (e' : BoxSides c.b c.V) (s' M' R' : ℕ → ℕ) (i : ℕ) : Prop := ∀ e s M R, LevelScaleCondition v i e s M R R' → ScaleComparison c 1 s s' → ∀ μ μ' x x' B, Cell (c := c) R' (NN c R' i) μ → Cell (c := c) R' (NN c R' i) μ' →
  (∀ᶠ j in c.UU, μ' j * R' j ^ i ≤ μ j * R j ^ i) → x ≠ x' →
  Arr (Tm v e' (sg c x x')) (lf e' (cr e s M (k1 v (NN c R' i) μ i i x B))) (cr e' s' M' (k1 v (NN c R' i) μ' i i x' True))
variable (z : CarrierHypotheses v)
include z
theorem fixed_off_of_isPowerInCellRange (d : IsPowerInCellRange (c := c) N) (i : Injective p) (n : y'.c ≠ y.c) (L : LevelScaleCondition v o e s M R R') (q : ∀ᶠ j in c.UU, ∀ α, ν α j ∣ N j) (r : ∀ α, (p α).2 ≠ y'.c) :
    IsFixedByMove v [(1, y, y')] M (kw v N ν p B) := fixed_by_move z.H z.I z.Mo d i n L.2.2.2.1 ((L.num z.I).2.of ((L.num z.I).1.mono fun _ a => a.1)) q fun α _ e => (r α e).elim
theorem isClosed_and_cone_fixed_by_move (L : L0 v e s M) (k : q.IsAdmissibleMove δ) (a : ScaleComparison c 0 (c.wt (Rc.pw v 1)) D) (b : ScaleComparison c 4 D s) : IsClosed {y | IsFixedByMove₂ v e q D y} ∧ IsClosedUnderAddSmul {y | IsFixedByMove₂ v e q D y} := by
  rw [show {y | IsFixedByMove₂ v e q D y} = (hE v e (fun _ : Unit => q) D).Fix from Set.ext fun y => ((mem_fixedSet_iff_forall_fixed_move z L (fun _ => k) a b).trans (forall_const _)).symm]
  exact ⟨IsometryFamily.fix_closed _, IsometryFamily.cone_fixedSet _⟩
theorem inner_lift_carrier_eq_zero (L : L0 v e s M) (L' : L0 v e' s' M') (o : ScaleComparison c 1 s s') {p' : σ' → LetterRow g δ × ℕ} {ν' B'} (i : Injective p) (i' : Injective p') (m : kw v N ν p B ∈ CarrierDomain v e s M)
    (m' : kw v N ν' p' B' ∈ CarrierDomain v e' s' M') (q : ∀ α β, (p α).2 ≠ (p' β).2) : ip (lf e' (cr e s M (kw v N ν p B))) (cr e' s' M' (kw v N ν' p' B')) = 0 :=
  (z.Or e s M e' s' M' _ _ _ m.1 _ m'.1 _ _ _ L.1 L'.1 o L.2.1 L'.2.1 L.2.2 L'.2.2 (isCarrier_carrier m) ((up_iff_eq_lift z L.1 L'.1 o (isCarrier_carrier m).1.1 _).2 rfl) (isCarrier_carrier m') (rowCarrier_on_image z.H z.I i) (rowCarrier_on_image z.H z.I i')
    (Finset.disjoint_left.2 fun _ a a' => let ⟨α, _, e⟩ := Finset.mem_image.1 a; let ⟨β, _, e'⟩ := Finset.mem_image.1 a'; q α β (e.trans e'.symm))).trans (rowCarrier_sum_elim_and_inner_eq_zero z.H z.I (sum_elim_injective_of_ne i i' q)).2
theorem lift_carrier_eq_lift_carrier (L₀ : L0 v e₀ s₀ M) (L : L0 v e s M) (t : Thin v e' s') (a : ScaleComparison c 1 s₀ s) (a' : ScaleComparison c 1 s s') (m : w ∈ CarrierDomain v e₀ s₀ M) : lf e' (cr e s M w) = lf e' (cr e₀ s₀ M w) :=
  have k := mem_domain_and_carrier_eq_lift z L₀ L a m
  (up_iff_eq_lift z L₀.1 t (lt' a a') (isCarrier_carrier m).1.1 _).1 (z.Mo.trans _ _ _ _ _ _ _ _ _ L₀.1 L.1 t a a' ((up_iff_eq_lift z L₀.1 L.1 a (isCarrier_carrier m).1.1 _).2 k.2) ((up_iff_eq_lift z L.1 t a' (isCarrier_carrier k.1).1.1 _).2 rfl))
variable (L' : LevelScaleCondition v (2 * δ) e' s' M' R' R')
include L'
theorem nestingStageCondition_zero : NestingStageCondition v e' s' M' R' 0 := fun e s M R L o μ μ' x x' B k k' q n => by
  have a := con_base (N := NN c R' 0) (μ := μ) (x := x) (B := B) z.H z.I z.Mo
  have T := z.T e s M' L.1 L'.l0.2.2
  have t := T.con _ (rowCarrier_mem_hull z p1_inj) a.1 a.2
  have m := (mem_domain_and_reading_eq z L'.l0 (rowCarrier_mem_hull z p1_inj) a).1
  have m' := (mem_domain_and_reading_eq z L'.l0 (rowCarrier_mem_hull z p1_inj) (con_base (N := NN c R' 0) (μ := μ') (x := x') (B := True) z.H z.I z.Mo)).1
  have r := rl0 z L'.l0
  have j₁ := sum_elim_injective_of_ne (p1_inj (g := g) (δ := δ) (i := 0) (a := 0)) (p1_inj (i := 0) (a := 0)) fun _ _ => n
  have j := rowCarrier_sum_elim_and_inner_eq_zero (N := NN c R' 0) (ν := fun _ => μ) (ν' := fun _ => μ') (B := fun _ => B) (B' := fun _ => True) z.H z.I j₁
  rw [(mem_domain_and_reading_eq z L.l0 (rowCarrier_mem_hull z p1_inj) a).2, carrier_unique z L'.l0 ((T.up e' s' _ _ _ L'.1 (lt' o le0) ((up_iff_eq_lift z L.1 L'.1 o t.1.1 _).2 rfl)).1 t) (isCarrier_carrier m)]
  refine ⟨transport_isometry (sh_sl boundedMultiplier_one (const_notMem_singleton_of_ne n)).1, (r.see.ip m m').trans j.2, r.off z p1_inj m' boundedMultiplier_one (const_notMem_singleton_of_ne n) fun _ => n.symm, ?_⟩
  rw [← r.box m m', ← j.1, ← (r.km z j₁ (Set.mem_of_eq_of_mem j.1 (r.see.cn.box m m')) (sh_cen boundedMultiplier_one (const_notMem_singleton_of_ne n)) (sh_sl boundedMultiplier_one (const_notMem_singleton_of_ne n))).2]
  refine congrArg _ (cellPoint_one_add_eq z.H z.I (show IsSmallAgainstCells _ _ _ _ fun _ => (1 : ℤ) • sf {x} fun _ => x' from ⟨(L.nn z.I (by omega)).1, ?_⟩) (inj j₁))
  filter_upwards [k, k', q, bd_one (c := c), c.J_top.eventually_gt_atTop x, c.J_top.eventually_gt_atTop x'] with j k k' q o l₁ l₂
  rw [one_smul]
  refine ⟨shift_mul_shift_eq_zero (const_notMem_singleton_of_ne n), fun r r' => (abs_shiftMatrix_le_one r r').trans_lt (by linarith [(o true).2]), ?_⟩
  rintro (α | α)
  exacts [⟨k.1, fun y t => ⟨.inr α, ((at_iff (p := (α.1, x')) l₂ y).2 ⟨(shiftMatrix_support t).1, (shiftMatrix_support t).2.2⟩).symm, (mul_le_of_le_one_left (Nat.cast_nonneg _) (abs_shiftMatrix_le_one _ _)).trans (by simpa using q), fun _ => trivial⟩⟩,
    ⟨k'.1, fun y t => (t (congrFun (shiftMatrix_row_eq_zero_of_notMem (p := (α.1, x')) l₂ n.symm) y)).elim⟩]
attribute [local irreducible] km cr lf matrixMovePoint Cx.o₂ sh
variable (hi : i < 2 * δ) (L₀ : LevelScaleCondition v i e₀ s₀ M R R') (t : Stg v s₀ D m s R) (L : LevelScaleCondition v (i + 1) e s M R R') (o₁ : ScaleComparison c 1 s s') (k₀ : Cell (c := c) R' (NN c R' (i + 1)) μ)
  (k' : Cell (c := c) R' (NN c R' (i + 1)) μ') (q₀ : ∀ᶠ j in c.UU, μ' j * R' j ^ (i + 1) ≤ μ j * R j ^ (i + 1)) (nx : x ≠ x') (ci : Injective cp)
  (cx : ∀ t, x + x' < cp t ∧ cp t < b) (B₀ : Prop) (ih : NestingStageCondition v e' s' M' R' i)
include hi L₀ t L o₁ k₀ k' q₀ nx ci cx ih
theorem second_letter_move_fixes_boxAdd (u : TT g) : IsFixedByMove₂ v e' (freenessAuxTerm i cp x' u) D (lf e' (cr e s M (w1 v (NN c R' i) μ R m i cp B₀ x)) ⊞₂ cr e' s' M' (k1 v (NN c R' i) μ' (i + 1) (i + 1) x' True)) := by
  have cu := cx u
  have n := nx
  have c₁ : ∀ t, cp t ≠ x := fun t => by have := cx t; omega
  have r := rl1 z L.l0 L'.1 o₁
  have r' := rl0 z L'.l0
  have a := lt' (i'' := 0) t.w le0
  have a' : ScaleComparison c 4 D s' := lt' t.b o₁
  obtain ⟨d, d'⟩ := L.nn z.I hi.le
  have nu := (dn_num z hi L₀ t k₀).2.2.2
  have j₁ := sum_elim_injective_of_ne (pT_inj (g := g) (δ := δ) (i := i) (a := i) ci) (p1_inj (i := i + 1) (a := i + 1) (x := x)) fun α _ => c₁ α.1
  have j₂ := sum_elim_injective_of_ne (p1_inj (g := g) (δ := δ) (i := i + 1) (a := i + 1) (x := x')) (p1_inj (i := i) (a := i) (x := b)) fun _ _ => (by omega : x' ≠ b)
  have p₁ : ∀ α, (Sum.elim (pT g δ i i cp) (p1 g δ (i + 1) (i + 1) x) α).2 < b ∧ (Sum.elim (pT g δ i i cp) (p1 g δ (i + 1) (i + 1) x) α).2 ≠ x' := by
    rintro (α | α); exacts [⟨(cx _).2, by have := cx α.1; simp only [Sum.elim_inl]; omega⟩, ⟨(by omega : x < b), n⟩]
  have k₃ : Cell (c := c) R' (NN c R' i) (μ' * R') := ((k'.and d').and ((L.num z.I).2 0)).mono fun j a =>
    ⟨a.1.2.1 ▸ dvd_mul_of_dvd_left (mul_dvd_mul_right a.1.1.1 _) _, a.1.1.2.trans (Nat.le_mul_of_pos_right _ a.2.1)⟩
  have m₁ := dn_w1 z hi L₀ t k₀ ci c₁ B₀ (dw z i hi.le) L.l0
  have m₂ := dn_half z hi (dw z i hi.le) (L'.mono hi) k' x' True
  have m₃ := dw z i hi.le _ _ _ _ (L'.mono hi.le) b _ True k₃
  have m₀ := dw z i hi.le _ _ _ _ L₀ (cp u) _ (u.2 = true ∧ B₀) (dn_cell z hi L₀ t k₀ u)
  have m₄ := (mem_domain_and_carrier_eq_lift z L₀.l0 L.l0 (lt' t.a t.b) m₀).1
  have bj : (Sum.elim Subtype.val fun α => .inl (u, α) : {α // (Sum.elim (pT g δ i i cp) (p1 g δ (i + 1) (i + 1) x) α).2 ≠ cp u} ⊕ _ → _).Bijective := ⟨by
    rintro (⟨α, a⟩ | α) (⟨β, b⟩ | β) e <;> cases e
    exacts [rfl, (a rfl).elim, (b rfl).elim, rfl], by
    rintro (⟨t, α⟩ | α)
    exacts [(Classical.em (t = u)).elim (fun e => ⟨.inr α, e ▸ rfl⟩) fun e => ⟨.inl ⟨.inl (t, α), ci.ne e⟩, rfl⟩, ⟨.inl ⟨.inr α, (c₁ u).symm⟩, rfl⟩]⟩
  have j₅ := j₁.comp (Subtype.val_injective (p := fun α => (Sum.elim (pT g δ i i cp) (p1 g δ (i + 1) (i + 1) x) α).2 ≠ cp u))
  have m₅ := (r.ch z j₁ m₁ boundedMultiplier_one (one_lt' cu.2) (drop (ν := Sum.elim (fun q => νT (NN c R' i) μ R m q.1) fun _ => μ) (B := Sum.elim (fun q => q.1.2 = true ∧ B₀) fun _ => B₀) z.H z.I bj d j₁ (fun α => (p₁ α).1) (one_lt' cu.2) (fun α => α.2) fun _ => rfl)).1
  have s₁ := carrier_sum_of_bijective (N := NN c R' i) (ν := Sum.elim (fun q => νT (NN c R' i) μ R m q.1) fun _ => μ) (B := Sum.elim (fun q => q.1.2 = true ∧ B₀) fun _ => B₀) z.H z.I bj (inj j₁) rfl rfl
  have s₂ := rowCarrier_sum_elim_and_inner_eq_zero (N := NN c R' i) (ν := fun _ => μ') (ν' := fun _ => μ' * R') (B := fun _ => True) (B' := fun _ => True) z.H z.I j₂
  have m₆ := Set.mem_of_eq_of_mem s₂.1 (r'.see.cn.box m₂ m₃)
  have A₁ := ih _ _ _ _ L₀ (lt' t.a a') _ _ (cp u) b (u.2 = true ∧ B₀) (dn_cell z hi L₀ t k₀ u) k₃ ((q₀.and nu).mono fun j q =>
    le_of_eq_of_le (by simp only [Pi.mul_apply]; ring) (q.1.trans (le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ (q.2.2 u).2.1)))) cu.2.ne
  rw [← lift_carrier_eq_lift_carrier z L₀.l0 L.l0 L'.1 (lt' t.a t.b) o₁ m₀] at A₁
  have i₂ := inner_lift_carrier_eq_zero z L.l0 L'.l0 o₁ j₅ p1_inj m₅ m₂ fun α _ => (p₁ _).2
  have w₁ : ∀ y ∈ Set.Iio b \ {cp u, x'}, y < b + 1 := fun _ a => Nat.lt_succ_of_lt a.1
  have w₂ := one_lt' (Nat.lt_succ_of_lt cu.2)
  have A := ((Arr.of_eq A₁.iso i₂ (r'.off z p1_inj m₂ boundedMultiplier_one (const_notMem_singleton_of_ne cu.2.ne) fun _ => (by omega : x' ≠ cp u))
    (by rw [r.off z j₅ m₅ boundedMultiplier_one (const_notMem_singleton_of_ne cu.2.ne) fun α => α.2])).add A₁ (.ins
      (InClosedConvexHull.perp (fun n => transport_isometry (unit_family_shift_spareCopy boundedMultiplier_one w₁ n)) (r.free z j₅ m₅ d w₁ fun α => ⟨(p₁ _).1, not_or.2 ⟨α.2, (p₁ _).2⟩⟩) (by
        rintro _ (rfl | rfl | rfl)
        exacts [⟨fun _ => r.off z p1_inj m₄ boundedMultiplier_one (spareCopy_notMem w₁) fun _ a => a.2 (.inl rfl), ((r.see.ip m₅ m₄).trans s₁.2).ge⟩,
          ⟨fun _ => r'.off z p1_inj m₂ boundedMultiplier_one (spareCopy_notMem w₁) fun _ a => a.2 (.inr rfl), i₂.ge⟩,
          ⟨fun _ => r'.off z p1_inj m₃ boundedMultiplier_one (spareCopy_notMem w₁) fun _ a => lt_irrefl b a.1, (inner_lift_carrier_eq_zero z L.l0 L'.l0 o₁ j₅ p1_inj m₅ m₃ fun α _ => (p₁ _).1.ne).ge⟩]))
      (InClosedConvexHull.perp (fun n => transport_isometry (unit_family_shift_spareCopy boundedMultiplier_one w₂ n)) (r.free z p1_inj m₄ d w₂ fun _ => rfl) (by
        rintro _ (rfl | rfl)
        exacts [⟨fun _ => r'.off z p1_inj m₂ boundedMultiplier_one (spareCopy_notMem w₂) fun _ => (by omega : x' ≠ cp u), (inner_lift_carrier_eq_zero z L.l0 L'.l0 o₁ p1_inj p1_inj m₄ m₂ fun _ _ => (by omega : cp u ≠ x')).ge⟩,
          ⟨fun _ => r'.off z p1_inj m₃ boundedMultiplier_one (spareCopy_notMem w₂) fun _ => cu.2.ne', A₁.perp.ge⟩])))).sum
  rw [(r.box m₅ m₄).symm.trans (congrArg (fun w => lf e' (cr e s M w)) s₁.1.symm), ← r'.box m₂ m₃, ← s₂.1] at A
  have fa := (z.Mo.cone _ _ L'.1).1.box (r.fam _ m₁) (r'.fam _ m₆)
  have o₃ : SignedMove.IsAdmissibleMove δ [(1, ⟨i + 1, i + 1, x'⟩, ⟨i, i, b⟩)] := admissible_single_move (by omega) (by omega)
  have o₂ : (freenessAuxTerm i cp x' u).IsAdmissibleMove δ := admissible_single_move (by omega) (by omega)
  have o₄ := admissible_move_pair (x := x') (x' := x') hi (.inr cu.2.ne')
  have f₃ := (isClosed_and_cone_fixed_by_move z L'.l0 o₃ a a').2.box (r.fx _ D _ m₁ o₃ a t.b (fixed_off_of_isPowerInCellRange z d j₁ (by omega : b ≠ x') L (nu.mono fun j q => by rintro (α | α); exacts [(q.2 _).1, q.1]) fun α => (p₁ α).1.ne))
    (r'.fx _ D _ m₆ o₃ a a' (fixed_by_move z.H z.I z.Mo d j₂ (by omega : b ≠ x') L'.2.2.2.1 (L.num z.I).2
      (k₃.mono fun j q => by rintro (α | α); exacts [(dvd_mul_right _ _).trans q.1, q.1]) (by
        rintro (α | α) r e o
        exacts [((by omega : x' ≠ b) e).elim, ⟨.inl ⟨r, o⟩, rfl, id, .of_forall fun _ => (mul_comm _ _).le⟩])))
  have J := c.J_top.eventually_gt_atTop b
  have f₄ := z.Mo.conj _ _ _ _ D _ _ L'.1 o₃ o₄ a a' (sh_cen boundedMultiplier_one (const_notMem_singleton_of_ne cu.2.ne)) fa (J.mono fun j l _ _ _ => by
    simp only [sh, nil_one, nil_two, Pi.one_apply, one_smul, mul_add, add_mul, mul_sub, mul_one, one_mul]
    rw [arrowMatrix_mul_shiftMatrix_eq_zero (by omega : x' < _) (by omega : x' ≠ cp u), shiftMatrix_singleton_mul_arrowMatrix (by omega) l, shiftMatrix_mul_arrowMatrix_eq_zero (by omega : cp u < _) fun _ _ => cu.2.ne']; abel) f₃
  rw [A] at f₄
  have f₂ := (tl z L'.l0).add _ _ _ (-1) D _ o₃ o₄ o₂ (by simp) (by simp [cu.2.ne]) (.of_forall fun j _ _ => by simp [nil_one, nil_two]) a a' fa fun f m => m.elim (f₃ f) (f₄ f)
  have w₃ := one_lt' (Nat.lt_succ_self b)
  have w₄ : ∀ y ∈ Set.Iio b \ {x'}, y < b + 1 := fun _ a => Nat.lt_succ_of_lt a.1
  have e₁ := fun n => r.off z j₁ m₁ boundedMultiplier_one (spareCopy_notMem (a := n) w₃) fun α => (p₁ α).1.ne
  refine (r'.ch z j₂ m₆ boundedMultiplier_one w₃ (drop (ν := Sum.elim (fun _ => μ') fun _ => μ' * R') (B := Sum.elim (fun _ => True) fun _ => True) z.H z.I lr d j₂ (by rintro (α | α); exacts [(by omega : x' < b + 1), Nat.lt_succ_self b]) w₃ (fun _ => (by omega : x' ≠ b)) fun _ => rfl)).2.box
    (perp_orb boundedMultiplier_one w₄ w₃ (r.free z j₁ m₁ d w₄ p₁) (fun _ => r'.off z j₂ m₆ boundedMultiplier_one (spareCopy_notMem w₄) (by rintro (α | α) a; exacts [a.2 rfl, lt_irrefl b a.1])) e₁
      (inner_lift_carrier_eq_zero z L.l0 L'.l0 o₁ j₁ j₂ m₁ m₆ (by rintro α (β | β); exacts [(p₁ α).2, (p₁ α).1.ne]))) _ (.of (isClosed_and_cone_fixed_by_move z L'.l0 o₂ a a').1 (isClosed_and_cone_fixed_by_move z L'.l0 o₂ a a').2) fun n => ?_
  have := z.Mo.conj _ _ _ _ D _ _ L'.1 o₂ o₂ a a' (sh_cen boundedMultiplier_one (spareCopy_notMem (a := n) w₃)) fa (J.mono fun j l _ _ _ => by
    simp only [sh, nil_one, Pi.one_apply, one_smul, mul_add, add_mul, mul_one, one_mul]
    rw [arrowMatrix_mul_shiftMatrix_eq_zero (by omega : x' < _) (by omega : x' ≠ b), shiftMatrix_mul_arrowMatrix_eq_zero (by omega : cp u < _) fun y _ => ((Nat.lt_succ_of_lt cu.2).trans_le le_spareCopy).ne']) f₂
  rwa [(transport_isometry (unit_family_shift_spareCopy boundedMultiplier_one w₃ n)).box, e₁] at this
theorem nesting_step_succ (xb : x + x' < b) : Arr (Tm v e' (sg c x x')) (lf e' (cr e s M (k1 v (NN c R' (i + 1)) μ (i + 1) (i + 1) x B₀))) (cr e' s' M' (k1 v (NN c R' (i + 1)) μ' (i + 1) (i + 1) x' True)) := by
  have c₁ : ∀ t, cp t ≠ x := fun t => by have := cx t; omega
  have c₂ : ∀ t, cp t ≠ x' := fun t => by have := cx t; omega
  have n := nx
  have l₁ : x < b := by omega
  have l₂ : x' < b := by omega
  have r := rl1 z L.l0 L'.1 o₁
  have r' := rl0 z L'.l0
  have a := lt' (i'' := 0) t.w le0
  have a' : ScaleComparison c 4 D s' := lt' t.b o₁
  obtain ⟨d, d'⟩ := L.nn z.I hi.le
  have d₁ := (L.nn z.I (Nat.succ_le_of_lt hi)).1
  have uN' := upperBound_of_modulus_lt_pow (d'.mono fun _ a => a.2.2)
  have j₀ := pT_inj (g := g) (δ := δ) (i := i) (a := i) ci
  have j₁ := sum_elim_injective_of_ne j₀ (p1_inj (i := i + 1) (a := i + 1) (x := x)) fun α _ => c₁ α.1
  have p₁ : ∀ α, (Sum.elim (pT g δ i i cp) (p1 g δ (i + 1) (i + 1) x) α).2 < b ∧ (Sum.elim (pT g δ i i cp) (p1 g δ (i + 1) (i + 1) x) α).2 ≠ x' := by
    rintro (α | α); exacts [⟨(cx _).2, c₂ _⟩, ⟨l₁, n⟩]
  have m₀ := dn_w0 z hi L₀ t k₀ ci B₀ (dw z i hi.le)
  have m₃ := (mem_domain_and_carrier_eq_lift z L₀.l0 L.l0 (lt' t.a t.b) m₀).1
  have m₁ := dn_w1 z hi L₀ t k₀ ci c₁ B₀ (dw z i hi.le) L.l0
  have m₂ := dn_half z hi (dw z i hi.le) (L'.mono hi) k' x' True
  obtain ⟨u⟩ := z.U e' s' D L'.1 t.w a'
  obtain ⟨D₁, D₂, D₃⟩ := dn_of z hi L₀ t k₀ ci c₁ B₀ (dw z i hi.le) L'.l0 a' (lt' t.b L.2.2.1) u (lift_carrier_eq_lift_carrier z L₀.l0 L.l0 L'.1 (lt' t.a t.b) o₁ m₀)
  have j := rowCarrier_sum_elim_and_inner_eq_zero (N := NN c R' i) (ν := fun q => νT (NN c R' i) μ R m q.1) (ν' := fun _ => μ) (B := fun q => q.1.2 = true ∧ B₀) (B' := fun _ => B₀) z.H z.I j₁
  have x₁ := downMove_admissible_and_isFixedByMove z hi L₀ t k₀ ci c₁ B₀
  have ok := fun y => (x₁ y).1
  have f₁ := fun y => r.fx _ D _ m₁ (ok y) a t.b (x₁ y).2
  have f₂ := fun y => r'.fx _ D _ m₂ (ok y) a a' (fixed_off_of_isPowerInCellRange z d p1_inj (c₁ y) L' ((dn_num z hi L₀ t k').2.2.2.mono fun _ q _ => q.1) fun _ => (c₂ y).symm)
  have fa := (z.Mo.cone _ _ L'.1).1.box (r.fam _ m₁) (r'.fam _ m₂)
  have ce := sh_cen (boundedMultiplier_one (c := c)) (const_notMem_singleton_of_ne n)
  have w₄ : ∀ y ∈ Set.Iio b \ {x'}, y < b := fun _ a => a.1
  have A := D₁.nest ⟨⟨r.fam _ m₁, (mem_fixedSet_iff_forall_fixed_move z L'.l0 ok a a').2 f₁⟩, by
      rw [Set.mem_setOf_eq, r.see.ip m₁ m₃, r.see.nrm _ m₃, w1, j.1, coneInner_comm, HadamardCones.inner_box_self₄, j.2, add_zero]⟩ (by rw [r.see.nrm _ m₁]; exact D₃.le)
    ⟨r'.fam _ m₂, (mem_fixedSet_iff_forall_fixed_move z L'.l0 ok a a').2 f₂⟩ (inner_lift_carrier_eq_zero z L.l0 L'.l0 o₁ j₁ p1_inj m₁ m₂ fun α _ => (p₁ α).2)
    ((coneInner_comm _ _).trans (inner_lift_carrier_eq_zero z L.l0 L'.l0 o₁ j₀ p1_inj m₃ m₂ fun α _ => c₂ _)).ge (by
      have s := fun n => sh_sl (boundedMultiplier_one (c := c)) (spareCopy_notMem (a := n) w₄)
      have y := ((free z j₁ d w₄ p₁).map (underlying_reading_on_hull z u) fun n => cellPoint_mem₂ (ν := Sum.elim (fun q => νT (NN c R' i) μ R m q.1) fun _ => μ)
        (B := Sum.elim (fun q => q.1.2 = true ∧ B₀) fun _ => B₀) z.H z.I (s n) (inj j₁)).2
      simp only [← carrierMove_carrier_one z.H z.I z.Mo (s _) (inj j₁), ← underlying_act_induced z u (s _).1, (underlying_reading_on_hull z u).isoOn.zero (underlying_reading_on_hull z u).cn] at y
      rw [D₂]
      exact InClosedConvexHull.free (fun n => (u.act_isometry_compatible _ (s n).1).1) y _ (IsometryFamily.fix_of.2 fun n => ((u.act_isometry_compatible _ (s n).1).2.2.2 (sh_cen boundedMultiplier_one (spareCopy_notMem w₄)) _ (r'.fam _ m₂)).symm.trans
        (congrArg u.f (r'.off z p1_inj m₂ boundedMultiplier_one (spareCopy_notMem w₄) fun _ a => a.2 rfl))))
    (transport_isometry ce.1) (r.off z j₀ m₃ boundedMultiplier_one (const_notMem_singleton_of_ne n) fun α => c₁ _) (r'.off z p1_inj m₂ boundedMultiplier_one (const_notMem_singleton_of_ne n) fun _ => n.symm)
    ⟨((tl z L'.l0).cen _ ce).2.1.1 fa, (mem_fixedSet_iff_forall_fixed_move z L'.l0 ok a a').2 fun y => z.Mo.conj _ _ _ _ D _ _ L'.1 (admissible_move_pair hi (.inl n)) (ok y) a a' ce fa
      ((c.J_top.eventually_gt_atTop b).mono fun j l _ _ _ => by
        have := cx y
        simp only [sh, nil_one, nil_two, Pi.one_apply, one_smul, mul_add, add_mul, sub_mul, mul_one, one_mul]
        rw [arrowMatrix_mul_shiftMatrix_singleton (by omega) (by omega), arrowMatrix_mul_shiftMatrix_eq_zero (by omega : x' < _) n.symm, shiftMatrix_mul_arrowMatrix_eq_zero (by omega : cp y < _) fun _ _ => (c₂ y).symm]; abel)
      ((tl z L'.l0).add _ _ _ (-1) D _ (ok y) (admissible_single_move (c₂ y).symm (by omega)) (admissible_move_pair hi (.inl n)) (by simp) (by simp [n.symm])
        (.of_forall fun j _ _ => by simp [nil_one, nil_two, sub_eq_add_neg]) a a' fa fun f o => o.elim ((isClosed_and_cone_fixed_by_move z L'.l0 (ok y) a a').2.box (f₁ y) (f₂ y) f)
          (second_letter_move_fixes_boxAdd z L' hi L₀ t L o₁ k₀ k' q₀ nx ci cx B₀ ih y f))⟩
  have fr := r'.free z p1_inj m₂ d (one_lt' l₂) fun _ => rfl
  have w₅ : ∀ y ∈ Set.range cp, y < b := Set.forall_mem_range.2 fun t => (cx t).2
  obtain ⟨m₄, g₁⟩ := r.ch z j₁ m₁ boundedMultiplier_one w₅ (dn_drop z d ci c₁ (fun t => (cx t).2) l₁ B₀)
  have A := arrow_left_of_chain_shears A n l₁ l₂ boundedMultiplier_one w₅ (fun ⟨t, e⟩ => c₂ t e) fr (fun _ => r.off z j₁ m₁ boundedMultiplier_one (spareCopy_notMem (one_lt' l₂)) fun α => (p₁ α).2)
    (fun _ => r'.off z p1_inj m₂ boundedMultiplier_one (spareCopy_notMem w₅) fun _ ⟨t, e⟩ => c₂ t e) g₁
  obtain ⟨m₅, g₂⟩ := r.ch z p1_inj m₄ uN' (one_lt' l₁) (dn_mod z hi L k₀ l₁ B₀)
  have A := arrow_left_of_chain_shears A n l₁ l₂ uN' (one_lt' l₁) n.symm fr (fun _ => r.off z p1_inj m₄ boundedMultiplier_one (spareCopy_notMem (one_lt' l₂)) fun _ => n)
    (fun _ => r'.off z p1_inj m₂ uN' (spareCopy_notMem (one_lt' l₁)) fun _ => n.symm) g₂
  have e₁ := fun y => r.off z p1_inj m₅ uN' (spareCopy_notMem (a := y) (one_lt' l₂)) fun _ => n
  refine (r'.ch z p1_inj m₂ uN' (one_lt' l₂) (dn_mod z hi L k' l₂ True)).2.right (fun y => ?_) (perp_orb uN' (one_lt' l₁) (one_lt' l₂)
    (r.free z p1_inj m₅ d₁ (one_lt' l₁) fun _ => rfl) (fun _ => r'.off z p1_inj m₂ boundedMultiplier_one (spareCopy_notMem (one_lt' l₁)) fun _ => n.symm) e₁ A.perp)
  have g₀ := le_spareCopy (b := b) (a := y) (x := x')
  have o₂ : ∀ w ∈ ({x, x'} : Set ℕ), (fun _ => sp b y x') w ∉ ({x, x'} : Set ℕ) := fun _ _ => by rintro (e | e) <;> simp only [Set.mem_singleton_iff] at e <;> omega
  have s₁ := sh_sl uN' (spareCopy_notMem (a := y) (one_lt' l₂))
  have s₂ := sh_sl uN' o₂
  have e₂ := ((r.km z p1_inj m₅ (sh_cen uN' o₂) s₂).2.symm.trans (congrArg (fun w => lf e' (cr e s M w)) (carrier_of_smaller_modulus z.H z.I s₂ d₁ p1_inj)))
  have e₃ := (r'.km z p1_inj m₂ (sh_cen uN' o₂) s₂).2.symm.trans ((congrArg (cr e' s' M') (carrier_congr_of_rows_eq z.H z.I s₂ s₁ (inj p1_inj) ((c.J_top.eventually_gt_atTop (sp b y x')).mono fun j l t α => by
    rw [sh_row (by omega : x' < _) l, sh_row (by omega : x' < _) l]; simp))).trans (r'.km z p1_inj m₂ (sh_cen uN' (spareCopy_notMem (one_lt' l₂))) s₁).2)
  have e₄ := move_comp_eq_of_mul_eq (v := v) (e := e') ce.1 s₁.1 s₂.1 ce.1 ((c.J_top.eventually_gt_atTop x').mono fun j l t => by
    have : (sf {x'} (sp b y) : RowCopyMatrix g δ (c.J j)) = sf {x'} fun _ => sp b y x' := by ext r r'; by_cases e : (r.2 : ℕ) = x' <;> simp [sf, e]
    simp only [sh, this, Pi.one_apply, one_smul, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
    rw [shift_mul_shift_eq_zero (X := {x, x'}) (X' := {x}) (f := fun _ => sp b y x') fun _ _ => (by omega : sp b y x' ≠ x), shiftMatrix_pair n l, smul_add, _root_.smul_zero]; abel)
  have i₁ := transport_isometry (v := v) (e := e') s₁.1
  refine ⟨A.iso, by rw [← A.perp, ← i₁.cone_inner_map_map _ (cr _ _ _ _), e₁], by rw [← e₃, ← e₄, A.fix, e₃], ?_⟩
  have := e₄ (lf e' (cr e s M (k1 v (NN c R' (i + 1)) μ (i + 1) (i + 1) x B₀)) ⊞₂ cr e' s' M' (k1 v (NN c R' i) μ' (i + 1) (i + 1) x' True))
  rw [A.sum, i₁.box, (transport_isometry s₂.1).box, e₁, e₂, e₃] at this
  exact this.symm

end TranscendenceDegreeOne.E.Ca
