import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.RowLemmas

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
variable (c) in
def sh (X : Set ℕ) (f : ℕ → ℕ) (u : Bool → ℕ → ℤ) : c.IntegralMapPair := fun t j => 1 + u t j • sf X f
def uN (N : ℕ → ℕ) (t : Bool) (j : ℕ) : ℤ := cond t (N j) 0
variable (c) in
def IsBoundedMultiplier₂ (u : Bool → ℕ → ℤ) : Prop := ∀ᶠ j in c.UU, ∀ t, |u t j| < cond t (l ^ c.ν j) (c.LP 1 j)
theorem boundedMultiplier_one : IsBoundedMultiplier₂ c 1 := (bd_one (c := c)).mono fun _ q t => lt_of_lt_of_le (by simp) ((q t).2.trans (q t).1)
theorem upperBound_of_modulus_lt_pow (q : ∀ᶠ j in c.UU, N j < l ^ c.ν j) : IsBoundedMultiplier₂ c (uN N) := (q.and (bd_one (c := c))).mono fun j q t => by
  have := (q.2 t).2
  cases t
  exacts [by simp only [uN, cond, abs_zero]; omega, by simp only [uN, cond, Nat.abs_cast]; exact_mod_cast q.1]
theorem sh_sl {u} (q : IsBoundedMultiplier₂ c u) (o : ∀ x ∈ X, f x ∉ X) : IsSmallMatrixFamily (sh c X f u) := show IsSmallMatrixFamily (c := c) fun t j => 1 + u t j • sf X f from sl_nil (q.mono fun j q t =>
  ⟨by rw [smul_mul_smul_comm, shift_mul_shift_eq_zero o, _root_.smul_zero], fun x y => lt_of_le_of_lt (by
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_shiftMatrix_le_one _ _)) (q t)⟩)
theorem sh_cen {u} (q : IsBoundedMultiplier₂ c u) (o : ∀ x ∈ X, f x ∉ X) : Cen (sh c X f u) := ⟨(sh_sl q o).1, .of_forall fun _ _ _ _ _ _ => commute_one_add_smul_shiftMatrix _⟩
theorem sh_row {u t j} {q : LetterRow g δ × ℕ} (l₁ : q.2 < c.J j) (l₂ : f q.2 < c.J j) :
    sh c X f u t j (at' _ q) = Pi.single (at' _ q) 1 + if q.2 ∈ X then Pi.single (at' _ (q.1, f q.2)) (u t j) else 0 := by
  change (1 : RowCopyMatrix g δ _) _ + u t j • sf X f _ = _
  rw [one_row, shiftMatrix_row l₁ l₂]; split_ifs <;> simp [← Pi.single_smul]
def sp (b a x : ℕ) : ℕ := x + b * (a + 1)
theorem le_spareCopy : b ≤ sp b a x := by rw [sp]; nlinarith
theorem spread_injective₂ {a'} (l₁ : x < b) (l₂ : x' < b) (e : sp b a x = sp b a' x') : x = x' ∧ a = a' := by
  have q : x = x' := by simpa [sp, Nat.mod_eq_of_lt, *] using congrArg (· % b) e
  exact ⟨q, by simpa [sp, q, show b ≠ 0 by omega] using e⟩
theorem spareCopy_notMem (o : ∀ x ∈ X', x < b) : ∀ x ∈ X, sp b a x ∉ X' := fun _ _ m => (o _ m).not_ge le_spareCopy
abbrev spreadRow (b a : ℕ) (p : σ → LetterRow g δ × ℕ) (α : σ) : LetterRow g δ × ℕ := ((p α).1, sp b a (p α).2)
theorem shift_apply_spareCopy {u} {p' : σ' → LetterRow g δ × ℕ} (q : ∀ α, (p α).2 < b) (q' : ∀ α, (p' α).2 < b) (a a') : ∀ᶠ j in c.UU, ∀ t α β, ra c p j α ≠ ra c (spreadRow b a' p') j β ∧
    sh c X (sp b a) u t j (ra c p j α) (ra c (spreadRow b a' p') j β) = if (p α).2 ∈ X ∧ a = a' ∧ p α = p' β then u t j else 0 := by
  filter_upwards [big c fun α => (p α).2, big c fun α => (spreadRow b a p α).2, big c fun α => (spreadRow b a' p' α).2] with j l₁ l₂ l₃ t α β
  have n : ra c p j α ≠ ra c (spreadRow b a' p') j β := fun e => (q α).not_ge (congrArg Prod.snd ((at_inj (l₃ β) (l₁ α)).1 e) ▸ le_spareCopy)
  refine ⟨n, ?_⟩
  rw [sh_row (l₁ α) (l₂ α), Pi.add_apply, Pi.single_eq_of_ne n.symm, zero_add, ite_and]
  split_ifs with m e
  · rw [e.1, e.2, Pi.single_eq_same]
  · refine Pi.single_eq_of_ne (fun o => e ?_) _
    have := Prod.ext_iff.1 ((at_inj (l₂ α) (l₃ β)).1 o)
    exact ⟨(spread_injective₂ (q' β) (q α) this.2).2.symm, Prod.ext this.1.symm (spread_injective₂ (q' β) (q α) this.2).1.symm⟩
  · rfl
theorem spareRow_injective (i : Injective p) (q : ∀ α, (p α).2 < b) : Injective (spreadRow b a p) := fun α β e =>
  i (Prod.ext (congrArg Prod.fst e :) (spread_injective₂ (q α) (q β) (congrArg Prod.snd e)).1)
theorem rowForm_eq_of_row_eq {j α} {ρ' : ∀ j, σ' → c.LevelRowIndex j} {β} (e : h true j (ρ j α) = h' true j (ρ' j β)) : tf N ρ h j α = tf N ρ' h' j β := funext fun ω => by
  simp only [tf, mulVec, map_apply, e]
def outsideResidues (N : ℕ → ℕ) (ρ : ∀ j, σ → c.LevelRowIndex j) : Vr fun j => Out (ρ j) → ℕ := fun j ω y => (zv c j ω y).val % N j
theorem sum_one {L G : Type} [Fintype L] [DecidableEq L] [AddCommGroup G] (r : L) (u : ℤ) (Z : L → G) : ∑ y, (Pi.single r u : L → ℤ) y • Z y = u • Z r := by
  simp [Pi.single_apply]
theorem fn_out (d : IsPowerInCellRange (c := c) N) {ρ' : ∀ j, σ' → c.LevelRowIndex j} : ∀ᶠ j in c.UU, ∀ (σ : Type) [Fintype σ] (ρ : ∀ j, σ → c.LevelRowIndex j) h, (∀ α t, h true j (ρ j α) (ρ' j t) = 0) →
    ∀ F : σ → ℕ → ℕ, FunOf (fun ω α => F α (tf N ρ h j α ω)) (outsideResidues N ρ' j) := (lev d).mono fun j ⟨_, Z, _, z, e⟩ σ _ ρ h q F ω ω' o => funext fun α => congrArg (F α) <| by
  rw [(e _ ρ h α ω).1, (e _ ρ h α ω').1]
  refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
  by_cases m : y ∈ Set.range (ρ' j)
  · obtain ⟨t, rfl⟩ := m; rw [q, _root_.zero_smul, _root_.zero_smul]
  · rw [ZMod.val_injective _ ((z ω y).trans ((congrFun o ⟨y, m⟩).trans (z ω' y).symm))]
theorem ind_dn (d : IsPowerInCellRange (c := c) N) {ρ₁ ρ₂ : ∀ j, σ → c.LevelRowIndex j} (i : Inj ρ) (q : ∀ᶠ j in c.UU, m j ∣ N j ∧ ∀ t, (∀ t', ρ₁ j t ≠ ρ j t' ∧ ρ₂ j t ≠ ρ j t') ∧
    h true j (ρ₁ j t) = Pi.single (ρ₁ j t) 1 + Pi.single (ρ j t) (m j : ℤ)) : ∀ᶠ j in c.UU, Indep (fun ω t => tf N ρ₁ h j t ω / m j) (outsideResidues N ρ j) ∧
    ((∀ t, h true j (ρ₂ j t) = Pi.single (ρ₂ j t) 1 + Pi.single (ρ j t) 1) → Indep (fun ω t => (tf N ρ₁ h j t ω / m j, tf N ρ₂ h j t ω / (N j / m j))) (outsideResidues N ρ j)) := by
  filter_upwards [lev d, i, q] with j ⟨_, Z, u, z, e⟩ i q
  have := (indep_down (unif_inst' u) i (Nat.mul_div_cancel' q.1).symm (fun t => ⟨ρ₁ j t, fun ⟨t', o⟩ => ((q.2 t).1 t').1 o.symm⟩)
    fun t => ⟨ρ₂ j t, fun ⟨t', o⟩ => ((q.2 t).1 t').2 o.symm⟩).mono (funOf_refl _) (Y' := outsideResidues N ρ j) fun ω ω' o => funext fun y => (z _ _).symm.trans ((congrArg ZMod.val (congrFun o y)).trans (z _ _))
  have a : ∀ t ω, tf N ρ₁ h j t ω = (Z ω (ρ₁ j t) + m j * Z ω (ρ j t)).val := fun t ω => by simp [(e _ ρ₁ h t ω).1, (q.2 t).2, add_smul, Finset.sum_add_distrib, sum_one, -zsmul_eq_mul]
  refine ⟨this.mono (fun _ _ o => funext fun t => by simpa only [a] using congrArg Prod.fst (congrFun o t)) (funOf_refl _), fun r => ?_⟩
  have a' : ∀ t ω, tf N ρ₂ h j t ω = (Z ω (ρ₂ j t) + Z ω (ρ j t)).val := fun t ω => by simp [(e _ ρ₂ h t ω).1, r t, add_smul, Finset.sum_add_distrib, sum_one, -zsmul_eq_mul]
  simpa only [a, a'] using this
theorem indep_spareCopy {u} (d : IsPowerInCellRange (c := c) N) (i : Injective p) (q : ∀ α, (p α).2 < b ∧ (p α).2 ∈ X) (e : ∀ᶠ j in c.UU, m j ∣ N j ∧ u true j = (m j : ℤ)) (a) :
    ∀ᶠ j in c.UU, Indep (fun ω t => tf N (ra c p) (sh c X (sp b a) u) j t ω / m j) (outsideResidues N (ra c (spreadRow b a p)) j) :=
  (ind_dn (ρ₂ := ra c p) d (inj (spareRow_injective i fun α => (q α).1)) (by
    filter_upwards [e, shift_apply_spareCopy (c := c) (X := X) (u := u) (fun α => (q α).1) (fun α => (q α).1) a a, big c fun α => (p α).2, big c fun α => (spreadRow b a p α).2] with j e o l₁ l₂
    exact ⟨e.1, fun t => ⟨fun t' => ⟨(o true t t').1, (o true t t').1⟩, by rw [sh_row (l₁ t) (l₂ t), if_pos (q t).2, e.2]⟩⟩)).mono fun _ o => o.1
variable (c) in
def Okf (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) : Prop := ∀ α, ∀ᶠ j in c.UU, (∀ y, |e j α y| ≤ c.LP 1 j) ∧ FunOf (f j α) (zv c j) ∧ ∀ ω, |f j α ω| ≤ c.LP 8 j
theorem rows_atomShift_admissible (s : IsSmallMatrixFamily h) : Okf c (rw' ρ B h) (ng N ρ B h') := fun α => (s.2.and (atomShift_eventually_funOf_and_abs_le (N := N) (ρ := ρ) (B := B) (h := h'))).mono fun _ q => ⟨q.1 _, q.2 α⟩
theorem Okf.sm {e : c.Fm σ} {f} (q : Okf c e f) (i : ∀ᶠ j in c.UU, LinearIndependent ℤ (e j)) : c.Sm' e f := have q := eventually_all.2 q
  ⟨Rc.Adm.ad ⟨0, q.mono fun j q => ⟨_, fun α => dependsOn_funOf (coordinateVector_dependsOn_names j) (q α).2.1, fun s _ => column_name_notMem_names j s⟩⟩, by
  filter_upwards [i, q, N_bd (c := c)] with j i q o
  exact ⟨i, fun α => ⟨fun y => ((q α).1 y).trans (Nat.cast_le.2 (LP_le o.1 (by omega))), (q α).2.2⟩⟩⟩
theorem dig {T T' w u : ℕ} (d : w ∣ u) : T / w = T' / w ↔ T % u / w = T' % u / w ∧ T / u = T' / u := by
  obtain ⟨q, rfl⟩ := d
  simp only [Nat.mod_mul_right_div_self, ← Nat.div_div_eq_div_mul]
  exact ⟨fun e => by simp [e], fun e => by rw [← Nat.mod_add_div (T / w) q, e.1, e.2, Nat.mod_add_div]⟩
theorem nz_F (F : ℕ → σ → ℕ → ℕ) : NonzeroVariableCondition c (fun j ω α => F j α (tf N ρ h j α ω)) ∧ nrm (pp v fun j ω α => F j α (tf N ρ h j α ω)) ^ 2 ≤ card σ * (4 * c.lam : ℕ) :=
  have q : ∀ j, FunOf (fun ω α => F j α (tf N ρ h j α ω)) fun ω α => tf N ρ h j α ω := fun _ _ _ e => funext fun α => congrArg _ (congrFun e α)
  ⟨NonzeroVariableCondition.fn rowForm_through_coordinateVector q, fn_lim q⟩
variable (H : c.Regs) (I : c.WindowInRange v)
include H I
theorem carrier_congr_of_rows_eq (s : IsSmallMatrixFamily h) (s' : IsSmallMatrixFamily h') (i : Inj ρ) (q : ∀ᶠ j in c.UU, ∀ t α, h t j (ρ j α) = h' t j (ρ j α)) : km v N ν ρ B h = km v N ν ρ B h' :=
  cellPoint_congr H I s i s' i (q.mono fun _ q α => ⟨fun _ => q _ α, rowForm_eq_of_row_eq (q _ α), rfl⟩)
theorem cellPoint_shift_of_notMem {u} (s : IsSmallMatrixFamily (sh c X f u)) (i : Injective p) (q : ∀ α, (p α).2 ∉ X) : km v N ν (ra c p) B (sh c X f u) = kw v N ν p B :=
  carrier_congr_of_rows_eq H I s sl_one (inj i) ((big c fun α => (p α).2).mono fun j o t α => by
    change (1 : RowCopyMatrix g δ _) _ + u t j • sf X f _ = _
    rw [shiftMatrix_row_eq_zero_of_notMem (o α) (q α), _root_.smul_zero, add_zero]; rfl)
theorem inner_boxSum_eq_norm_sq_of_funOf {e : c.Fm σ} {f} (s : c.Sm' e f) (a : NonzeroVariableCondition c Y) (a' : NonzeroVariableCondition c Y') (q : ∀ᶠ j in c.UU, FunOf (Y j) (Y' j)) :
    ip (pp v Y' ⊞₂ xa v e f) (pp v Y ⊞₂ xa v e f) = nrm (pp v Y ⊞₂ xa v e f) ^ 2 := by
  rw [((xa_perp H I s).prod (point_mem_convexHull a'.pv) (point_mem_convexHull a.pv) (sub_co _ rfl) (sub_co _ rfl)).2.1, parts_lemma124 a'.2 q, coneInner_self, (w_nrm H I s (point_mem_convexHull a.pv)).2, xa_nrm H I s]
theorem par_mean {e : c.Fm σ} {f} (s : c.Sm' e f) (a : NonzeroVariableCondition c Y) {V : ℕ → Vr Δ} {Θ : ℕ → ℕ → Type} {R : ∀ a, Vr (Θ a)} {C : ℝ} (o : ∀ a, NonzeroVariableCondition c (V a) ∧ nrm (pp v (V a)) ^ 2 ≤ C) (J : ℕ)
    (q : ∀ a < J, ∀ᶠ j in c.UU, Indep (V a j) (R a j) ∧ FunOf (Y j) (R a j) ∧ ∀ b < a, FunOf (V b j) (R a j)) :
    nrm (boxSum (fun a => pp v (pr2 Y (V a)) ⊞₂ xa v e f) J) ^ 2 ≤ J ^ 2 * nrm (pp v Y ⊞₂ xa v e f) ^ 2 + J * C := by
  rw [w_sum H I s fun b => point_mem_convexHull (a.pr (o b).1).pv, (w_nrm H I s (point_mem_convexHull a.pv)).2,
    boxSum_congr_of_lt₂ fun b l => (pt_indep a.2 (o b).1.2 ((q b l).mono fun _ q => (q.1.mono (funOf_refl _) q.2.1).symm)).2]
  linarith [pt_mean (S := c.K.S) (ι := P v) a.2 J (fun b => ⟨(o b).1.2, (o b).2⟩) q]
theorem drop {i₁ : σ₁ → σ} {i₂ : σ₂ → σ} (e : (Sum.elim i₁ i₂).Bijective) (d : IsPowerInCellRange (c := c) N) (i : Injective p) (q : ∀ α, (p α).2 < b) (o : ∀ x ∈ X, x < b)
    (q₁ : ∀ α, (p (i₁ α)).2 ∉ X) (q₂ : ∀ α, (p (i₂ α)).2 ∈ X) : InClosedConvexHull (fun a => km v N ν (ra c p) B (sh c X (sp b a) 1)) (kw v N (ν ∘ i₁) (p ∘ i₁) (B ∘ i₁)) := by
  have s := fun a => sh_sl (boundedMultiplier_one (c := c)) (spareCopy_notMem (a := a) o)
  have j₁ := i.comp (e.1.comp Sum.inl_injective)
  have j₂ := i.comp (e.1.comp Sum.inr_injective)
  have r : ∀ a, ∀ᶠ j in c.UU, Indep (ce N (ν ∘ i₂) (ra c (p ∘ i₂)) (sh c X (sp b a) 1) j) (outsideResidues N (ra c (spreadRow b a (p ∘ i₂))) j) := fun a =>
    (indep_spareCopy (m := 1) (u := 1) d j₂ (fun α => ⟨q _, q₂ α⟩) (.of_forall fun _ => ⟨one_dvd _, rfl⟩) a).mono fun j r => r.mono (fun _ _ e => funext fun α =>
      congrArg (· / _) (by simpa using congrFun e α)) (funOf_refl _)
  have z₁ := shift_apply_spareCopy (c := c) (X := X) (u := 1) (p := p ∘ i₁) (p' := p ∘ i₂) (fun _ => q _) fun _ => q _
  have z₂ := shift_apply_spareCopy (c := c) (X := X) (u := 1) (p := p ∘ i₂) (p' := p ∘ i₂) (fun _ => q _) fun _ => q _
  rw [funext fun a => (carrier_sum_of_bijective_of_indep H I e (s a) (inj i) (cellPoint_shift_of_notMem H I (s a) j₁ q₁).symm rfl (((r a).and ((z₁ a a).and (fn_out d))).mono fun j r =>
    (r.1.mono (funOf_refl _) (r.2.2 _ _ _ (fun α t => (r.2.1 _ α t).2.trans (if_neg fun m => q₁ α m.1)) fun α T => T / ν (i₁ α) j)).symm)).1]
  refine w_mean H I (fun J => Okf.sm (by rintro (α | α); exacts [rows_atomShift_admissible sl_one α, rows_atomShift_admissible (s α.1) α.2]) ?_) cell_variable_property (R := fun a => outsideResidues N (ra c (spreadRow b a (p ∘ i₂))))
    fun a => ⟨cell_variable_property, (nz_F fun j α T => T / ν (i₂ α) j).2, ?_⟩
  · filter_upwards [inj (c := c) j₁, eventually_all.2 fun a : Fin J => z₁ a a, eventually_all.2 fun a : Fin J × Fin J => z₂ a.1 a.2] with j i z₁ z₂
    exact linearIndependent_sumElim_one_rows (V := fun t : Fin J × {α // (B ∘ i₂) α} => ra c (spreadRow b t.1 (p ∘ i₂)) j t.2) (i.comp Subtype.val_injective) (fun t t' => (z₁ _ true _ _).1) one_ne_zero
      fun t t' => (z₂ (t.1, t'.1) false _ _).2.trans ((Classical.em (t = t')).elim (fun m => (if_pos (m ▸ ⟨q₂ _, rfl, rfl⟩)).trans (if_pos m).symm)
        fun n => (if_neg fun m => n (Prod.ext (Fin.ext m.2.1) (Subtype.ext (j₂ m.2.2)))).trans (if_neg n).symm)
  · filter_upwards [r a, z₁ a a, eventually_all.2 fun a' : Fin a => z₂ a' a, fn_out (ρ' := ra c (spreadRow b a (p ∘ i₂))) d] with j r z₁ z₂ F
    exact ⟨r, F _ _ _ (fun α t => one_apply_ne (z₁ true α t).1) fun α T => T / ν (i₁ α) j,
      fun a' l => F _ _ _ (fun α t => (z₂ ⟨a', l⟩ _ α t).2.trans (if_neg fun m => l.ne m.2.1)) fun α T => T / ν (i₂ α) j⟩
omit H I in
theorem rowForm_mod_of_powerInCellRange (d : IsPowerInCellRange (c := c) N) (d' : ∀ᶠ j in c.UU, N' j ∣ N j) : ∀ᶠ j in c.UU, ∀ α ω, tf N (ra c p) 1 j α ω % N' j = tf N' (ra c p) 1 j α ω ∧
    tf N (ra c p) (sh c X f (uN N')) j α ω % N' j = tf N' (ra c p) 1 j α ω := by
  filter_upwards [lev d, d', big c fun α => (p α).2, big c fun α => f (p α).2] with j ⟨_, Z, _, z, e⟩ d l₁ l₂ α ω
  refine ⟨by rw [transformedResidue_one, transformedResidue_one, Nat.mod_mod_of_dvd _ d], ?_⟩
  rw [transformedResidue_one, ← Nat.mod_mod_of_dvd (ZMod.val _) d, ← z, (e _ _ _ α ω).1, sh_row (l₁ α) (l₂ α)]
  refine ((mod_iff d).2 ⟨if (p α).2 ∈ X then Z ω (at' _ ((p α).1, f (p α).2)) else 0, ?_⟩).symm
  split_ifs <;> simp [add_smul, Finset.sum_add_distrib, sum_one, uN, -zsmul_eq_mul]
omit H I in
theorem rw_N : rw' ρ B (sh c X f (uN N')) = rw' ρ B 1 := funext₂ fun j α => by simp [rw', sh, uN]
theorem carrier_of_smaller_modulus (s : IsSmallMatrixFamily (sh c X f (uN N))) (d : IsPowerInCellRange (c := c) N) (i : Injective p) : km v N ν (ra c p) B (sh c X f (uN N)) = kw v N ν p B :=
  cellPoint_congr H I s (inj i) sl_one (inj i) ((rowForm_mod_of_powerInCellRange d (.of_forall fun _ => dvd_rfl)).mono fun j q α =>
    ⟨fun _ => by simp [sh, uN], funext fun ω => (Nat.mod_mod _ _).symm.trans (q α ω).2, rfl⟩)
theorem modn (d : IsPowerInCellRange (c := c) N) (d' : ∀ᶠ j in c.UU, N' j ∣ N j ∧ ∀ α, ν α j ∣ N' j) (i : Injective p) (q : ∀ α, (p α).2 < b ∧ (p α).2 ∈ X) :
    InClosedConvexHull (fun a => km v N ν (ra c p) B (sh c X (sp b a) (uN N'))) (kw v N' ν p B) := by
  have s := small_rows_atomShift (N := N') (B := B) (h' := 1) sl_one (inj (c := c) i)
  have V := fun a => nz_F (v := v) (N := N) (ρ := ra c p) (h := sh c X (sp b a) (uN N')) fun j _ T => T / N' j
  have t := fun a => rowForm_mod_of_powerInCellRange (p := p) (X := X) (f := sp b a) d (d'.mono fun _ d => d.1)
  have z := shift_apply_spareCopy (c := c) (X := X) (u := uN N') (fun α => (q α).1) fun α => (q α).1
  have e : ∀ a, km v N ν (ra c p) B (sh c X (sp b a) (uN N')) = pp v (pr2 (ce N' ν (ra c p) 1) fun j ω α => tf N (ra c p) (sh c X (sp b a) (uN N')) j α ω / N' j) ⊞₂
      xm v N' (ra c p) B 1 := fun a => by
    rw [km, xm, rw_N, xa_shift H I s (small_rows_atomShift sl_one (inj i)) cell_variable_property (((t a).and d').mono fun j ⟨t, d⟩ α ω ω' e => by
      have := ((dig (d.2 α)).1 (congrFun e α)).2
      have a₁ := Nat.mod_add_div (tf N (ra c p) (sh c X (sp b a) (uN N')) j α ω) (N' j)
      have a₂ := Nat.mod_add_div (tf N (ra c p) (sh c X (sp b a) (uN N')) j α ω') (N' j)
      rw [(t _ _).2] at a₁ a₂; rw [this] at a₁
      simp only [Pi.sub_apply, ng]; omega)]
    exact congrArg (· ⊞₂ _) (pt_congr small_cell₂ (((t a).and d').mono fun j ⟨t, d⟩ => ⟨fun ω ω' e => funext fun α => (dig (d.2 α)).2
      ⟨by rw [(t _ _).2, (t _ _).2]; exact congrFun (congrArg Prod.fst e :) α, congrFun (congrArg Prod.snd e :) α⟩, fun ω ω' e => Prod.ext
      (funext fun α => by simpa only [(t _ _).2, pair, ce] using ((dig (d.2 α)).1 (congrFun e α)).1) (funext fun α => ((dig (d.2 α)).1 (congrFun e α)).2)⟩))
  rw [funext e]
  refine inClosedConvexHull_of_bounds (fun a => (inner_boxSum_eq_norm_sq_of_funOf H I s cell_through_coordinateVector (NonzeroVariableCondition.pr cell_through_coordinateVector (V a).1) (.of_forall fun _ => funOf_fst _ _)).ge) fun J =>
    par_mean H I s cell_through_coordinateVector V J (R := fun a => outsideResidues N (ra c (spreadRow b a p))) fun a _ => ?_
  filter_upwards [indep_spareCopy (u := uN N') d i q (d'.mono fun _ d => ⟨d.1, rfl⟩) a, z a a, eventually_all.2 fun a' : Fin a => z a' a, fn_out (ρ' := ra c (spreadRow b a p)) d, t a] with j r z₁ z₂ F t
  exact ⟨r, by unfold ce; simpa only [(t _ _).1] using F _ _ 1 (fun α t => one_apply_ne (z₁ true α t).1) fun α T => T % N' j / ν α j,
    fun a' l => F _ _ _ (fun α t => (z₂ ⟨a', l⟩ _ α t).2.trans (if_neg fun m => l.ne m.2.1)) fun _ T => T / N' j⟩

end TranscendenceDegreeOne.E.Ca
