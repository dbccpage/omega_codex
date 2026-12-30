import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.ConjugateMoves
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.EquivalentSums
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part01

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetTheory (NameSampleSpace Ren coord variableMap₂ Loc Indep FunOf pair finsetBoxSum)
open JetModuleSystems MumfordTateTateForms.LG Classical Cx
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
open JetTheory.FiniteVariables Function
variable {v : Win c.F} {σ σ' σ₁ σ₂ : Type} [Fintype σ] [Fintype σ'] [Fintype σ₁] [Fintype σ₂] {Γ Δ : ℕ → Type} {Y : Vr Γ} {Y' : Vr Δ} {N : ℕ → ℕ}
  {ν ν' : σ → ℕ → ℕ} {ρ : ∀ j, σ → c.LevelRowIndex j} {B : σ → Prop} {h h' : c.IntegralMapPair}
open JetTheory (nm)
variable (c) in
def zv (j : ℕ) (ω : NameSampleSpace) : c.LevelRowIndex j → c.Zn j := fun y => c.LetterResidueMap j y ω
abbrev zc {j : ℕ} (a : Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) ℤ) : Matrix (c.LevelRowIndex j) (c.LevelRowIndex j) (c.Zn j) := a.map (↑)
def tf (N : ℕ → ℕ) (ρ : ∀ j, σ → c.LevelRowIndex j) (h : c.IntegralMapPair) (j : ℕ) (α : σ) (ω : NameSampleSpace) : ℕ := ((zc (h true j) *ᵥ zv c j ω) (ρ j α)).val % N j
def ce (N : ℕ → ℕ) (ν : σ → ℕ → ℕ) (ρ : ∀ j, σ → c.LevelRowIndex j) (h : c.IntegralMapPair) : Vr fun _ => σ → ℕ := fun j ω α => tf N ρ h j α ω / ν α j
abbrev rw' (ρ : ∀ j, σ → c.LevelRowIndex j) (B : σ → Prop) (h : c.IntegralMapPair) : c.Fm {α // B α} := fun j α => h false j (ρ j α)
abbrev ng (N : ℕ → ℕ) (ρ : ∀ j, σ → c.LevelRowIndex j) (B : σ → Prop) (h : c.IntegralMapPair) : ℕ → {α // B α} → NameSampleSpace → ℤ := fun j α ω => -(tf N ρ h j α ω : ℤ)
abbrev xm (v : Win c.F) (N : ℕ → ℕ) (ρ : ∀ j, σ → c.LevelRowIndex j) (B : σ → Prop) (h : c.IntegralMapPair) : c.S.X (P v) := xa v (rw' ρ B h) (ng N ρ B h)
def km (v : Win c.F) (N : ℕ → ℕ) (ν : σ → ℕ → ℕ) (ρ : ∀ j, σ → c.LevelRowIndex j) (B : σ → Prop) (h : c.IntegralMapPair) : c.S.X (P v) := pp v (ce N ν ρ h) ⊞₂ xm v N ρ B h
def matrixMovePoint (v : Win c.F) (h : c.IntegralMapPair) (w : c.S.X (P v)) : c.S.X (P v) := c.S.op (ι := P v) (κ := P v) (fun j => tq v j (.lin ((h false j).map (↑))))
  (c.S.ren (fun j => c.π j (PeriodBoundGradedLattices.unitOrOne₂ (.lin ((h true j).map (↑))))⁻¹) w)
def IsSmallMatrixFamily (h : c.IntegralMapPair) : Prop := IntegralMapPairCondition h ∧ ∀ᶠ j in c.UU, ∀ x y, |h false j x y| ≤ c.LP 1 j
abbrev Inj (ρ : ∀ j, σ → c.LevelRowIndex j) : Prop := ∀ᶠ j in c.UU, Injective (ρ j)
variable (c) in
def NonzeroVariableCondition (Y : Vr Γ) : Prop := (∀ j, FunOf (Y j) (zv c j)) ∧ (ut c.toRc).Sm Y
variable (c) in
def nms (j : ℕ) : Finset Name := Finset.univ.image fun e => nm (l ^ c.ν j) (c.nl j (.inl e))
theorem coordinateVector_dependsOn_names (j) : DependsOn (zv c j) (nms c j : Set Name) := fun _ _ e => funext fun y => by
  simp only [zv, LetterResidueMap, coord, e _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ y)))]
theorem col_ne (j) (s : c.Co j) (e) : nm (c.μ s.1 j) (c.nc j s) ≠ nm (l ^ c.ν j) (c.nl j (.inl e)) := fun q => c.nl_ne_nc j _ s (congrArg Prod.snd q).symm
theorem column_name_notMem_names (j) (s : c.Co j) : nm (c.μ s.1 j) (c.nc j s) ∉ nms c j := fun m => let ⟨e, _, q⟩ := Finset.mem_image.1 m; col_ne j s e q.symm
theorem coordinateVector_isLocal (j) : Loc (zv c j) := ⟨_, coordinateVector_dependsOn_names j⟩
theorem NonzeroVariableCondition.pv (a : NonzeroVariableCondition c Y) : c.Pv Y := ⟨fun j => (coordinateVector_isLocal j).funOf (a.1 j), a.2.choose, 0, a.2.choose_spec.mono fun j q =>
  ⟨q.2, _, dependsOn_funOf (coordinateVector_dependsOn_names j) (a.1 j), fun s _ => column_name_notMem_names j s⟩⟩
theorem NonzeroVariableCondition.pr (a : NonzeroVariableCondition c Y) (b : NonzeroVariableCondition c Y') : NonzeroVariableCondition c (pr2 Y Y') := ⟨fun j _ _ e => Prod.ext (a.1 j _ _ e) (b.1 j _ _ e), a.2.pair b.2⟩
theorem NonzeroVariableCondition.fn (a : NonzeroVariableCondition c Y) (f : ∀ j, FunOf (Y' j) (Y j)) : NonzeroVariableCondition c Y' := ⟨fun j _ _ e => f j _ _ (a.1 j _ _ e), a.2.mono (.of_forall f)⟩
theorem N_bd : ∀ᶠ j in c.UU, 2 ≤ c.LP 1 j ∧ c.LP 2 j ≤ l ^ c.ν j ∧ l ^ c.ν j ≤ c.LP 4 j := by
  filter_upwards [c.ν_eq, c.Q_top.eventually_ge_atTop 2] with j a q
  exact ⟨q.trans (Nat.le_self_pow (by have := c.lam_ge; omega) _), (Nat.pow_le_pow_iff_left two_ne_zero).1 (by
    rw [← pow_mul, ← pow_mul, mul_comm (c.ν j)]; exact (Nat.pow_le_pow_right (by omega) (by omega)).trans a.1), a.2.1.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩
theorem LP_le {j i i'} (a : 2 ≤ c.LP 1 j) (b : i ≤ i') : c.LP i j ≤ c.LP i' j :=
  Nat.pow_le_pow_right (Nat.pos_of_ne_zero fun o => by have := c.lam_ge; simp [Rc.LP, o, show c.lam ≠ 0 by omega] at a) (Nat.mul_le_mul_right _ b)
theorem coordinateVector_eventually_uniform : ∀ᶠ j in c.UU, JetTheory.Unif (zv c j) := (N_bd (c := c)).mono fun j a =>
  unif_inst' (JetTheory.unif_coord (a.1.trans ((LP_le a.1 (by omega)).trans a.2.1)) (Embedding.inl.trans (c.nl j)))
theorem log_N : ∀ᶠ j in c.UU, Real.log (l ^ c.ν j : ℕ) ≤ (4 * c.lam : ℕ) * c.lg j := (N_bd (c := c)).mono fun j a =>
  (Real.log_le_log (Nat.cast_pos.2 (NeZero.pos _)) (Nat.cast_le.2 a.2.2)).trans_eq (by rw [Nat.cast_pow, Real.log_pow]; rfl)
theorem rowForm_through_coordinateVector : NonzeroVariableCondition c fun j ω α => tf N ρ h j α ω := NonzeroVariableCondition.fn (Y := fun j ω α => (zc (h true j) *ᵥ zv c j ω) (ρ j α)) ⟨fun _ _ _ e => by simp only [e],
  Ut.sm_card (C := card σ * (4 * c.lam : ℕ)) (log_N.mono fun j a => ⟨(coordinateVector_isLocal (c := c) j).funOf fun _ _ e => by simp only [e], by
    rw [card_fun, ZMod.card, Nat.cast_pow (l ^ _), Real.log_pow, mul_assoc]; gcongr; exact a⟩)⟩ fun _ _ _ e => funext fun α => by simp only [tf, congrFun e α]
theorem cell_through_coordinateVector : NonzeroVariableCondition c (ce N ν ρ h) := (rowForm_through_coordinateVector (N := N) (ρ := ρ) (h := h)).fn fun _ _ _ e => funext fun α => by simp only [ce, congrFun e α]
theorem small_cell₂ : (ut c.toRc).Sm (ce N ν ρ h) := (cell_through_coordinateVector (N := N) (ν := ν) (ρ := ρ) (h := h)).2
theorem cell_variable_property : c.Pv (ce N ν ρ h) := (cell_through_coordinateVector (N := N) (ν := ν) (ρ := ρ) (h := h)).pv
theorem transformedResidue_le_pow (j α ω) : tf N ρ h j α ω ≤ l ^ c.ν j := (Nat.mod_le _ _).trans (ZMod.val_lt _).le
theorem small_of_bounded_function (s : IsSmallMatrixFamily h) (i : Inj ρ) {f : ℕ → {α // B α} → NameSampleSpace → ℤ} (q : ∀ᶠ j in c.UU, ∀ α, FunOf (f j α) (zv c j) ∧ ∀ ω, |f j α ω| ≤ c.LP 8 j) :
    c.Sm' (rw' ρ B h) f := ⟨Rc.Adm.ad ⟨0, q.mono fun j q => ⟨_, fun α => dependsOn_funOf (coordinateVector_dependsOn_names j) (q α).1, fun s _ => column_name_notMem_names j s⟩⟩, by
  filter_upwards [s.1, s.2, i, q, N_bd (c := c)] with j a b i q o
  exact ⟨(linearIndependent_rows_of_isUnit (a false).1).comp _ (i.comp Subtype.val_injective),
    fun α => ⟨fun y => (b _ y).trans (Nat.cast_le.2 (LP_le o.1 (by omega))), (q α).2⟩⟩⟩
theorem atomShift_eventually_funOf_and_abs_le : ∀ᶠ j in c.UU, ∀ α, FunOf (ng N ρ B h j α) (zv c j) ∧ ∀ ω, |ng N ρ B h j α ω| ≤ c.LP 8 j := (N_bd (c := c)).mono fun j o α =>
  ⟨fun _ _ e => by simp only [ng, tf, e], fun ω => by
    rw [abs_neg, Nat.abs_cast]; exact Nat.cast_le.2 ((transformedResidue_le_pow j _ ω).trans (o.2.2.trans (LP_le o.1 (by omega))))⟩
theorem small_rows_atomShift (s : IsSmallMatrixFamily h) (i : Inj ρ) : c.Sm' (rw' ρ B h) (ng N ρ B h') := small_of_bounded_function s i atomShift_eventually_funOf_and_abs_le
theorem sl_of (q : ∀ᶠ j in c.UU, ∀ t, IsUnit (h t j) ∧ ∀ x y, |h t j x y| ≤ cond t (l ^ c.ν j) (c.LP 1 j)) : IsSmallMatrixFamily h :=
  ⟨(q.and (N_bd (c := c))).mono fun j ⟨q, o⟩ t => ⟨(q t).1, fun x y => ((q t).2 x y).trans (by
    have : l ^ c.ν j ≤ l ^ (2 * c.ν j) := Nat.pow_le_pow_right c.std.1.pos (by omega)
    have := (LP_le o.1 (show 1 ≤ 2 by omega)).trans o.2.1
    cases t <;> simp only [cond] <;> norm_cast; omega)⟩, q.mono fun j q => (q false).2⟩
theorem bd_one : ∀ᶠ j in c.UU, ∀ t, (c.LP 1 j : ℤ) ≤ cond t (l ^ c.ν j) (c.LP 1 j) ∧ (2 : ℤ) ≤ c.LP 1 j := (N_bd (c := c)).mono fun j o t => by
  have := (LP_le o.1 (show 1 ≤ 2 by omega)).trans o.2.1
  refine ⟨?_, by exact_mod_cast o.1⟩
  cases t <;> simp only [cond] <;> norm_cast
theorem sl_one : IsSmallMatrixFamily (1 : c.IntegralMapPair) := sl_of ((bd_one (c := c)).mono fun j o t => ⟨isUnit_one, fun x y => le_trans (by
  have := (o t).2; simp only [Pi.one_apply, one_apply]; split_ifs <;> simp only [abs_one, abs_zero] <;> omega) (o t).1⟩)
theorem coordinateVector_unit_action_eq_mulVec_add (j) (u : (c.AffineMapsAtLevel j)ˣ) (ω) : ∃ ξ, zv c j ((c.π j u).1 ω) = u.1.a *ᵥ zv c j ω + u.1.b *ᵥ ξ := ⟨_, (c.π_eq j u ω).1⟩
theorem transformedResidue_one (j α ω) : tf N ρ 1 j α ω = (zv c j ω (ρ j α)).val % N j := by simp [tf, zc]
variable (H : c.Regs) (I : c.WindowInRange v)
include H I
theorem rename_boxSum_of_small {e : c.Fm σ} {f f' : ℕ → σ → NameSampleSpace → ℤ} (s : c.Sm' e f) (s' : c.Sm' e f') (p : (ut c.toRc).Sm Y) (u : ∀ j, (c.AffineMapsAtLevel j)ˣ)
    (q : ∀ᶠ j in c.UU, (fun α => f j α ∘ (c.π j (u j)).1) = f' j) :
    c.S.ren (ι := P v) (fun j => c.π j (u j)⁻¹) (pp v Y ⊞₂ xa v e f) = pp v (fun j => Y j ∘ (c.π j (u j)).1) ⊞₂ xa v e f' := by
  have t : c.Sm' e fun j α => f j α ∘ (c.π j (u j)).1 := let ⟨⟨b, i, a⟩, d⟩ := s'
    ⟨⟨b, i, (a.and q).mono fun j a => by simpa only [← a.2] using a.1⟩, (d.and q).mono fun j a => by simpa only [← a.2] using a.1⟩
  have r : ∀ j, ⇑(c.π j (u j)⁻¹).1.symm = (c.π j (u j)).1 := fun j => by rw [map_inv]; rfl
  refine ((c.K.S.rename_iso _).box _ _).trans (congrArg₂ _ ((ren_pt p _).trans (congrArg _ (funext fun j => congrArg (Y j ∘ ·) (r j)))) ?_)
  refine (rename_atomPoint H I s (fun j s => funext fun ω => ?_) (by simpa only [r] using t.1)).trans (by simpa only [r] using xa_congr H I s' t (q.mono fun _ a => ⟨rfl, a⟩))
  simp only [Rc.ξ, JetTheory.iv, coord, Function.comp, (c.π_eq j _ ω).2 _ (col_ne j s)]
theorem cellPoint_mem₂ (s : IsSmallMatrixFamily h) (i : Inj ρ) : km v N ν ρ B h ∈ K₁ v := (c.isCone_boundCone _ _).box
  (c.g.toGlobalLocalConeSystem.par_mem _ _ _ (c.heightBound_admissible _) ((small_cell₂ (N := N) (ν := ν) (ρ := ρ) (h := h)).smU fun _ _ => 1).par) (xa_mem H I (small_rows_atomShift s i))
theorem cellPoint_congr {ρ' : ∀ j, σ → c.LevelRowIndex j} (s : IsSmallMatrixFamily h) (i : Inj ρ) (s' : IsSmallMatrixFamily h') (i' : Inj ρ') (q : ∀ᶠ j in c.UU, ∀ α, (B α → h false j (ρ j α) = h' false j (ρ' j α)) ∧
    tf N ρ h j α = tf N ρ' h' j α ∧ ν α j = ν' α j) : km v N ν ρ B h = km v N ν' ρ' B h' := by
  have a : pp v (ce N ν ρ h) = pp v (ce N ν' ρ' h') := (pt_congr small_cell₂ (q.mono fun j q => by
    rw [show ce N ν ρ h j = ce N ν' ρ' h' j from funext₂ fun ω α => by simp only [ce, (q α).2]]; exact ⟨funOf_refl _, funOf_refl _⟩))
  have b : xm v N ρ B h = xm v N ρ' B h' := xa_congr H I (small_rows_atomShift s' i') (small_rows_atomShift s i) (q.mono fun j q => ⟨funext fun α => (q α).1 α.2, funext₂ fun α ω => by simp only [ng, (q α).2]⟩)
  rw [km, km, a, b]
omit H I in
theorem point_congr_of_eventually_eq {Y' : Vr Γ} (p : (ut c.toRc).Sm Y) (e : ∀ᶠ j in c.UU, Y' j = Y j) : pp v Y' = pp v Y :=
  (pt_congr p (e.mono fun j e => by rw [e]; exact ⟨funOf_refl _, funOf_refl _⟩)).symm
omit H I in
theorem row_one {S : Type} [CommRing S] (j α) : (fun y => ((rw' ρ B 1 j α y : ℤ) : S)) = Pi.single (ρ j α) 1 := funext fun y => by simp [rw', one_apply, Pi.single_apply, eq_comm]
theorem rename_carrier_of_rowForm_eq (i : Inj ρ) (u : ∀ j, (c.AffineMapsAtLevel j)ˣ) (e : ∀ᶠ j in c.UU, ∀ α ω, tf N ρ 1 j α ((c.π j (u j)).1 ω) = tf N ρ h j α ω) :
    c.S.ren (ι := P v) (fun j => c.π j (u j)⁻¹) (km v N ν ρ B 1) = pp v (ce N ν ρ h) ⊞₂ xa v (rw' ρ B 1) (ng N ρ B h) := by
  have a : pp v (fun j => ce N ν ρ 1 j ∘ (c.π j (u j)).1) = pp v (ce N ν ρ h) := point_congr_of_eventually_eq small_cell₂ (e.mono fun j e => funext₂ fun ω α => congrArg (· / ν α j) (e α ω))
  rw [← a]
  exact rename_boxSum_of_small H I (small_rows_atomShift sl_one i) (small_rows_atomShift (N := N) (h' := h) sl_one i) small_cell₂ u (e.mono fun j e => funext₂ fun α ω => congrArg (fun x : ℕ => -(x : ℤ)) (e α ω))
theorem cellPoint_fixed_of_identity_rows (i : Inj ρ) : (∀ u : ∀ j, (c.AffineMapsAtLevel j)ˣ, (∀ᶠ j in c.UU, ∀ α, (u j).1.a (ρ j α) = Pi.single (ρ j α) 1 ∧ (u j).1.b (ρ j α) = 0) →
    c.S.ren (ι := P v) (fun j => c.π j (u j)⁻¹) (km v N ν ρ B 1) = km v N ν ρ B 1) ∧ ∀ (o : c.CommutativeCoefficients₂ fun _ => K) (u : ∀ j, c.LevelAffineMap j (o.𝔞 j)),
    IsQuasiIsomorphism₂ (o.on (M := P v) fun j => tq v j (u j)) → (∀ᶠ j in c.UU, ∀ α, (u j).a (ρ j α) = Pi.single (ρ j α) 1 ∧ (u j).b (ρ j α) = 0) →
    c.S.op (o.on (M := P v) fun j => tq v j (u j)) (c.S.cp 1 (km v N ν ρ B 1)) = c.S.cp 1 (km v N ν ρ B 1) := by
  refine ⟨fun u d => rename_carrier_of_rowForm_eq H I i u (d.mono fun j d α ω => ?_), fun o u a d => xa_aff H I (small_rows_atomShift sl_one i) (small_rows_atomShift sl_one i) o u a (d.mono fun j d α => ?_) small_cell₂⟩
  · obtain ⟨ξ, e⟩ := coordinateVector_unit_action_eq_mulVec_add j (u j) ω
    simp only [transformedResidue_one, e, Pi.add_apply, mulVec, d α]; simp
  · simp only [row_one, single_one_vecMul]
    exact d α
theorem carrier_on_finset_of_copies {x : Finset ℕ} (i : Inj ρ) (q : ∀ᶠ j in c.UU, ∀ α, ∃ a ∈ x, (ρ j α).2 = Fin.ofNat _ a) : DependsOnlyOnCopies v x (km v N ν ρ B 1) := by
  have t : ∀ {R C : Type} [CommRing R] {j} {u : Aff (c.LevelRowIndex j) C R}, Id' x u → (∀ α, ∃ a ∈ x, (ρ j α).2 = Fin.ofNat _ a) → ∀ α,
      u.a (ρ j α) = Pi.single (ρ j α) 1 ∧ u.b (ρ j α) = 0 := fun d q α => let ⟨a, m, e⟩ := q α; by simpa only [← e] using d (ρ _ α).1 a m
  exact ⟨fun u d => (cellPoint_fixed_of_identity_rows H I i).1 u ((d.and q).mono fun _ d => t d.1 d.2), fun o u a d => (cellPoint_fixed_of_identity_rows H I i).2 o u a ((d.and q).mono fun _ d => t d.1 d.2)⟩
omit H I in
theorem carrierMove_isometry (s : IntegralMapPairCondition h) : Iso (matrixMovePoint v h) := (c.K.S.op_iso _ (quasiInvertible_of_unit_family s)).comp (c.K.S.rename_iso _)
theorem carrierMove_carrier_one (M : More v) (s : IsSmallMatrixFamily h) (i : Inj ρ) : matrixMovePoint v h (km v N ν ρ B 1) = km v N ν ρ B h := by
  obtain ⟨o, f, a⟩ := M.one
  have e : ∀ᶠ j in c.UU, ∀ α ω, tf N ρ 1 j α ((c.π j (PeriodBoundGradedLattices.unitOrOne₂ (.lin (zc (h true j))))).1 ω) = tf N ρ h j α ω := s.1.mono fun j d α ω => by
    obtain ⟨ξ, e⟩ := coordinateVector_unit_action_eq_mulVec_add j (PeriodBoundGradedLattices.unitOrOne₂ (.lin (zc (h true j)))) ω
    rw [transformedResidue_one, e, coe_toUnit_of_isUnit (lin_unit (d true).1)]; simp [tf, Aff.lin]
  refine (c.K.S.cp_iso (ν := o.ν) 1).1.injective ((a _ _ (s.1.mono fun j a => lin_unit (a false).1)).2.symm.trans ?_)
  rw [rename_carrier_of_rowForm_eq H I i _ e]
  refine xa_aff H I (small_rows_atomShift sl_one i) (small_rows_atomShift s i) o _ (M.unit o _ (s.1.mono fun j a => (lin_unit (a false).1).map _)) (.of_forall fun j α => ?_) small_cell₂
  simp only [row_one, single_one_vecMul]
  exact ⟨funext fun y => by simp [Aff.map, Aff.lin], funext fun y => by simp [Aff.map, Aff.lin]⟩

end TranscendenceDegreeOne.E.Ca
