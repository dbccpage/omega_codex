import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.ExtensionAndOrthogonality
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.RowLemmas

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetTheory (NameSampleSpace Ren coord variableMap₂ Loc Indep FunOf pair finsetBoxSum)
open JetModuleSystems MumfordTateTateForms.LG Classical Cx JetTheory.FiniteVariables Function
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
section
variable {ν R : Type} [Fintype ν] [DecidableEq ν] [CommRing R] {X Y : Set ν} {a a' h : Matrix ν ν R}
def PreservesBlocks₃ (X : Set ν) (a : Matrix ν ν R) : Prop := ∀ r r', a r r' ≠ 0 → (r ∈ X ↔ r' ∈ X)
theorem preservesBlocks_iff_commute : PreservesBlocks₃ X a ↔ Commute a (diagonal fun r => if r ∈ X then 1 else 0) := by
  simp only [Commute, SemiconjBy, ← Matrix.ext_iff, mul_diagonal, diagonal_mul]
  refine forall₂_congr fun r r' => ?_
  by_cases p : r ∈ X <;> by_cases q : r' ∈ X <;> simp [p, q, eq_comm (a := (0 : R))]
theorem PreservesBlocks₃.inv (p : PreservesBlocks₃ X a) (e : a * a' = 1) : PreservesBlocks₃ X a' := preservesBlocks_iff_commute.2 (Commute.units_inv_left (u := ⟨a, a', e, mul_eq_one_comm.1 e⟩) (preservesBlocks_iff_commute.1 p) :)
theorem Pat.cj (p : Pat X Y h) (e : a * a' = 1) (s : PreservesBlocks₃ X a) (s' : PreservesBlocks₃ Y a') : Pat X Y (a * h * a') :=
  ⟨((IsUnit.of_mul_eq_one _ e).mul p.1).mul (.of_mul_eq_one _ (mul_eq_one_comm.1 e)), fun r r' n => by
    rw [show a * h * a' - 1 = a * (h - 1) * a' by rw [mul_sub, sub_mul, mul_one, e]] at n
    obtain ⟨_, u, w⟩ := ne_mul n
    obtain ⟨_, u, u'⟩ := ne_mul u
    exact ⟨(s _ _ u).2 (p.2 _ _ u').1, (s' _ _ w).1 (p.2 _ _ u').2⟩⟩
theorem span_desc {K L : Type} [Field K] [Field L] [Algebra K L] {S : Set (Matrix ν ν K)} {t : Matrix ν ν K}
    (m : t.map (algebraMap K L) ∈ Submodule.span L {s | ∃ θ ∈ S, s = θ.map (algebraMap K L)}) : t ∈ Submodule.span K S := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap K L).injective)
  have q : ∀ (r : L) (θ : Matrix ν ν K), (r • θ.map (algebraMap K L)).map φ = φ r • θ := fun r θ => by
    ext y x; simp only [map_apply, Matrix.smul_apply, smul_eq_mul]; rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have := Submodule.span_induction (p := fun s _ => ∀ r : L, (r • s).map φ ∈ Submodule.span K S) (by
      rintro _ ⟨θ, o, rfl⟩ r; rw [q]; exact Submodule.smul_mem _ _ (Submodule.subset_span o))
    (fun r => by rw [_root_.smul_zero, Matrix.map_zero _ φ.map_zero]; exact zero_mem _)
    (fun s t _ _ a b r => by rw [smul_add, Matrix.map_add _ φ.map_add]; exact add_mem (a r) (b r)) (fun r s _ a r' => by rw [smul_smul]; exact a _) m 1
  rwa [q, show φ 1 = 1 by simpa using LinearMap.congr_fun e 1, _root_.one_smul] at this
theorem dt_add {σ : Type} [Fintype σ] {N : ℕ} [NeZero N] (Z S : NameSampleSpace → σ → ZMod N) {m : σ → ℕ} (d : ∀ α, m α ∣ N) : Dt (5 ^ card σ)
    (fun ω => (fun α => (Z ω α).val / m α, S ω)) fun ω => (fun α => (Z ω α + S ω α).val / m α, fun α => ((Z ω α + S ω α).val - (Z ω α).val : ℤ)) := by
  have p := fun α => Nat.pos_of_dvd_of_pos (d α) (NeZero.pos N)
  have := dt_lin (fun ω => Sum.elim (Z ω) (S ω)) (fromCols (1 : Matrix σ σ ℤ) 1) (M := Sum.elim m 1) (c := 2) d (fun α => by
    have := p α
    simp [one_apply, apply_ite abs]; omega) (by rintro (α | α); exacts [p α, one_pos])
  have e : ∀ ω α, ((fromCols (1 : Matrix σ σ ℤ) 1).map (↑) *ᵥ Sum.elim (Z ω) (S ω)) α = Z ω α + S ω α := fun ω α => by simp [mulVec, dotProduct, one_apply]
  have e' : ∀ ω α, (fromCols (1 : Matrix σ σ ℤ) 1 *ᵥ fun r => ((Sum.elim (Z ω) (S ω) r).val : ℤ)) α = (Z ω α).val + (S ω α).val := fun ω α => by
    simp [mulVec, dotProduct, one_apply]
  refine (((this.mono_left (ker_le_ker fun ω ω' o => funext ?_)).pair (Det.of_le (ker_le_ker (g := S) fun _ _ o => congrArg Prod.snd o))).mono_right
    (ker_le_ker fun ω ω' o => Prod.ext (funext fun α => ?_) (funext fun α => ?_))).mono (mul_one _).le
  · rintro (α | α)
    exacts [congrFun (congrArg Prod.fst o) α, congrArg (fun x => (x.2 α).val / 1) o]
  · simpa only [cell, e] using congrFun (congrArg (·.1.1) o) α
  · have a := congrFun (congrArg (·.1.2) o) α
    have b : S ω α = S ω' α := congrFun (congrArg Prod.snd o) α
    simp only [e, e', b] at a ⊢; linarith
end
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {v : Win c.F} {σ : Type} [Fintype σ] {N : ℕ → ℕ} {ν : σ → ℕ → ℕ} {ρ : ∀ j, σ → c.LevelRowIndex j} {B : σ → Prop}
  {X Y : ∀ j, Set (c.LevelRowIndex j)}
variable (X Y ν ρ B N) in
def Ful : Prop := IsPowerInCellRange (c := c) N ∧ Inj ρ ∧ ∀ᶠ j in c.UU, ∀ α, ν α j ∣ N j ∧ (ρ j α ∈ X j → ∀ y ∈ Y j, y ∉ X j ∧ ∃ β, ρ j β = y ∧ ν β j = 1 ∧ B β)
variable (H : c.Regs) (I : c.WindowInRange v) (F : Ful N ν ρ B X Y)
include H I F
theorem full_rename_of_pattern {h : ∀ j, LevelMatrix₂ c j (c.Zn j)} (p : ∀ j, Pat (X j) (Y j) (h j)) :
    c.S.ren (ι := P v) (fun j => c.π j (PeriodBoundGradedLattices.unitOrOne₂ (.lin (h j)))⁻¹) (km v N ν ρ B 1) = km v N ν ρ B 1 := by
  let m : ∀ j, LevelMatrix₂ c j ℤ := fun j => (h j - 1).map fun z => (z.val : ℤ)
  let h' : c.IntegralMapPair := fun _ j => 1 + m j
  rw [rename_carrier_of_rowForm_eq H I F.2.1 (h := h') _ (.of_forall fun j α ω => by
    obtain ⟨ξ, e⟩ := coordinateVector_unit_action_eq_mulVec_add j (PeriodBoundGradedLattices.unitOrOne₂ (.lin (h j))) ω
    rw [transformedResidue_one, e, coe_toUnit_of_isUnit ((p j).1.map _), tf, show zc (h' true j) = h j by
      ext r r'; simp only [h', m, zc, map_apply, Matrix.add_apply, Matrix.sub_apply, one_apply, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]; split_ifs <;> simp]
    simp [Aff.lin])]
  have o₁ : ∀ {L : Type} (F : {α // B α} → L → ℤ) α, F α = ∑ γ, (1 : Matrix _ _ ℤ) α γ • F γ := fun F α => by simp [one_apply]
  refine w_eqv H I (small_rows_atomShift sl_one F.2.1) (small_rows_atomShift sl_one F.2.1) 1 (small_rows_atomShift sl_one F.2.1) (.of_forall fun j α => ⟨o₁ _ α, o₁ _ α⟩)
    (U := pr2 (ce N ν ρ 1) (pr2 (ce N ν ρ h') fun j ω α => (tf N ρ h' j α ω - tf N ρ 1 j α ω : ℤ)))
    ((NonzeroVariableCondition.pr cell_through_coordinateVector <| NonzeroVariableCondition.pr cell_through_coordinateVector (((rowForm_through_coordinateVector (N := N) (ρ := ρ) (h := 1)).pr (rowForm_through_coordinateVector (N := N) (ρ := ρ) (h := h'))).fn fun j ω ω' e => funext fun α => by
      have a : tf N ρ 1 j α ω = tf N ρ 1 j α ω' := congrFun (congrArg Prod.fst e :) α
      have b : tf N ρ h' j α ω = tf N ρ h' j α ω' := congrFun (congrArg Prod.snd e :) α
      simp only [a, b]))).pv (m := 1 * 5 ^ card σ) ?_
  filter_upwards [lev F.1, F.2.2] with j ⟨_, Z, _, _, e⟩ q
  let S : NameSampleSpace → σ → ZMod (N j) := fun ω α => ∑ y, m j (ρ j α) y • Z ω y
  have z : ∀ r y, m j r y ≠ 0 → r ∈ X j ∧ y ∈ Y j := fun r y o => (p j).2 r y fun w => o (by simp only [m, map_apply, w]; simp)
  have e₁ : ∀ α ω, tf N ρ 1 j α ω = (Z ω (ρ j α)).val := fun α ω => (e _ ρ 1 α ω).2
  have e₂ : ∀ α ω, tf N ρ h' j α ω = (Z ω (ρ j α) + S ω α).val := fun α ω => by
    rw [(e _ ρ h' α ω).1]; simp [h', S, one_apply, add_mul, Finset.sum_add_distrib]
  have s : ∀ ω ω', (∀ β, ν β j = 1 → ρ j β ∉ X j → Z ω (ρ j β) = Z ω' (ρ j β)) → S ω = S ω' := fun ω ω' o => funext fun α => Finset.sum_congr rfl fun y _ => by
    by_cases w : m j (ρ j α) y = 0
    · rw [w, _root_.zero_smul, _root_.zero_smul]
    · obtain ⟨a, β, rfl, b, -⟩ := (q α).2 (z _ _ w).1 y (z _ _ w).2
      rw [o β b a]
  have s₀ : ∀ ω β, ρ j β ∉ X j → S ω β = 0 := fun ω β o => Finset.sum_eq_zero fun y _ => by rw [by_contra fun w => o (z _ y w).1, _root_.zero_smul]
  have s₁ : FunOf S (ce N ν ρ 1 j) := fun ω ω' o => s _ _ fun β b _ => ZMod.val_injective _ (by simpa only [ce, e₁, b, Nat.div_one] using congrFun o β)
  have s₂ : FunOf S (ce N ν ρ h' j) := fun ω ω' o => s _ _ fun β b a => ZMod.val_injective _ (by
    simpa only [ce, e₂, b, Nat.div_one, s₀ _ _ a, add_zero] using congrFun o β)
  refine ⟨⟨funOf_fst _ _, (Det.of_le le_rfl).pair (((dt_add (fun ω α => Z ω (ρ j α)) S fun α => (q α).1).mono_left (ker_le_ker fun ω ω' o =>
      Prod.ext (funext fun α => by simpa only [ce, e₁] using congrFun o α) (s₁ _ _ o))).mono_right (ker_le_ker fun ω ω' o => ?_))⟩,
    ⟨fun _ _ o => congrArg (·.2.1) o, ((Det.of_le le_rfl).pair ((dt_add (fun ω α => Z ω (ρ j α) + S ω α) (-S) fun α => (q α).1).mono_left (ker_le_ker fun ω ω' o =>
      Prod.ext (funext fun α => by simpa only [ce, e₂] using congrFun o α) (congrArg Neg.neg (s₂ _ _ o))))).mono_right (ker_le_ker fun ω ω' o => ?_)⟩, fun α ω ω' o => ?_⟩
  · exact Prod.ext (funext fun α => by simpa only [pair, ce, e₂] using congrFun (congrArg Prod.fst o) α)
      (funext fun α => by simpa only [pair, e₁, e₂] using congrFun (congrArg Prod.snd o) α)
  · refine Prod.ext (funext fun α => by simpa only [pair, ce, e₁, Pi.neg_apply, add_neg_cancel_right] using congrFun (congrArg (·.2.1) o) α)
      (Prod.ext (congrArg Prod.fst o :) (funext fun α => ?_))
    have := congrFun (congrArg (·.2.2) o) α
    simp only [pair, e₁, e₂, Pi.neg_apply, add_neg_cancel_right] at this ⊢; linarith
  · have := congrFun (congrArg (·.2.2) o) α.1
    simp only [pair, Pi.sub_apply, ng] at this ⊢; linarith
theorem full_op_of_pattern (Mo : More v) {t : ∀ j, LevelMatrix₂ c j K} (p : ∀ j, Pat (X j) (Y j) (t j)) :
    c.S.op (ι := P v) (κ := P v) (fun j => tq v j (.lin (t j))) (km v N ν ρ B 1) = km v N ν ρ B 1 := by
  obtain ⟨O, f, e⟩ := Mo.one
  have u := fun j => (p j).1.map (Aff.lin (C := c.toRc.Co j))
  have Q := Mo.unit O (fun j => Aff.map (f j).toRingHom (.lin (t j))) (.of_forall fun j => (u j).map _)
  let f₀ : ℕ → {α // B α} → NameSampleSpace → ℤ := fun j α => if ν α j = 1 then 0 else ng N ρ B 1 j α
  have s : c.Sm' (rw' ρ B 1) f₀ := small_of_bounded_function sl_one F.2.1 ((atomShift_eventually_funOf_and_abs_le (N := N) (ρ := ρ) (B := B) (h := 1)).mono fun j a α => by
    simp only [f₀]; split_ifs; exacts [⟨fun _ _ _ => rfl, fun _ => by simp⟩, a α])
  refine (operator_laws.cp_iso _).1.injective ((e (fun j => .lin (t j)) _ (.of_forall u)).2.symm.trans ?_)
  rw [km, xm, xa_shift H I s (small_rows_atomShift sl_one F.2.1) cell_variable_property (.of_forall fun j α ω ω' o => by
    have := congrFun o α
    simp only [f₀, ce] at this ⊢; split_ifs with b
    · simpa [ng, b] using this
    · simp)]
  refine xa_op Q (fun r m => (H.hon v I _ r m _ _ s).2.span O _ Q ?_) small_cell₂
  filter_upwards [F.2.2, (sl_one (c := c)).2] with j q b α
  refine ⟨fun y => (b _ y).trans_eq (by simp [Rc.LP]), by simp [Aff.map, Aff.lin], ?_⟩
  simp only [row_one, single_one_vecMul]
  rw [← Finset.univ_sum_single (Matrix.row _ _)]
  refine Submodule.sum_mem _ fun y _ => ?_
  change (Pi.single y (((t j).map (f j).toRingHom - 1) (ρ j α) y) : c.LevelRowIndex j → O.𝔞 j) ∈ _
  by_cases w : ((t j).map (f j).toRingHom - 1) (ρ j α) y = 0
  · rw [w, Pi.single_zero]; exact zero_mem _
  · obtain ⟨-, β, rfl, o, o'⟩ := (q α).2 (((p j).map _).2 _ _ w).1 y (((p j).map _).2 _ _ w).2
    rw [show ∀ u : O.𝔞 j, (Pi.single (ρ j β) u : c.LevelRowIndex j → _) = u • Pi.single (ρ j β) 1 from fun u => by ext; simp [Pi.single_apply]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨β, o'⟩, if_pos o, rfl⟩)
theorem full_fixed₂ (Mo : More v) {μ : ExponentialSizeIndexSets c.b} : Fxd (ν := μ) X Y (c.S.cp 1 (ind c.S (km v N ν ρ B 1))) := fun h t p => by
  have a := op_ind (fun j => .lin (h j)) (quasiInvertible_of_isUnit (ι := P v) (θ := fun j => tq v j (.lin (t j))) (.of_forall fun j => isUnit_affineActionMatrix ((p j).2.1.map _))) (km v N ν ρ B 1)
  rw [full_rename_of_pattern H I F fun j => (p j).1, full_op_of_pattern H I F Mo fun j => (p j).2] at a
  exact (operator_on_copy_one (quasiInvertible_of_isUnit (ι := FrameProductIndex v) (θ := fun j => pq v (h j) (t j)) (.of_forall fun j => isUnit_shear_matrix_of_isUnit _ (p j).2.1)) _).trans (congrArg _ a)

end TranscendenceDegreeOne.E.Ca
