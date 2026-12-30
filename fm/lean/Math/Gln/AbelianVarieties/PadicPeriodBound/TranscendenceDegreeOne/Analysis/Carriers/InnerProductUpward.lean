import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.SmallerModulus
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.FullContainment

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
def νT (N μ R m : ℕ → ℕ) (t : TT g) : ℕ → ℕ := cond t.2 (μ * R) (N / m)
abbrev w0 (v : Win c.F) (N μ R m : ℕ → ℕ) (i : ℕ) (cp : TT g → ℕ) (B : Prop) := kw v N (fun q => νT N μ R m q.1) (pT g δ i i cp) fun q => q.1.2 = true ∧ B
abbrev w1 (v : Win c.F) (N μ R m : ℕ → ℕ) (i : ℕ) (cp : TT g → ℕ) (B : Prop) (x : ℕ) := kw v N (Sum.elim (fun q => νT N μ R m q.1) fun _ => μ)
  (Sum.elim (pT g δ i i cp) (p1 g δ (i + 1) (i + 1) x)) (Sum.elim (fun q => q.1.2 = true ∧ B) fun _ => B)
variable (c) in
abbrev shiftedModulusData (m : ℕ → ℕ) (i : ℕ) (cp : TT g → ℕ) (x : ℕ) := nS c (fun _ => ⟨i + 1, i + 1, x⟩) (fun t => ⟨i, i, cp t⟩) Φ.E⁻¹ m
theorem cellModulus_dvd_and_le {j} (o : 0 < N j) (q : μ j * R j * m j ∣ N j) (t : TT g) : νT N μ R m t j ∣ N j ∧ R j * μ j ≤ νT N μ R m t j := by
  obtain ⟨w, e⟩ := q
  rcases t with ⟨t, _ | _⟩
  · refine ⟨Nat.div_dvd_of_dvd ⟨μ j * R j * w, by rw [e]; ring⟩, (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero fun z => by simp [e, z] at o)).2 (Nat.le_of_dvd o ⟨w, by rw [e]; ring⟩)⟩
  · exact ⟨⟨_, e.trans (mul_assoc _ _ _)⟩, (mul_comm _ _).le⟩
theorem one_add_row {L : Type} [DecidableEq L] (n : Matrix L L ℤ) (r) : (1 + n) r = Pi.single r 1 + n r := congrArg (· + n r) (one_row r)
variable (H : c.Regs) (I : c.WindowInRange v) (Mo : More v) (d : IsPowerInCellRange (c := c) N)
include H I Mo d
omit Mo d in
theorem inner_carrier_eq_zero_of_indep (s : IsSmallMatrixFamily h) (li : ∀ᶠ j in c.UU, LinearIndependent ℤ (Sum.elim (rw' ρ B 1 j) (rw' ρ B h j))) (o : ∀ᶠ j in c.UU, Indep (ce N ν ρ 1 j) (ce N ν ρ h j)) :
    ip (km v N ν ρ B 1) (km v N ν ρ B h) = 0 := (w_join H I (e := fun j => Sum.elim (rw' ρ B 1 j) (rw' ρ B h j)) (f := fun j => Sum.elim (ng N ρ B 1 j) (ng N ρ B h j))
      (Okf.sm (by rintro (α | α); exacts [rows_atomShift_admissible sl_one α, rows_atomShift_admissible s α]) li) lr rfl rfl cell_variable_property cell_variable_property o).2
theorem dn_law (hi : i < 2 * δ) {cp : TT g → ℕ} (ci : Injective cp) (cx : ∀ t, cp t ≠ x) {B : Prop} (q : ∀ᶠ j in c.UU, μ j * R j * m j ∣ N j ∧ m j ∣ R j) (sm : Sml c m) (L : FrameInvariantSequenceCondition c R m)
    {w w'} (e : w = w0 v N μ R m i cp B) (e' : w' = matrixMovePoint v (fun _ j => 1 + shiftedModulusData c m i cp x j) w) :
    w' ∈ K₁ v ∧ ip w w' = 0 ∧ nrm (w1 v N μ R m i cp B x) ^ 2 = 2 * nrm w ^ 2 ∧ w ⊞₂ w' = w1 v N μ R m i cp B x := by
  have hi' : i < 2 * δ + 1 := by omega
  have ha : i + 1 < 2 * δ + 1 := by omega
  have j₀ := pT_inj (g := g) (δ := δ) (i := i) (a := i) ci
  have j₁ := sum_elim_injective_of_ne j₀ (p1_inj (i := i + 1) (a := i + 1) (x := x)) fun α _ => cx α.1
  have xb := successorIndex_bijective (g := g) hi' ha hi'
  have r : ∀ᶠ j in c.UU, (∀ α, shiftedModulusData c m i cp x j (ra c (pT g δ i i cp) j α) = Pi.single (ra c (p1 g δ _ _ x) j (xs hi' ha (α.2, α.1.1))) (cond α.1.2 (m j) 1 : ℕ)) ∧
      ∀ β, shiftedModulusData c m i cp x j (ra c (p1 g δ (i + 1) (i + 1) x) j β) = 0 := by
    filter_upwards [big c cp, c.J_top.eventually_gt_atTop x] with j l₁ l₂
    simp only [shiftedModulusData, nS, nil_one]
    exact ⟨fun α => (Finset.sum_apply _ _ _).trans ((Finset.sum_eq_single α.1 (fun t _ n => arrow_row_eq_zero_of_ne (l₁ _) (l₁ t) (ci.ne n.symm)) (by simp)).trans
      (arrowMatrix_row_eq_single _ _ (fall_single_vecMul_inv_apply hi' ha hi' c.E_unit _ (α.2, α.1.1)))), fun β => (Finset.sum_apply _ _ _).trans (Finset.sum_eq_zero fun t _ => arrow_row_eq_zero_of_ne l₂ (l₁ t) (cx t).symm)⟩
  have k : IsSmallAgainstCells N (Sum.elim (fun q => νT N μ R m q.1) fun _ => μ) (ra c (Sum.elim (pT g δ i i cp) (p1 g δ (i + 1) (i + 1) x))) (Sum.elim (fun q => q.1.2 = true ∧ B) fun _ => B)
      (shiftedModulusData c m i cp x) := ⟨d, by
    filter_upwards [r, q, nilpotentShift_mul_self_eq_zero_and_abs_lt (U := Φ.E⁻¹) (z := fun _ => ⟨i + 1, i + 1, x⟩) (z' := fun t => ⟨i, i, cp t⟩) (fun t _ => cx t) sm, pos_N d] with j r q o p
    have R0 : 0 < R j := Nat.pos_of_ne_zero fun z => by simp [z, p.ne'] at q
    refine ⟨o.1, o.2, ?_⟩
    rintro (α | β)
    · refine ⟨(cellModulus_dvd_and_le p q.1 _).1, fun y n => ?_⟩
      have t := congrFun (r.1 α) y
      obtain rfl : y = _ := by_contra fun z => n (t.trans (Pi.single_eq_of_ne z _))
      refine ⟨.inr _, rfl, ((congrArg (|·| * _) (t.trans (Pi.single_eq_same _ _))).trans_le ?_).trans (Nat.cast_le.2 (cellModulus_dvd_and_le p q.1 _).2), And.right⟩
      rw [Nat.abs_cast]
      exact_mod_cast Nat.mul_le_mul_right _ (by cases α.1.2; exacts [R0, Nat.le_of_dvd R0 q.2])
    · exact ⟨(dvd_mul_of_dvd_left (dvd_mul_right _ _) _).trans q.1, fun y n => (n (congrFun (r.2 β) y)).elim⟩⟩
  have t : w1 v N μ R m i cp B x = w ⊞₂ k1 v N μ (i + 1) (i + 1) x B ∧ ip w (k1 v N μ (i + 1) (i + 1) x B) = 0 := by rw [e]; exact rowCarrier_sum_elim_and_inner_eq_zero H I j₁
  have f := (carrierMove_carrier_one H I Mo k.sl (inj j₁)).trans (cellPoint_one_add_eq H I k (inj j₁))
  have n : nrm (k1 v N μ (i + 1) (i + 1) x B) ^ 2 = nrm w ^ 2 := by
    rw [e, norm_sq_carrier_eq H I sl_one (inj p1_inj), norm_sq_carrier_eq H I sl_one (inj j₀), cell_comparison_of_powerInCellRange d p1_inj j₀ L (card (ShapedRows g δ i i × Fin (g + g))) (ν' := fun q => νT N μ R m q.1) ((q.and (pos_N d)).mono fun j ⟨q, p⟩ =>
      ⟨fun _ => (dvd_mul_of_dvd_left (dvd_mul_right _ _) _).trans q.1, fun α => (cellModulus_dvd_and_le p q.1 _).1, ?_⟩), card_eq_nat_card, card_eq_nat_card, Nat.card_eq_of_bijective (β := {_β : ShapedRows g δ (i + 1) (i + 1) // B})
      (fun α : {α : TT g × ShapedRows g δ i i // α.1.2 = true ∧ B} => ⟨xs hi' ha (α.1.2, α.1.1.1), α.2.2⟩) ⟨fun α β e => have e := Prod.ext_iff.1 (xb.1 (congrArg Subtype.val e))
        Subtype.ext (Prod.ext (Prod.ext e.2 (α.2.1.trans β.2.1.symm)) e.1), fun β => let ⟨α, e⟩ := xb.2 β.1; ⟨⟨((α.2, true), α.1), rfl, β.2⟩, Subtype.ext e⟩⟩]
    have z : (μ j : ℝ) ≠ 0 ∧ (R j : ℝ) ≠ 0 ∧ (m j : ℝ) ≠ 0 := by simpa [and_assoc, not_or] using (Nat.pos_of_dvd_of_pos q.1 p).ne'
    have p' : (N j : ℝ) ≠ 0 := by positivity
    simp only [sum_prod_type, Fintype.sum_bool, νT, cond, Finset.sum_const, Finset.card_univ, ← card_of_bijective xb, card_prod, nsmul_eq_mul, Pi.mul_apply, Pi.div_apply,
      Nat.cast_mul, Nat.cast_div ((dvd_mul_left _ _).trans q.1) z.2.2, Real.log_div, Real.log_mul, ne_eq, z, p', not_false_eq_true, mul_eq_zero, div_eq_zero_iff, or_self]
    ring
  have e₁ : w' = km v N (fun q => νT N μ R m q.1) (ra c (pT g δ i i cp)) (fun q => q.1.2 = true ∧ B) fun _ j => 1 + shiftedModulusData c m i cp x j := by rw [e', e]; exact carrierMove_carrier_one H I Mo k.sl (inj j₀)
  have o : ip w w' = 0 := by
    rw [e₁, e]
    have ne : ∀ᶠ j in c.UU, ∀ α β, ra c (pT g δ i i cp) j α ≠ ra c (p1 g δ (i + 1) (i + 1) x) j β := (inj (c := c) j₁).mono fun j i α β => i.ne (Sum.inl_ne_inr (a := α) (b := β))
    refine inner_carrier_eq_zero_of_indep H I k.sl ?_ ?_
    · filter_upwards [r, ne, inj (c := c) j₀, inj (c := c) (p1_inj (g := g) (δ := δ) (i := i + 1) (a := i + 1) (x := x)), sm 0] with j r ne i₀ i₁ s
      refine linearIndependent_sumElim_one_rows (V := fun α => ra c (p1 g δ _ _ x) j (xs hi' ha (α.1.2, α.1.1.1))) (m := m j) (i₀.comp Subtype.val_injective) (fun _ _ => ne _ _) (by simp [s.1.ne']) fun α β => ?_
      rw [rw', one_add_row, r.1, Pi.add_apply, Pi.single_eq_of_ne (ne _ _).symm, zero_add, α.2.1, Pi.single_apply]
      exact @if_congr _ _ _ _ (_) _ _ _ _ ⟨fun e => have e := Prod.ext_iff.1 (xb.1 (i₁ e)); Subtype.ext (Prod.ext (Prod.ext e.2.symm (α.2.1.trans β.2.1.symm)) e.1.symm), fun e => e ▸ rfl⟩ rfl rfl
    · filter_upwards [ind_dn (h := fun _ j => 1 + shiftedModulusData c m i cp x j) (ρ := ra c (p1 g δ _ _ x ∘ xs hi' ha)) (ρ₁ := fun j t => ra c (pT g δ i i cp) j ((t.2, true), t.1))
        (ρ₂ := fun j t => ra c (pT g δ i i cp) j ((t.2, false), t.1)) d (inj (p1_inj.comp xb.1)) ((r.and (ne.and q)).mono fun j ⟨r, ne, q⟩ => ⟨(dvd_mul_left _ _).trans q.1,
          fun t => ⟨fun _ => ⟨ne _ _, ne _ _⟩, by rw [one_add_row, r.1]; rfl⟩⟩), r, ne, q, fn_out (ρ' := ra c (p1 g δ _ _ x ∘ xs hi' ha)) d] with j z r ne q F
      refine Indep.symm ((z.2 fun t => by rw [one_add_row, r.1]; rfl).mono (fun ω ω' e => funext fun ⟨⟨b, t⟩, α⟩ => ?_)
        (F _ (ra c (pT g δ i i cp)) 1 (fun α t => one_apply_ne (ne _ _)) fun α T => T / νT N μ R m α.1 j))
      cases t
      exacts [(congrArg Prod.snd (congrFun e (α, b)) :), ((dig (dvd_mul_of_dvd_right q.2 _)).1 (congrArg Prod.fst (congrFun e (α, b)) :)).2]
  have io := carrierMove_isometry (v := v) k.sl.1
  have n₁ : nrm (w1 v N μ R m i cp B x) ^ 2 = 2 * nrm w ^ 2 := by rw [t.1, nrm_box_sq, t.2, n]; ring
  have a : ip (w1 v N μ R m i cp B x) w = nrm w ^ 2 := by rw [t.1, coneInner_comm, HadamardCones.inner_box_self₄, t.2, add_zero]
  have a' : ip (w1 v N μ R m i cp B x) w' = nrm w ^ 2 := by rw [← a, ← io.cone_inner_map_map _ w, e']; exact congrArg (ip · _) f.symm
  refine ⟨e₁ ▸ cellPoint_mem₂ H I k.sl (inj j₀), o, n₁, eq_of_sq ?_⟩
  rw [nrm_box_sq, o, coneInner_comm, show nrm w' = nrm w from e' ▸ io.nrm_eq _]
  linarith [coneInner_box_superadditive (w1 v N μ R m i cp B x) w w']
omit H I Mo d in
abbrev upwardIndexFamily (g δ i a i' a' x J : ℕ) (cp : ℕ × TT g → ℕ) := Sum.elim (p1 g δ i' a' x) (pT g δ i a fun t : Fin J × TT g => cp (t.1, t.2))
omit H I Mo d in
abbrev wU (v : Win c.F) (N μ' μ : ℕ → ℕ) (i a i' a' x J : ℕ) (cp : ℕ × TT g → ℕ) := kw v N (Sum.elim (fun _ => μ') fun _ => μ) (upwardIndexFamily g δ i a i' a' x J cp) (Sum.elim (fun _ => True) fun _ => True)
omit H I Mo d in
theorem upwardPosition_injective {i' a' J} {cp : ℕ × TT g → ℕ} (ci : Injective cp) (cx : ∀ t, cp t ≠ x) : Injective (upwardIndexFamily g δ i a i' a' x J cp) :=
  sum_elim_injective_of_ne p1_inj (pT_inj fun _ _ e => have e := Prod.ext_iff.1 (ci e); Prod.ext (Fin.ext e.1) e.2) fun _ _ => (cx _).symm
theorem up_law {i' a' J} {μ' : ℕ → ℕ} {U : Mx g ℤ} {φ : ShapedRows g δ i' a' → ShapedRows g δ i a × Fin (g + g)} (φi : Injective φ)
    (φe : ∀ b m β (α : ShapedRows g δ i a), fl Φ.E (Pi.single b m ᵥ* U) β.1 α.1 = if α = (φ β).1 then if b = (φ β).2 then m else 0 else 0)
    {cp : ℕ × TT g → ℕ} (ci : Injective cp) (cx : ∀ t, cp t ≠ x) (q : ∀ᶠ j in c.UU, μ' j = R j * μ j ∧ μ' j ∣ N j ∧ m j ∣ R j ∧ m j ∣ μ j) (sm : Sml c m) (L : FrameInvariantSequenceCondition c R m)
    {w : ℕ → c.S.X (P v)} (e : ∀ b, w b = matrixMovePoint v (fun _ j => 1 + nS c (fun t => ⟨i, a, cp (b, t)⟩) (fun _ => ⟨i', a', x⟩) U m j) (wU v N 1 μ i a i' a' x J cp)) :
    (∀ b < J, w b ∈ K₁ v) ∧ nrm (boxSum w J) ^ 2 ≤ J ^ 2 * nrm (wU v N μ' μ i a i' a' x J cp) ^ 2 + J * (card (ShapedRows g δ i' a') * (4 * c.lam : ℕ)) := by
  have j₁ := upwardPosition_injective (g := g) (δ := δ) (i := i) (a := a) (i' := i') (a' := a') (J := J) ci cx
  set n := fun b => nS c (fun t => ⟨i, a, cp (b, t)⟩) (fun _ => ⟨i', a', x⟩) U m
  let z := fun b (t : ShapedRows g δ i' a' × Bool) => (((φ t.1).1.1, cp (b, (φ t.1).2, t.2)) : LetterRow g δ × ℕ)
  have zi : ∀ b b' t t', z b t = z b' t' → b = b' ∧ t = t' := fun b b' t t' e => by
    have := ci (congrArg Prod.snd e :); simp only [Prod.mk.injEq] at this
    exact ⟨this.1, Prod.ext (φi (Prod.ext (Subtype.ext (congrArg Prod.fst e :)) this.2.1)) this.2.2⟩
  have r : ∀ b j β, n b j (ra c (p1 g δ i' a' x) j β) = Pi.single (ra c (z b) j (β, true)) (m j : ℤ) + Pi.single (ra c (z b) j (β, false)) 1 := fun b j β => by
    simp only [n, nS, nil_one]
    refine (Finset.sum_apply _ _ _).trans ((Finset.sum_congr rfl fun t _ => arrowMatrix_row_eq_single _ β (φe _ _ β)).trans ?_)
    rw [sum_prod_type, Finset.sum_eq_single (φ β).2 (fun t _ o => by simp [o]) (by simp)]
    simp [z]
  have ne : ∀ b b', ∀ᶠ j in c.UU, ∀ t, (∀ β, ra c (p1 g δ i' a' x) j β ≠ ra c (z b) j t) ∧ ∀ t', ra c (z b') j t' = ra c (z b) j t → b' = b ∧ t' = t := fun b b' => by
    filter_upwards [big c fun t => (z b t).2, big c fun t => (z b' t).2, c.J_top.eventually_gt_atTop x] with j l₁ l₂ l₃ t
    exact ⟨fun β e => cx _ (congrArg Prod.snd ((at_inj (l₁ t) l₃).1 e) :).symm, fun t' e => zi _ _ _ _ ((at_inj (l₁ t) (l₂ t')).1 e)⟩
  have dv : ∀ᶠ j in c.UU, m j * μ j ∣ N j := q.mono fun j q => (Nat.mul_dvd_mul_right q.2.2.1 _).trans (q.1 ▸ q.2.1)
  have k : ∀ b < J, IsSmallAgainstCells N (Sum.elim (fun _ => m * μ) fun _ => μ) (ra c (upwardIndexFamily g δ i a i' a' x J cp)) (Sum.elim (fun _ => True) fun _ => True) (n b) := fun b l => ⟨d, by
    filter_upwards [dv, nilpotentShift_mul_self_eq_zero_and_abs_lt (U := U) (z := fun t => ⟨i, a, cp (b, t)⟩) (z' := fun _ => ⟨i', a', x⟩) (fun _ t => (cx _).symm) sm, ne b b, sm 0,
      big c fun α => (upwardIndexFamily g δ i a i' a' x J cp α).2, c.J_top.eventually_gt_atTop x] with j q o ne s l₁ l₂
    refine ⟨o.1, o.2, ?_⟩
    rintro (β | α)
    · refine ⟨q, fun y u' => ?_⟩
      have t := congrFun (r b j β) y
      have n' : ra c (z b) j (β, true) ≠ ra c (z b) j (β, false) := fun e => by simpa using ((ne _).2 _ e).2
      obtain ⟨u, rfl⟩ : ∃ u, y = ra c (z b) j (β, u) := by_contra fun o => u' (t.trans (by simp [not_exists.1 o]))
      refine ⟨.inr ((⟨b, l⟩, (φ β).2, u), (φ β).1), rfl, (congrArg (|·| * _) t).trans_le ?_, id⟩
      cases u <;> simp [n', n'.symm]
      exact_mod_cast Nat.le_mul_of_pos_left _ s.1
    · refine ⟨(dvd_mul_left _ _).trans q, fun y u => (u ?_).elim⟩
      simp only [n, nS, nil_one, Matrix.sum_apply]
      exact Finset.sum_eq_zero fun t _ => congrFun (arrow_row_eq_zero_of_ne (y' := ⟨i', a', x⟩) (l₁ (.inr α)) l₂ (cx _)) y⟩
  have V := fun b => nz_F (v := v) (N := N) (ρ := ra c (p1 g δ i' a' x)) (h := fun _ j => 1 + n b j) fun j _ T => T % (m j * μ j)
  have e₁ := fun b l => (e b).trans (carrierMove_carrier_one H I Mo (k b l).sl (inj j₁))
  refine ⟨fun b l => e₁ b l ▸ cellPoint_mem₂ H I (k b l).sl (inj j₁), ?_⟩
  have n₁ : nrm (wU v N (m * μ) μ i a i' a' x J cp) ^ 2 = nrm (wU v N μ' μ i a i' a' x J cp) ^ 2 := by
    rw [norm_sq_carrier_eq H I sl_one (inj j₁), norm_sq_carrier_eq H I sl_one (inj j₁), cell_comparison_of_powerInCellRange d j₁ j₁ L (card (ShapedRows g δ i' a')) (ν' := Sum.elim (fun _ => μ') fun _ => μ) ((q.and (dv.and (pos_N d))).mono fun j ⟨q, u, p⟩ =>
      ⟨by rintro (_ | _); exacts [u, (dvd_mul_left _ _).trans u], by rintro (_ | _); exacts [q.2.1, (dvd_mul_left _ _).trans u], ?_⟩)]
    have z : (R j : ℝ) ≠ 0 ∧ (μ j : ℝ) ≠ 0 := by simpa [q.1, not_or] using (Nat.pos_of_dvd_of_pos q.2.1 p).ne'
    have z' : (m j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (Nat.pos_of_dvd_of_pos u p).ne')
    have p' : (N j : ℝ) ≠ 0 := by positivity
    simp only [sum_sum_type, Sum.elim_inl, Sum.elim_inr, q.1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Pi.mul_apply,
      Nat.cast_mul, Real.log_div, Real.log_mul, ne_eq, z, z', p', not_false_eq_true, mul_eq_zero, or_self]
    ring
  have e₂ : ∀ b < J, w b = _ := fun b l => (e₁ b l).trans (Eq.trans (by
    refine congrArg₂ (· ⊞₂ ·) (pt_congr small_cell₂ (.of_forall fun j => ⟨fun ω ω' e => funext ?_, fun ω ω' e => Prod.ext (funext ?_) (funext fun β =>
      (Nat.div_one _).symm.trans (((dig (one_dvd (m j * μ j))).1 (congrFun e (.inl β))).1.trans (Nat.div_one _)))⟩)) rfl
    · rintro (β | α)
      exacts [(dig (one_dvd (m j * μ j))).2 ⟨congrArg (· / 1) (congrFun (congrArg Prod.snd e :) β), congrFun (congrArg Prod.fst e :) (.inl β)⟩, congrFun (congrArg Prod.fst e :) (.inr α)]
    · rintro (β | α)
      exacts [((dig (one_dvd (m j * μ j))).1 (congrFun e (.inl β))).2, congrFun e (.inr α)]) (carrier_cell_pair_of_close H I (k b l) (inj j₁) (V b).1))
  rw [boxSum_congr_of_lt₂ e₂, ← n₁]
  refine par_mean H I (small_rows_atomShift sl_one (inj j₁)) cell_through_coordinateVector V J (R := fun b => pr2 (outsideResidues N (ra c (z b))) (ce N (fun _ => μ) (ra c (z b)) 1)) fun b _ => ?_
  filter_upwards [lev d, ne b b, eventually_all.2 fun b' : Fin b => ne b b', fn_out (ρ' := ra c (z b)) d, dv, q] with j ⟨_, Z, u, y, t⟩ ne ne' F dv q
  refine ⟨(indep_up (unif_inst' u) (fun _ _ e => ((ne _).2 _ e).2) dv fun β => ⟨_, fun ⟨t, e⟩ => (ne t).1 β e.symm⟩).mono (fun ω ω' e => funext fun β => ?_)
    fun ω ω' e => Prod.ext (funext fun x => ?_) (funext fun ⟨β, s⟩ => ?_), fun ω ω' e => funext fun α => ?_, fun b' l ω ω' e => F _ _ _ (fun β s => ?_) (fun _ T => T % (m j * μ j)) ω ω' (congrArg Prod.fst e :)⟩
  · simpa [(t _ _ _ β _).1, one_add_row, r, add_smul, Finset.sum_add_distrib, sum_one, add_assoc, -zsmul_eq_mul, -Matrix.add_apply] using congrFun e β
  · exact (y _ _).symm.trans ((congrArg ZMod.val (congrFun (congrArg Prod.fst e :) x)).trans (y _ _))
  · have := congrFun (congrArg Prod.snd e :) β
    simp only [pair, ce, (t _ _ 1 _ _).2]
    cases s
    exacts [((dig q.2.2.2).1 (congrArg Prod.snd this :)).2, (congrArg Prod.fst this :)]
  · by_cases o : ra c (upwardIndexFamily g δ i a i' a' x J cp) j α ∈ Set.range (ra c (z b) j)
    · obtain ⟨s, o⟩ := o
      rcases α with β | α
      exacts [((ne s).1 β o.symm).elim, by simpa only [pair, ce, transformedResidue_one, o, Sum.elim_inr] using congrFun (congrArg Prod.snd e :) s]
    · simp only [ce, transformedResidue_one]; exact congrArg (· / _) (congrFun (congrArg Prod.fst e :) ⟨_, o⟩)
  · rw [one_add_row, r, Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne ((ne s).1 β).symm, Pi.single_eq_of_ne fun o => l.ne ((ne' ⟨b', l⟩ s).2 _ o.symm).1,
      Pi.single_eq_of_ne fun o => l.ne ((ne' ⟨b', l⟩ s).2 _ o.symm).1]; rfl
omit Mo d in
theorem inner_upward_eq_norm_sq {i' a' J} {μ' : ℕ → ℕ} {cp : ℕ × TT g → ℕ} (ci : Injective cp) (cx : ∀ t, cp t ≠ x) :
    ip (wU v N 1 μ i a i' a' x J cp) (wU v N μ' μ i a i' a' x J cp) = nrm (wU v N μ' μ i a i' a' x J cp) ^ 2 :=
  inner_boxSum_eq_norm_sq_of_funOf H I (small_rows_atomShift sl_one (inj (upwardPosition_injective ci cx))) cell_through_coordinateVector cell_through_coordinateVector (.of_forall fun j ω ω' e => funext (by
    rintro (β | α); exacts [((dig (one_dvd (μ' j))).1 (congrFun e (.inl β))).2, congrFun e (.inr α)]))

end TranscendenceDegreeOne.E.Ca
