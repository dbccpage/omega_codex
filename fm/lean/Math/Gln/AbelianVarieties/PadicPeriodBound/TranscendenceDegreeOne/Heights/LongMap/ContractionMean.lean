import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.LongMap.ContractionCarriers
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.LongMap.ContractionSymmetry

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
variable {v : Win c.F} {σ τ : Type} [Fintype σ] [Fintype τ] {Γ : ℕ → Type} {Y : Vr Γ} {N M R R' s μ : ℕ → ℕ}
  {ν : σ → ℕ → ℕ} {ρ : ∀ j, σ → c.LevelRowIndex j} {B : σ → Prop} {h h' : c.IntegralMapPair} {i a x x' : ℕ} {e : BoxSides c.b c.V} {w : c.S.X (P v)}
abbrev pY (g δ x : ℕ) (f : ContractionIndex g δ) : LetterRow g δ × ℕ := ((contractionCarrierOf f).1, x)
theorem contraction_positions_injective : Injective (pY g δ x) := p1_inj.comp contractionIndex_bijective.1
theorem sum_elim_positions_injective (o : x ≠ x') : Injective (Sum.elim (p1 g δ 0 δ x) (pY g δ x')) := sum_elim_injective_of_ne p1_inj contraction_positions_injective fun _ _ => o
abbrev hZ (c : Cx A Φ K l k δ Ax) (x x' : ℕ) : c.IntegralMapPair := fun _ j => 1 + zn (c.J j) Φ.E x x'
def vZ (c : Cx A Φ K l k δ Ax) (N μ : ℕ → ℕ) (x x' j : ℕ) (ω : NameSampleSpace) (α : ShapedRows g δ 0 δ) : ℕ := tf N (ra c (p1 g δ 0 δ x)) (hZ c x x') j α ω % μ j
theorem at_ne {p q : LetterRow g δ × ℕ} (o : p.2 ≠ q.2) : ∀ᶠ j in c.UU, at' (c.J j) p ≠ at' (c.J j) q := by
  filter_upwards [c.J_top.eventually_gt_atTop p.2, c.J_top.eventually_gt_atTop q.2] with j a b e
  exact o (congrArg Prod.snd ((at_inj b a).1 e))
variable (d : IsPowerInCellRange (c := c) N) (q : ∀ᶠ j in c.UU, μ j ∣ N j)
include d
theorem eventually_funOf_of_forall_ne {p : σ → LetterRow g δ × ℕ} (o : ∀ α, (p α).2 ≠ x') : ∀ᶠ j in c.UU, FunOf (ce N ν (ra c p) 1 j) (outsideResidues N (ra c (pY g δ x')) j) := by
  filter_upwards [fn_out (ρ' := ra c (pY g δ x')) d, eventually_all.2 fun α => eventually_all.2 fun f => at_ne (c := c) (q := pY g δ x' f) (o α)] with j F t
  exact F _ _ 1 (fun α f => one_apply_ne (t α f)) fun α T => T / ν α j
theorem eventually_funOf_of_ne_of_ne {y} (o : x ≠ x') (o' : y ≠ x') : ∀ᶠ j in c.UU, FunOf (vZ c N μ x y j) (outsideResidues N (ra c (pY g δ x')) j) := by
  filter_upwards [fn_out (ρ' := ra c (pY g δ x')) d, eventually_all.2 fun α => eventually_all.2 fun f => at_ne (c := c) (p := p1 g δ 0 δ x α) (q := pY g δ x' f) o,
    eventually_all.2 fun α => eventually_all.2 fun f => at_ne (c := c) (p := pY g δ x' α) (q := pY g δ y f) o'.symm] with j F t t'
  refine F _ (ra c (p1 g δ 0 δ x)) (hZ c x y) (fun α f => ?_) fun α T => T % μ j
  rw [hZ, Matrix.add_apply, one_apply_ne (t α f), zero_add]
  exact by_contra fun u => let ⟨f', e⟩ := (eq_of_contraction_entry_ne_zero u).2; t' f f' e
include q
theorem contraction_eventually_indep (o : x ≠ x') : ∀ᶠ j in c.UU, Indep (pr2 (ce N (fun _ => μ) (ra c (pY g δ x')) 1) (vZ c N μ x x') j) (outsideResidues N (ra c (pY g δ x')) j) := by
  obtain ⟨lam, t⟩ := zφ_prim (δ := δ) c.E_unit ⟨0, by have := c.std.2.2.2.2; omega⟩
  filter_upwards [lev d, q, inj (c := c) (contraction_positions_injective (x := x')), eventually_all.2 fun f => at_ne (c := c) (p := pY g δ x' f) (q := p1 g δ 0 δ x (z0 g δ)) o.symm] with j ⟨_, Z, u, z, e⟩ q i r
  have b : ∀ α ω, tf N (ra c (p1 g δ 0 δ x)) (hZ c x x') j α ω = (Z ω (at' _ (p1 g δ 0 δ x (z0 g δ))) + ∑ f, zφ Φ.E f • Z ω (ra c (pY g δ x') j f)).val := fun α ω => by
    rw [(e _ _ _ α ω).1, eq_unique_index α]
    rw [show hZ c x x' true j (ra c (p1 g δ 0 δ x) j (z0 g δ)) = _ from congrArg₂ (· + ·) (one_row _) contraction_row_eq, zw]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, sum_one, Finset.sum_apply, Finset.sum_smul, _root_.one_smul]
    rw [Finset.sum_comm]
    simp only [sum_one]
  exact (indep_z (unif_inst' u) i q ⟨_, fun ⟨f, a⟩ => r f a⟩ t).mono (fun ω ω' a => Prod.ext
    (funext fun f => by simpa only [pair, ce, (e _ _ 1 _ _).2] using congrFun (congrArg Prod.fst a) f) (funext fun α => by simpa only [pair, vZ, b] using congrArg Prod.snd a))
    fun ω ω' o => funext fun y => (z _ _).symm.trans ((congrArg ZMod.val (congrFun o y)).trans (z _ _))
variable (H : c.Regs) (I : c.WindowInRange v)
include H I
theorem contraction_mean_relation (b : Prop) (o : x ≠ x') : km v N (Sum.elim (fun _ => 1) fun _ => μ) (ra c (Sum.elim (p1 g δ 0 δ x) (pY g δ x'))) (fun _ => b) (hZ c x x') =
    k1 v N μ 0 δ x b ⊞₂ (pp v (pr2 (ce N (fun _ => μ) (ra c (pY g δ x')) 1) (vZ c N μ x x')) ⊞₂ xm v N (ra c (pY g δ x')) (fun _ => b) 1) := by
  obtain ⟨C, bd⟩ := exists_bound_contraction_entries δ Φ.E
  have i := inj (c := c) (sum_elim_positions_injective (g := g) (δ := δ) o)
  have V : NonzeroVariableCondition c (vZ c N μ x x') := (nz_F (v := v) fun j _ T => T % μ j).1
  have t : Clz C N (fun _ => μ) (ra c (Sum.elim (p1 g δ 0 δ x) (pY g δ x'))) (fun _ => b) fun j => zn (c.J j) Φ.E x x' := ⟨d, ((contraction_sq_eq_zero_and_bounded Φ.E o).and q).mono fun j ⟨a, q⟩ => ⟨a.1, a.2, fun α => ⟨q, fun y u =>
    let ⟨f, e⟩ := (eq_of_contraction_entry_ne_zero u).2; ⟨.inr f, e.symm, mul_le_mul_of_nonneg_right (bd _ _ _ _ _) (Nat.cast_nonneg _), id⟩⟩⟩⟩
  have t := contraction_value_symmetry H I t i V
  have e₁ : pp v (ce N (Sum.elim (fun _ => 1) fun _ => μ) (ra c (Sum.elim (p1 g δ 0 δ x) (pY g δ x'))) (hZ c x x')) =
      pp v (pr2 (ce N (fun _ => μ) (ra c (Sum.elim (p1 g δ 0 δ x) (pY g δ x'))) (hZ c x x')) (vZ c N μ x x')) := by
    refine pt_congr small_cell₂ (.of_forall fun j => ⟨fun ω ω' e => funext ?_, fun ω ω' e => ?_⟩)
    · rintro (α | α)
      · have a := congrArg₂ (μ j * · + ·) (congrFun (congrArg Prod.fst e :) (.inl α)) (congrFun (congrArg Prod.snd e :) α)
        exact congrArg (· / 1) ((Nat.div_add_mod _ (μ j)).symm.trans (a.trans (Nat.div_add_mod _ (μ j))))
      · exact congrFun (congrArg Prod.fst e :) (.inr α)
    · have a := fun α => (Nat.div_one _).symm.trans ((congrFun e (.inl α)).trans (Nat.div_one _))
      refine Prod.ext (funext ?_) (funext fun α => congrArg (· % μ j) (a α))
      rintro (α | α)
      exacts [congrArg (· / μ j) (a α), congrFun e (.inr α)]
  have e₂ : pp v (pr2 (ce N (fun _ => μ) (ra c (Sum.elim (p1 g δ 0 δ x) (pY g δ x'))) 1) (vZ c N μ x x')) =
      pp v (pr2 (ce N (fun _ => μ) (ra c (p1 g δ 0 δ x)) 1) (pr2 (ce N (fun _ => μ) (ra c (pY g δ x')) 1) (vZ c N μ x x'))) := by
    refine pt_congr (NonzeroVariableCondition.pr cell_through_coordinateVector V).2 (.of_forall fun j => ⟨fun ω ω' e => Prod.ext (funext ?_) (congrArg (·.2.2) e :), fun ω ω' e => ?_⟩)
    · rintro (α | α)
      exacts [congrFun (congrArg Prod.fst e :) α, congrFun (congrArg (·.2.1) e :) α]
    · have a := congrFun (congrArg Prod.fst e :)
      exact Prod.ext (funext fun α => a (.inl α)) (Prod.ext (funext fun α => a (.inr α)) (congrArg Prod.snd e :))
  rw [km, e₁, t, e₂]
  refine (w_join H I (small_rows_atomShift sl_one i) (i₁ := fun α : {_α // b} => ⟨.inl α.1, α.2⟩) (i₂ := fun α : {_α // b} => ⟨.inr α.1, α.2⟩) ⟨?_, ?_⟩ rfl rfl cell_variable_property (NonzeroVariableCondition.pr cell_through_coordinateVector V).pv
    (((contraction_eventually_indep d q o).and (eventually_funOf_of_forall_ne d fun _ => o)).mono fun _ a => (a.1.mono (funOf_refl _) a.2).symm)).1
  · rintro (α | α) (β | β) <;> simp [Subtype.ext_iff]
  · rintro ⟨α | α, m⟩
    exacts [⟨.inl ⟨α, m⟩, rfl⟩, ⟨.inr ⟨α, m⟩, rfl⟩]
theorem contraction_mean (b : Prop) : InClosedConvexHull (fun a => km v N (Sum.elim (fun _ => 1) fun _ => μ) (ra c (Sum.elim (p1 g δ 0 δ x) (pY g δ (x + 1 + a)))) (fun _ => b) (hZ c x (x + 1 + a)))
    (k1 v N μ 0 δ x b) := by
  have o : ∀ a, x ≠ x + 1 + a := by omega
  rw [funext fun a => contraction_mean_relation d q H I b (o a)]
  have V := fun a => nz_F (v := v) (N := N) (ρ := ra c (p1 g δ 0 δ x)) (h := hZ c x (x + 1 + a)) fun j _ T => T % μ j
  refine w_mean H I (B := card (ShapedRows g δ 0 δ ⊕ ContractionIndex g δ) * (4 * c.lam : ℕ)) (fun J => Okf.sm (by rintro (α | α); exacts [rows_atomShift_admissible sl_one α, rows_atomShift_admissible sl_one α.2]) ?_) cell_variable_property
    (R := fun a => outsideResidues N (ra c (pY g δ (x + 1 + a)))) fun a => ⟨(NonzeroVariableCondition.pr cell_through_coordinateVector (V a).1).pv, ?_, ?_⟩
  · filter_upwards [inj (c := c) (sum_elim_injective_of_ne (p := fun α : {_α // b} => p1 g δ 0 δ x α.1) (p' := fun t : Fin J × {_α // b} => pY g δ (x + 1 + t.1) t.2.1)
      (p1_inj.comp Subtype.val_injective) (fun t t' e => Prod.ext (Fin.ext (Nat.add_left_cancel (congrArg Prod.snd e)))
        (Subtype.ext (contractionIndex_bijective.1 (Subtype.ext (congrArg Prod.fst e))))) fun _ _ => o _)] with j i
    convert (linearIndependent_rows_of_isUnit (isUnit_one (M := RowCopyMatrix g δ (c.J j)))).comp _ i using 1
    funext α; cases α <;> rfl
  · refine le_trans (le_of_eq ?_) (nz_F (v := v) (N := N) (ρ := ra c (Sum.elim (p1 g δ 0 δ x) (pY g δ (x + 1 + a)))) (h := hZ c x (x + 1 + a))
      fun j α T => α.elim (fun _ => T % μ j) fun _ => T / μ j).2
    refine congrArg (nrm · ^ 2) (pt_congr (NonzeroVariableCondition.pr cell_through_coordinateVector (V a).1).2 ?_)
    filter_upwards [eventually_all.2 fun f => at_ne (c := c) (p := pY g δ (x + 1 + a) f) (q := p1 g δ 0 δ x (z0 g δ)) (o a).symm] with j r
    have t : ∀ f, tf N (ra c (Sum.elim (p1 g δ 0 δ x) (pY g δ (x + 1 + a)))) (hZ c x (x + 1 + a)) j (.inr f) = tf N (ra c (pY g δ (x + 1 + a))) 1 j f := fun f =>
      rowForm_eq_of_row_eq (funext fun y => add_eq_left.2 (by_contra fun u => r f (eq_of_contraction_entry_ne_zero u).1))
    refine ⟨fun ω ω' e => Prod.ext (funext fun f => by simpa only [t, ce, Sum.elim_inr] using congrFun e (.inr f)) (funext fun α => congrFun e (.inl α)), fun ω ω' e => funext ?_⟩
    rintro (α | f)
    exacts [congrFun (congrArg Prod.snd e) α, by simpa only [t, ce, Sum.elim_inr] using congrFun (congrArg Prod.fst e) f]
  · filter_upwards [contraction_eventually_indep d q (o a), eventually_funOf_of_forall_ne (ν := fun _ => μ) (p := p1 g δ 0 δ x) d fun _ => o a, eventually_all.2 fun b : Fin a =>
      (eventually_funOf_of_forall_ne (ν := fun _ => μ) (p := pY g δ (x + 1 + b)) (x' := x + 1 + a) d fun _ => by have := b.2; simp only; omega).and
        (eventually_funOf_of_ne_of_ne (μ := μ) (y := x + 1 + b) d (o a) (by have := b.2; omega))] with j r t u
    exact ⟨r, t, fun b p _ _ e => Prod.ext ((u ⟨b, p⟩).1 _ _ e) ((u ⟨b, p⟩).2 _ _ e)⟩

end TranscendenceDegreeOne.E.Ca
