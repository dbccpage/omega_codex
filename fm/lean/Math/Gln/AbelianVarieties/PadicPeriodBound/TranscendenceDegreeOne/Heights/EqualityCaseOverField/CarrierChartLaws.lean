import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part12
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.ChartsAndReduction
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EqualityCaseOverField

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Dx
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.LG De
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
open MumfordTateTateForms.N (mx Tri)
open JetTheory (NameSampleSpace Ren coord iv nm variableMap₂ Loc FunOf)
open Ca (ut Vr xa Ut)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
  {v : Win c.F} {e e' : BoxSides c.b c.V} {ι κ ν : ExponentialSizeIndexSets c.b} {y : Lt} {w : c.S.X (P v)} {x : c.S.X (c.SideAuxiliaryType (P v) e)} {j : ℕ} {N s M : ℕ → ℕ} {Γ : ℕ → Type} {Y : Vr Γ}
variable (c N j) in
abbrev mN : Ideal (c.Zn j) := .span {(N j : c.Zn j)}
theorem keeps_quotient_iff {h : c.AffineMapsAtLevel j} {I : Ideal (c.Zn j)} : Keeps y (Aff.map (Ideal.Quotient.mk I) h) ↔ ∀ z : Lg.Zz _ _, yR c y j z.1 → dl h z ∈ I := by
  simp only [keeps_iff, affineCoordinate_map, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
variable (c N y j) in
def ΓN : Subgroup (c.AffineMapsAtLevel j)ˣ where
  carrier := {u | Keeps y (Aff.map (Ideal.Quotient.mk (mN c j N)) u.1)}
  one_mem' := by rw [Set.mem_setOf_eq, Units.val_one, map_one]; exact keeps_one
  mul_mem' a b α := by rw [Units.val_mul, map_mul]; exact ⟨(keeps_mul a α).1.trans (b α).1, (keeps_mul a α).2.trans (b α).2⟩
  inv_mem' {u} a α := by rw [← (keeps_mul a α).1, ← (keeps_mul a α).2, ← map_mul, u.mul_inv, map_one]; exact keeps_one α
theorem conj_theta_mem_gamma (σ) {u} (a : u ∈ ΓN c y j N) : (PeriodBoundGradedLattices.unitOrOne₂ (θ j σ))⁻¹ * u * PeriodBoundGradedLattices.unitOrOne₂ (θ j σ) ∈ ΓN c y j N := by
  obtain ⟨G, b, e⟩ := parts_lemma155 y σ
  rw [e]; exact keeps_quotient_iff.2 (b.inv.conj G.inv_mul (keeps_quotient_iff.1 a))
theorem into_Γ {Γ : ∀ j, Subgroup (c.AffineMapsAtLevel j)ˣ} {w : c.S.X κ} (f : ∀ h : ∀ j, Γ j, c.S.ren (fun j => c.π j (h j)) w = w) : c.S.Into (RenamingMatrixPairSets.of (ι := c.Fx.mul κ) (κ := c.Fx.mul κ)
    fun j => (· ⊗ₖ (1 : Matrix (κ.ι j) _ K)) '' Set.range fun u : Γ j => c.pm K u.1⁻¹.1) (ind c.S w) (ind c.S w) := by
  let F : ∀ j, Γ j →* Matrix ((c.Fx.mul κ).ι j) ((c.Fx.mul κ).ι j) K := fun j => ⟨⟨fun u => c.pm K u.1⁻¹.1 ⊗ₖ (1 : Matrix (κ.ι j) _ K), by simp [pm_one]⟩, fun u u' => by
    dsimp only
    rw [(Γ j).coe_mul u u', _root_.mul_inv_rev, Units.val_mul, permutationMatrix_mul_of_isUnit u'.1⁻¹.isUnit u.1⁻¹.isUnit]
    exact (congrArg _ (Matrix.one_mul (1 : Matrix (κ.ι j) (κ.ι j) K)).symm).trans (mul_kronecker_mul _ _ _ _)⟩
  refine il.mono _ _ _ _ (into_hom F fun u => (Ca.op_ind (fun j => (u j).1⁻¹.1) q1 w).trans ?_) (.of_forall fun j _ ⟨a, _, ⟨u, b⟩, d⟩ => Submodule.subset_span ⟨a, u, (congrArg (· ⊗ₖ _) b).trans d⟩)
  simp only [toUnit_val₂, inv_inv]; rw [lw.op_one, f]
theorem twist_permute_comm {Γ : ∀ j, Subgroup (c.AffineMapsAtLevel j)ˣ} (m : ∀ j σ, ∀ u ∈ Γ j, (PeriodBoundGradedLattices.unitOrOne₂ (θ j σ))⁻¹ * u * PeriodBoundGradedLattices.unitOrOne₂ (θ j σ) ∈ Γ j) (τ : De.TwistedInducedPointData v y w x)
    (f : ∀ h : ∀ j, Γ j, c.S.ren (fun j => c.π j (h j)) w = w) (h : ∀ j, Γ j) : o₂ c.S e (k1 (ι := c.Fx) (κ := c.Fx) (P v) fun j => c.pm K (h j).1.1) x = x := by
  have E : ci (ι := c.Fx) (κ := c.Fx) (ConstantFieldFamily K) (fun j => c.pm ℤ (h j).1.1) = fun j => c.pm K (h j).1.1 := funext fun _ => permutationMatrix_map _ _
  rw [← E]
  refine τ.fx (𝒢 := fun j => Set.range fun u : Γ j => c.pm K u.1⁻¹.1) ⟨low_of_abs_le_one fun j y x => by rw [Cx.pm, mx]; split_ifs <;> simp, E ▸ qU (.of_forall fun _ => isUnit_permutationMatrix _)⟩
    (into_Γ f) fun j σ => ⟨⟨_, m j σ _ (h j).2⟩⁻¹, ?_⟩
  · rw [E, permutationMatrix_mul_eq, Cx.pm, JetModuleSystems.S.functionMatrix_mul]
    exact congrArg (mx _) (funext fun x => by simp [toUnit_val₂, mul_assoc, -Units.val_mul])
theorem mv_mem {R α β : Type} [CommRing R] [Fintype β] {I : Ideal R} {t : Matrix α β R} {i} (h : ∀ z, t i z ∈ I) (u) : (t *ᵥ u) i ∈ I :=
  sum_mem fun z _ => I.mul_mem_right _ (h z)
theorem levelMap_of_mem_gamma (d : N j ∣ l ^ c.ν j) {u} (a : u ∈ ΓN c y j N) (ω α) : letterCount₂ (c := c) N y j α ((c.π j u).1 ω) = letterCount₂ (c := c) N y j α ω := by
  refine (mod_iff d).2 ?_
  rw [show c.LetterResidueMap j (y.at _ α) _ = _ from congrFun (c.π_eq j u ω).1 _, Aff.app, ← sub_add_cancel u.1.a 1, add_mulVec, one_mulVec, Pi.add_apply, Pi.add_apply, add_right_comm]
  refine Set.mem_of_eq_of_mem (add_sub_cancel_right _ _) ?_
  exact add_mem (mv_mem (fun z => keeps_quotient_iff.1 a (_, .inl z) (blockRelation_at α)) _) (mv_mem (fun z => keeps_quotient_iff.1 a (_, .inr z) (blockRelation_at α)) _)
variable (H : c.Regs) (hC : 2 * c.h ≤ c.C) (I : c.WindowInRange v) (T : Thin v e s) (L : Le' (c := c) 0 (M ·) (c.Q · ^ c.lam)) (α : At (c := c) s M) (d : IsPowerInCellRange (c := c) N)
  (a : Car s M (Cx.letterAtom v N y) x)
include H hC I T L α d a
theorem carrier_fixed_by_gamma (O : OmU c) (h : ∀ j, ΓN c y j N) : FX x fun j => c.pm K (h j).1.1 :=
  let ⟨τ⟩ := tw_ex (y := y) (jets hC) O hC I T L α a
  fixed_of_kroneckerOne_apply_eq (jets hC) (qU (.of_forall fun _ => isUnit_permutationMatrix _)) (twist_permute_comm (fun _ σ _ => conj_theta_mem_gamma σ) τ (fun h => bS_eq (lw.rename_iso _) Iso.id fun _ l =>
    ren_hon small_single_rows_const.sm'.1 (H.hon v I _ _ (by omega) _ _ small_single_rows_const.sm').1 (d.mono fun j d ω => ⟨ξ_π _ ω, fun β => congrArg (fun t : ℕ => -(t : ℤ)) (levelMap_of_mem_gamma d (h j).2 ω β)⟩)) h)
omit H hC I T L α d a
theorem atom_one_eq : Cx.letterAtom v 1 y = xa v (c.sg fun _ => y.at _) 0 := congrArg (xa v _) (funext₃ fun _ _ _ => by simp [letterCount₂, Nat.mod_one])
theorem red_pt (h : (ut c.toRc).Sm Y) : c.red v (cn c.S e (pK v Y)) = cn (NodeModuleSystem v) e ((c.pl v).pt (P v) Y) := (reduction_extendPoint _).trans (congrArg _ (reduction_variablePoint h))
theorem box_of {X Z : Type} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Z] [Hadamard Z] [HCone Z] {r : X → Z} (S : JetModuleSystems.Sh r) {x x' F : X} (z : F ⊞₂ x = F ⊞₂ x')
    (p : 0 ≤ ip x F) (p' : 0 ≤ ip x' F) {d d' F'} (e : r x = d) (e' : r x' = d') (f : r F = F') (o : ip d F' ≤ 0) (o' : ip d' F' = 0) : d ⊞₂ F' = d' ⊞₂ F' := by
  subst e e' f
  rw [← S.box (o.trans p), ← S.box (o'.trans_le p'), box_comm, z, box_comm]
theorem reduction_permMatrix_of_eventually_eq {h u : ∀ j, (c.AffineMapsAtLevel j)ˣ} (m : ∀ᶠ j in c.UU, u j = h j) {x : c.S.X (c.SideAuxiliaryType κ e)} (a : o₂ c.S e (k1 (ι := c.Fx) (κ := c.Fx) κ fun j => c.pm K (u j).1) x = x) :
    o₂ (NodeModuleSystem v) e (k1 (ι := c.Fx) (κ := c.Fx) κ fun j => c.pm (v j).k (h j).1) (c.red v x) = c.red v x := by
  have E : ∀ (R : ℕ → Type) [∀ j, CommRing (R j)], ci R (k1 e.ix (k1 c.β (k1 (ι := c.Fx) (κ := c.Fx) κ fun j => c.pm ℤ (u j).1))) =
      k1 e.ix (k1 c.β (k1 (ι := c.Fx) (κ := c.Fx) κ fun j => c.pm (R j) (u j).1)) := fun R _ => by
    rw [intCast_kroneckerOne, intCast_kroneckerOne, intCast_kroneckerOne]; exact congrArg (fun t => k1 e.ix (k1 c.β (k1 κ t))) (funext fun _ => permutationMatrix_map _ _)
  have q : (NodeModuleSystem v).AsymptoticMatrixCondition (k1 e.ix (k1 c.β (k1 (ι := c.Fx) (κ := c.Fx) κ fun j => c.pm (v j).k (u j).1))) := qk (qk (qk (qU (.of_forall fun _ => isUnit_permutationMatrix _))))
  have z := red_ci (v := v) (by rw [E]; exact q) x
  rw [E, E] at z
  exact (congrFun (qC q (m.mono fun j m => by simp only [k1, m])).2 _).trans (z.symm.trans (congrArg _ a))
include H hC I
theorem dx [Fact l.Prime] (O : OmU c) {κ : ThinCarrierChartShear N v} (t : κ.ThinCarrierOverSide e) (f : dq v t.a κ.T (cn c.S t.a (Cx.letterAtom v 1 (Uz δ))) = cn (NodeModuleSystem v) t.a (nz v (fun _ => 2 * k) (c.sg fun _ => (Uz δ).at _) 0)) :
    Cx.CarrierChartLaws t (dq v t.a κ.T t.x) := by
  obtain ⟨T, L₁, L, d, a⟩ := κ.ok
  obtain ⟨α, -⟩ := ex_at hC I T L L₁ _ c.Z_finite_nonempty_le.2.1.choose_spec
  have G : c.cov.Good t.a := c.good _ ((t.hi.1.and (c.τ_sc 3 (i := 1) (by omega)).lt).mono fun j h i => (h.2.le.trans (h.1 _).2.2.1).trans
    ((Nat.le_mul_of_pos_left _ (pow_pos (v j).p.2.pos _)).trans_eq (h.1 _).2.1.symm))
  obtain ⟨θ, R⟩ := t.ch.1.1
  obtain ⟨φ, i, b, b'⟩ := parts_lemma152 t.hi.2 G
  have i' : Iso (mv t.a (onP v κ.T)) := (lw.op_iso _ R.eps.2.1).1
  have p : ∀ {Γ} {Y : Vr Γ}, (ut c.toRc).Sm Y → 0 ≤ ip (mv t.a (onP v κ.T) t.x) (cn c.S t.a (pK v Y)) := fun h => by
    rw [← move_fixes_variablePoint h R G, i'.cone_inner_map_map, ← b, ← b', i.cone_inner_map_map]
    exact inner_carrier_nonneg h O hC I T L α a fun r => xa_pos (h.vm r) H I small_single_rows_const.sm'
  have S := redS (c := c.toRc) (ι := c.SideAuxiliaryType (P v) t.a) v
  refine ⟨fun F e o => ?_, fun Y C h => ((p ⟨C, h⟩).trans (S.ip _ _)).trans_eq (congrArg _ (red_pt ⟨C, h⟩)), fun h m => ?_⟩
  · have y := parts_lemma138 (c := c) (y := Uz δ) (N := N)
    have z := congrArg (fun x => mv t.a (onP v κ.T) (φ x)) (parts_lemma60 H hC I T L α d a (relation_zero_of_eventually_injective at_inj).sm' small_single_rows_const.sm')
    simp only [i.box, i'.box, b, b', move_fixes_variablePoint y R G] at z
    rw [atom_one_eq] at f
    subst e
    refine box_of S z (p y) ?_ rfl f (red_pt y) o ((cn_iso.cone_inner_map_map _ _).trans (nz_perp y I (H.alg v I).1 at_inj _ ⟨0, .of_forall fun j s _ => parts_lemma102 j s⟩ parts_lemma135))
    rw [← move_fixes_variablePoint y R G, i'.cone_inner_map_map, cn_iso.cone_inner_map_map]
    exact xa_pos y H I (relation_zero_of_eventually_injective at_inj).sm'
  · obtain ⟨u, m⟩ := eventually_exists_choice (P := fun j => ΓN c (Uz δ) j N) (r := fun j u => u.1 = h j) (m.mono fun j m => ⟨⟨h j, keeps_quotient_iff.2 fun ⟨_, z⟩ q => by
      obtain ⟨β, rfl⟩ := q.ex
      cases z; exacts [Ideal.mem_span_singleton.2 ((m β).1 _), Ideal.mem_span_singleton.2 ((m β).2 _)]⟩, rfl⟩)
    exact reduction_permMatrix_of_eventually_eq m (kroneckerOne_apply_move_eq (jets hC) ((carrier_fixed_by_gamma H hC I T L α d a O u).up t.hi.2 G) (qU (.of_forall fun _ => isUnit_permutationMatrix _)) R (up_fam t.hi.2 G))
end Dx
theorem eDxStmt_of (r : PartsDef34) (D : DeepLevelStatement) : TieOverFieldSecondPart := fun k A dg 𝒮 𝒮₁ => by
  filter_upwards [r k A dg 𝒮 𝒮₁, D k A dg 𝒮 𝒮₁] with C r D _ _ _ _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅
  intro _ _ _ _ _ _ _ _ N
  filter_upwards [Rc.most_in, D _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅] with v I D d κ t
  exact Dx.dx (r _ _ _ c.toRc e₁ e₂ e₃ e₄) (e₄ ▸ e₅) I ⟨c.I_mem, fun z j => ((c.Ω_gr z).2.choose_spec.2 j).elim fun _ h => .of_mul_eq_one _ h.1⟩ t
    (D d _ _ _ _ _ _ _ _ _ _ _ t.hi.1 ⟨Nat.le_succ _, Nat.le_mul_of_pos_left _ two_pos⟩ κ.ok.1 κ.ok.2.1 κ.ok.2.2.1 κ.ok.2.2.2.1 κ.ok.2.2.2.2 t.hi.2 t.ch.1).flat.1

end TranscendenceDegreeOne.E
