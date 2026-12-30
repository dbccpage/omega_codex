import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EqualityCaseOverField
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.ReductionAndCopies
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.SplitPointsOnCover
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.Nodes.PointsOnBlocks
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part02

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Gq
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.LG
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
open MumfordTateTateForms.N (mx Tri)
open JetTheory (NameSampleSpace Ren coord iv nm variableMap₂ Loc)
open De Ca Nw
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
section
variable {b : PeriodBoundConeSystems.Base} {F R : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (R j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} (S : Sys W b R) {M X β ν ι κ : ExponentialSizeIndexSets b}
  {Γ : ℕ → Type} {Y : Vr Γ} {s : Ut b}
theorem q4 {G : ℕ → Type} [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {t : Mat R M M} (u : ∀ᶠ j in (b.U : Filter ℕ), IsUnit (t j)) : S.AsymptoticMatrixCondition (De.k1 ν (De.k1 β (o1 X t))) :=
  have a : S.AsymptoticMatrixCondition (o1 X t) := De.lw.quasiIso_kronecker (ι := X) (κ := X) _ t De.q1 (De.qU u)
  De.qk (De.qk a)
variable (s Y) in
abbrev pz (ρ : PeriodBoundConeSystems.RenamingFamily ι) : S.X ι := S.par fun j x => s.fz (W j) j (variableMap₂ (ρ j x) (Y j))
variable (h : s.Sm Y)
include h
theorem cp1 : S.cp (ν := ν) 1 (s.pt S ι Y) = s.pt S _ Y := cp_pt h (.of_forall fun _ _ => ⟨fun _ _ e => e, fun _ _ e => e⟩)
theorem cop_pt (ρ : PeriodBoundConeSystems.RenamingFamily X) : cop S (X.mul β) fW (fun j x => ρ j x.1) (s.pt S (M.mul ν) Y) = pz S Y s (ι := ((X.mul M).mul β).mul ν) fun j x => ρ j x.1.1.1 :=
  cop_par S bjW _ _ h.tight _ (h.smU _).tight (U.tight_renaming_smul (κ := (M.mul ν).mul (X.mul β)) (h.tight (ι := M.mul ν)) (fun j y => ρ j y.2.1) fun _ y => y.1)
    (h.loc.mono fun j l _ => (mv_fz _ j _ l).symm)
theorem single_point_lemma (ρ : PeriodBoundConeSystems.RenamingFamily X) : S.cp (ν := ν) 1 (S.cp (ν := β) 1 (id' S ρ (s.pt S M Y))) = pz S Y s (ι := ((X.mul M).mul β).mul ν) fun j x => ρ j x.1.1.1 := by
  rw [cn₀, cp1 S h, cop_pt S h]
theorem copy_eq_of_compatible_bijection (ρ : PeriodBoundConeSystems.RenamingFamily ι) (ρ' : PeriodBoundConeSystems.RenamingFamily κ) {f} (u : IsAlmostBijective (ι.mul ν) κ f) (e : ∀ j y, ρ' j (f j y) = ρ j y.1) : cop S ν f 1 (pz S Y s ρ) = pz S Y s ρ' :=
  cop_par S u _ _ (h.smU _).tight _ (h.smU _).tight (U.tight_renaming_smul (κ := ι.mul ν) (h.smU ρ).tight (fun _ _ => 1) fun _ y => y.1)
    (h.loc.mono fun j l y => by rw [e]; exact (mv_fz _ j 1 (l.variableMap₅ _)).symm)
end
section
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : PeriodBoundJetGap.Fld} {c : Rc A 𝕂 k ℛ 𝒞} {v : Win c.F} {Γ : ℕ → Type} {Y : Vr Γ}
def uR (c : Rc A 𝕂 k ℛ 𝒞) : Ut c.b := ⟨c.lg, fun _ => Real.log_natCast_nonneg _, c.tendsto_logScale_atTop₃⟩
theorem sm0 {σ : Type} [Fintype σ] {ρ : ∀ j, σ → c.LevelRowIndex j} (i : ∀ᶠ j in c.UU, (ρ j).Injective) : c.FormSmallnessCondition (c.sg ρ) 0 :=
  ⟨⟨0, .of_forall fun _ => ⟨∅, fun _ _ _ _ => rfl, by simp⟩⟩, (i.and eventually_abs_rowForm_le_pow).mono fun _ a => ⟨linearIndependent_pi_single_intCast a.1, fun α => ⟨a.2 _ α, fun _ => by simp⟩⟩⟩
theorem loc_ex {b} {s : Ut b} (h : s.Sm Y) : ∃ Y' : Vr fun j => Option (Γ j), (∀ j, Loc (Y' j)) ∧
    ∀ᶠ j in (b.U : Filter ℕ), JetTheory.FunOf (Y j) (Y' j) ∧ JetTheory.FunOf (Y' j) (Y j) := by
  refine ⟨fun j ω => if Loc (Y j) then some (Y j ω) else none, fun j => ?_, h.loc.mono fun j l => ⟨fun _ _ e => by simpa [l] using e, fun _ _ e => by simp only [e]⟩⟩
  by_cases l : Loc (Y j)
  · exact l.funOf fun _ _ e => by simp only [e]
  · exact ⟨∅, fun _ _ _ => by simp only [l, if_false]⟩
theorem ad0 {σ : Type} [Fintype σ] : c.Ad (0 : ℕ → σ → NameSampleSpace → ℤ) := Adm.ad ⟨0, .of_forall fun _ => ⟨∅, fun _ _ _ _ => rfl, by simp⟩⟩
theorem gen0 {σ : Type} [Fintype σ] {ρ : ∀ j, σ → c.LevelRowIndex j} (i : ∀ᶠ j in c.UU, (ρ j).Injective) {r} (m : r < 2 * k) : Gen (fun _ => r) (c.sg ρ) 0 :=
  ⟨fun _ => m, ad0, fun _ => ⟨ad0, (sm0 i).sm'.2.mono fun _ a => ⟨a.1.comp _ Subtype.val_injective, fun α => a.2 α⟩⟩⟩
theorem pt_cg (p : c.Pl) (ι) {Δ} {Y' : Vr Δ} (h : (uR c).Sm Y) (f : ∀ᶠ j in c.UU, JetTheory.FunOf (Y j) (Y' j) ∧ JetTheory.FunOf (Y' j) (Y j)) :
    p.pt ι Y = p.pt ι Y' := (pt_congr (S := p.S) (ι := ι) h f :)
theorem inner_testPoint_nonneg (H : c.Regs) (I : c.WindowInRange v) {σ : Type} [Fintype σ] {ρ : ∀ j, σ → c.LevelRowIndex j} (i : ∀ᶠ j in c.UU, (ρ j).Injective) {r} (m : r < 2 * k) (h : (uR c).Sm Y) :
    0 ≤ ip (c.K.pt (WindowMonomialIndex v) Y) (hon v r (c.sg ρ) 0) := by
  obtain ⟨Y', lo, f⟩ := loc_ex h
  obtain ⟨C, b⟩ := h.mono (f.mono fun _ f => f.2)
  have x := H.x v I σ _ _ _ (gen0 i m)
  have e := pt_cg c.K (WindowMonomialIndex v) h f
  refine le_of_le_of_eq (le_trans (Finset.sum_nonneg fun α _ => ?_) (JetTheory.inner_finsetBoxSum _ _ _)) (congrArg₂ ip e (x.split r m fun _ => rfl)).symm
  rw [coneInner_comm]; exact x.pos α Y' C lo (b.mono fun _ b => b.2)
theorem wd_pos (H : c.Regs) (I : c.WindowInRange v) {σ : Type} [Fintype σ] {ρ : ∀ j, σ → c.LevelRowIndex j} (i : ∀ᶠ j in c.UU, (ρ j).Injective) (d) (h : (uR c).Sm Y) :
    0 ≤ ip (c.K.pt (WindowMonomialIndex v) Y) (wd v 0 d (c.sg ρ) 0) := (Finset.sum_nonneg fun r m => inner_testPoint_nonneg H I (σ := {α // (0 : σ → ℕ) α ≤ r ∧ r < (0 : σ → ℕ) α + d α})
  (ρ := fun j α => ρ j α.1) (i.mono fun _ i => i.comp Subtype.val_injective) (Finset.mem_range.1 m) h).trans (sum_ip_le_ip_boxSum₂ _ _ _)
end
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
  {v : Win c.F} {a a₀ q : BoxSides c.b c.V} {ι M : ExponentialSizeIndexSets c.b} {Γ : ℕ → Type} {Y : Vr Γ}
abbrev us (c : Cx A Φ K l k δ Ax) : Ut c.b := uR c.toRc
abbrev πF (M : ExponentialSizeIndexSets c.b) (a : BoxSides c.b c.V) : PeriodBoundConeSystems.RenamingFamily (c.SideAuxiliaryType M a) := fun j x => c.π j (c.eF j x.1.1.1)
theorem bijective_index_reassoc : IsAlmostBijective ((c.SideAuxiliaryType (one c.b) a).mul M) (c.SideAuxiliaryType M a) fun _ x => (((x.1.1.1.1, x.2), x.1.1.2), x.1.2) :=
  .of (fun _ y => ((((y.1.1.1, ()), y.1.2), y.2), y.1.1.2)) (fun _ _ => rfl) fun _ _ => rfl
theorem widen_copy_one_eq (y : (NodeModuleSystem v).X M) : Cx.wid (NodeModuleSystem v) a ((NodeModuleSystem v).cp 1 y) = cn (NodeModuleSystem v) a y := (Nw.widen_eq₂ _).trans (splitPoint_aux_eq _).symm
theorem widen_iso : Iso (Cx.wid (M := M) (NodeModuleSystem v) a) := funext (Nw.widen_eq₂ (M := M) (v := v) (a := a)) ▸ cop_iso _ bjW _
theorem widenedCopy_isometry : Iso (cn (M := M) c.S a) := (lw.cp_iso _).comp ((lw.cp_iso _).comp
  ((lw.op_iso _ (quasiInvertible_of_equiv (ι := M.mul c.Fx) (κ := c.Fx.mul M) fun _ => Equiv.prodComm _ _)).1.comp (lw.cp_iso _)))
theorem operator_widening_comm {t : Mat (kq v) M M} (u : IsQuasiIsomorphism₂ t) (y) : o₂ (NodeModuleSystem v) a (o1 c.Fx t) (Cx.wid (NodeModuleSystem v) a y) = Cx.wid (NodeModuleSystem v) a ((c.pl v).S.op (NodeJetData.k1 a t) y) :=
  (congrArg _ (Nw.widen_eq₂ _)).trans ((op_cop _ bjW _ bjW (u.kron .one) ((((IsQuasiIsomorphism₂.one (ι := c.Fx)).kron u).kron (.one (ι := c.β))).kron (.one (ι := a.ix)))
    (.of_eq (.of_forall fun _ => kronecker_mul_reindexMatrix_comm _ _)) _).trans (Nw.widen_eq₂ _).symm)
section
variable (h : (us c).Sm Y)
include h
section
variable {F R : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (R j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} {rp : ∀ j, PeriodBoundConeSystems.FieldMatrixRepresentation (F j) (R j)} {L : StableSubobjectLattices W rp c.b} (m : LevelwiseModuleStructure L) (w : L.Laws)
theorem cnG : cn m.ms a ((us c).pt (L.sys w) M Y) = pz (L.sys w) Y (us c) (πF M a) := single_point_lemma (L.sys w) h fun j x => c.π j (c.eF j x)
theorem exG : ex m.ms a M (cn m.ms a ((us c).pt (L.sys w) _ Y)) = cn m.ms a ((us c).pt (L.sys w) M Y) := by
  rw [cnG h, cnG h]; exact copy_eq_of_compatible_bijection (L.sys w) h _ _ bijective_index_reassoc fun _ _ => rfl
end
theorem exK : ex c.S a M (par a Y) = cn c.S a (c.K.pt M Y) := exG h c.g.m c.g.K.h
theorem red_pt : c.red v (c.K.pt ι Y) = (c.pl v).pt ι Y :=
  (c.g.toGlobalLocalConeSystem.red_par v ι _ h.tight).trans ((c.pl v).S.par_congr h.tight (h.loc.mono fun j l => funext fun _ => (red_fz _ _ j l).symm)).symm
theorem induced_point_eq : Cx.wid (NodeModuleSystem v) a ((c.pl v).pt (M.mul a.ix) Y) = cn (NodeModuleSystem v) a ((c.pl v).pt M Y) := (congrArg _ (cp1 _ h).symm).trans (widen_copy_one_eq _)
theorem par_mem (H) : par a Y ∈ c.BoundedElements₂ H _ := Set.mem_of_eq_of_mem (cnG h c.g.m c.g.K.h) (c.g.toGlobalLocalConeSystem.par_mem _ _ _ (c.heightBound_admissible H) (h.smU _).par)
theorem lift_reduction_eq_widenedCopy_point (L : Lift v a a₀ q) (B : NodeJetData.Bk v a a₀ q) : frobeniusPowerSum v a a₀ q (ex (NodeModuleSystem v) a₀ M (c.red v (par a₀ Y))) = cn (NodeModuleSystem v) a ((c.pl v).pt M Y) := by
  have e : ex (NodeModuleSystem v) a₀ M (c.red v (par a₀ Y)) = Cx.wid (NodeModuleSystem v) a₀ ((NodeModuleSystem v).cp 1 ((c.pl v).pt M Y)) :=
    by
    rw [par, reduction_extendPoint, red_pt h, widen_copy_one_eq]; exact exG h (c.g.r.mZ v) (c.g.r.hZ v)
  rw [e, L.wid _ _ ((NodeJetData.vL v _).const a₀ (fun j => Vl.J _ (a₀.e j)) (ν := a₀.ix) _).1, ← induced_point_eq h]
  refine congrArg _ ?_
  change (c.pl v).S.op _ ((c.pl v).S.cp 1 ((c.pl v).S.cp 1 ((us c).pt (c.pl v).S M Y))) = (us c).pt (c.pl v).S _ Y
  rw [cp1 (c.pl v).S h, cp1 (c.pl v).S h]; exact op_pt h (B.bs.frobenius_quasiInvertible_and_op (c.pl v).S).2.1
end
abbrev S1 (z : (NodeModuleSystem v).X (c.SideAuxiliaryType M a)) := St (NodeModuleSystem v) (ρq v) a (fun _ => {1}) z
theorem s1_box {x y : (NodeModuleSystem v).X (c.SideAuxiliaryType M a)} (h : S1 x) (h' : S1 y) : S1 (x ⊞₂ y) :=
  ⟨((NodeJetData.vL v _).cn _ _).1.box h.1 h'.1, (il.box _ _ _ _ _ 0 h.2.1 h'.2.1).1, (il.box _ _ _ _ _ 0 h.2.2 h'.2.2).1⟩
theorem s1_red (L : Lift v a a₀ q) {e} {x : c.S.X (c.SideAuxiliaryType M e)} (f : Fam e x) : S1 (c.red v x) := by
  have := (L.st e f.1).2 M (fun _ => ⊥) x f fun h => by
    simp only [fun j => Subgroup.mem_bot.1 (h j).2, Units.val_one, pm_one, one_kronecker_one]; exact o₂_1 x
  exact ⟨this.1, this.2.1, il.mono _ _ _ _ this.2.2 (.of_forall fun j _ ⟨b, r, e, e'⟩ => Submodule.subset_span
    ⟨b, r, ⟨1, isUnit_one, ⟨1, one_mem _, rfl⟩, by rw [pm_one, one_kronecker_one]; exact e⟩, e'⟩)⟩
variable [Fact l.Prime]
variable (v) in
def sZ (i : ℕ) : IntegerMatrixFamily (P v) (P v) := fun j => tq v j (.lin (mx ℤ fun x : c.LevelRowIndex j => (x.1, x.2 + Fin.ofNat _ (i * card (c.V → Fin (2 * k)))))ᵀ)
theorem isUnit_integerSwap (i j) : IsUnit (sZ v i j) := isUnit_affineActionMatrix (NodeJetData.aff_unit (IsUnit.of_mul_eq_one _ (NodeJetData.mxT fun x y e => by simpa [Prod.ext_iff] using e)))
theorem eventually_isUnit_cast_integerSwap (i) (R : ℕ → Type) [∀ j, CommRing (R j)] : ∀ᶠ j in c.UU, IsUnit (ci R (sZ v i) j) := .of_forall fun j => (isUnit_integerSwap i j).map (Int.castRingHom _).mapMatrix
theorem rowSwap_eq_testPoint_op (i) : sw v a i = o₂ (NodeModuleSystem v) a (o1 c.Fx (ci (kq v) (sZ v i))) := congrArg (fun t => o₂ (NodeModuleSystem v) a (o1 c.Fx t)) (funext fun j => by
  rw [ci, sZ, affineActionMatrix_map, lin_map, transpose_map, MumfordTateTateForms.N.map_functionMatrix])
theorem auxiliary_matrix_admissible (i) : (NodeModuleSystem v).AsymptoticMatrixCondition (De.k1 a.ix (De.k1 c.β (o1 c.Fx (ci (kq v) (sZ v i))))) := q4 (eventually_isUnit_cast_integerSwap i (kq v))
theorem swap_isometry (i) : Iso (sw v a i) := by rw [rowSwap_eq_testPoint_op]; exact (lw.op_iso _ (auxiliary_matrix_admissible i)).1
theorem swap_induced (i y) : sw v a i (Cx.wid (NodeModuleSystem v) a y) = Cx.wid (NodeModuleSystem v) a ((c.pl v).S.op (NodeJetData.k1 a (ci (kq v) (sZ v i))) y) := (congrFun (rowSwap_eq_testPoint_op i) _).trans (operator_widening_comm (.unit (eventually_isUnit_cast_integerSwap i _)) y)
theorem swap_fixes_point (h : (us c).Sm Y) (i) : sw v a i (cn (NodeModuleSystem v) a ((c.pl v).pt _ Y)) = cn (NodeModuleSystem v) a ((c.pl v).pt _ Y) := by
  rw [← induced_point_eq h, swap_induced]; exact congrArg _ (op_pt h ((IsQuasiIsomorphism₂.unit (eventually_isUnit_cast_integerSwap i _)).kron .one))
theorem swap_reduction (i) (x) : sw v a i (c.red v x) = c.red v (o₂ c.S a (o1 c.Fx (ci _ (sZ v i))) x) := by
  have := red_ci (v := v) (t := De.k1 a.ix (De.k1 c.β (o1 c.Fx (sZ v i))))
  simp only [intCast_kroneckerOne, intCast_oneKronecker] at this
  exact (congrFun (rowSwap_eq_testPoint_op i) _).trans (this (auxiliary_matrix_admissible i) x).symm
theorem swap_reduction_of_lift (L : Lift v a a₀ q) {e} {x : c.S.X (c.SideAuxiliaryType (P v) e)} (f : Fam e x) (i) : S1 (sw v e i (c.red v x)) := by
  obtain ⟨θ, R, o⟩ := rep_cst (e := e) (qo (ι := c.Fx) (qU (eventually_isUnit_cast_integerSwap (v := v) i _)))
  rw [swap_reduction, ← o, ← R.mv_eq f]
  exact s1_red L ((R.fam f.1).2 f)
theorem rw_inj (i) : ∀ᶠ j in c.UU, (rw (c := c) i j).Injective := (c.J_top.eventually_gt_atTop
    (i * card (c.V → Fin (2 * k)) + Finset.univ.sup fun x : c.V → Fin (2 * k) => lex x)).mono fun j h x y e => by
  have b : ∀ x : c.V → Fin (2 * k), i * card (c.V → Fin (2 * k)) + lex x < c.J j := fun x =>
    (Nat.add_le_add_left (Finset.le_sup (f := fun x : c.V → Fin (2 * k) => lex x) (Finset.mem_univ x)) _).trans_lt h
  have := congrArg (fun z => (z.2 : ℕ)) e
  simp only [rw, Fin.val_ofNat, Nat.mod_eq_of_lt (b _), Nat.add_left_cancel_iff] at this
  exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Vl.lex_inj.1 this)
omit [Fact l.Prime] in
theorem good_hi (h : IsPowerMultipleOfSide v a a₀ q) : c.cov.Good a := c.good a ((h.and (c.τ_sc 3 (i := 1) (by omega)).lt).mono fun j h i => (h.2.le.trans (h.1 _).2.2.1).trans
  ((Nat.le_mul_of_pos_left _ (pow_pos (v j).p.2.pos _)).trans_eq (h.1 _).2.1.symm))
omit [Fact l.Prime] in
theorem lq_pos (B : NodeJetData.Bk v a a₀ q) {σ : Type} [Fintype σ] {ρ : ∀ j, TaylorIndex₂ k c.V σ → c.LevelRowIndex j} (i : ∀ᶠ j in c.UU, (ρ j).Injective) {G} {I : ℕ → Finset Name} (h : (us c).Sm Y)
    (d : ∀ᶠ j in c.UU, DependsOn (Y j) (I j : Set Name)) (N : New v I (NodeIntegerValue ρ G))
    (p : ∀ (y : c.K.S.X ((P v).mul a.ix)) (e : ∀ j, _ → ℕ) (V : ℕ → ℕ → TaylorIndex₂ k c.V σ → NameSampleSpace → ℤ) (r : ℕ → ℕ → Ren),
      (∀ᶠ j in c.UU, ∀ t, SplitPointNameCondition v I j (V j t) ∧ JetTheory.FunOf (JetTheory.CoordinateRestriction₂ (I j)) (variableMap₂ (r j t) (JetTheory.CoordinateRestriction₂ (I j)))) → c.K.S.gr e 1 y = y → Nw.RenamingConditionForNameSets I y →
      0 ≤ ip (c.red v y) ((c.pl v).S.par fun j u => r j (e j u) • zq v j (dw k false) (V j (e j u)))) : 0 ≤ ip (E.NodesInWittJets v ρ a G) ((c.pl v).pt _ Y) := by
  obtain ⟨η, u, e⟩ := (B.tp (h := fun j => tT ρ j (-WittPointCoordinate v j)) (by
    filter_upwards [i, (c.τ_κ 1).le (card c.V * (2 * k))] with j i l
    refine ⟨NodeJetData.tT_unit i _, _, (by simpa using l : _ ≤ c.κ j).trans (Nat.le_self_pow c.E_pos.ne' _), NodeJetData.taylorShift_mem_filtration ρ (MumfordTateTateForms.AW.isFiltration_wittDegreeSubgroup _) fun u => neg_mem fun i _ => ?_⟩
    cases i with
    | zero => exact NodeJetData.mem_totalDegreeSubgroup_iff.2 (by simp [WittPointCoordinate])
    | succ i => rw [WittPointCoordinate, WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos]; exact zero_mem _)).1
  obtain ⟨η', u', e'⟩ := NodeJetData.inv_op (c.pl v).S (B.nb (τ := Unit) (d := 0) 0).1
  choose f j using fun j => exists_injective_nat ((c.LevelEntryIndex j → ℤ) × (c.V → ℤ))
  have := p (c.K.pt _ Y) (fun j y => f j (node v j y.1, fun u => (y.2 u / qK v j : ℕ))) (fun j t => NodeIntegerValue ρ G j ((f j).invFun t).1 ((f j).invFun t).2) 1
    (N.mono fun _ N _ => ⟨N _ _, fun _ _ e => e⟩) ((c.K.S.gr_par _ _ _ (fun _ _ _ _ => rfl) h.tight).trans
      (c.K.S.par_congr h.tight (h.loc.mono fun j l => funext fun _ => (mv_fz _ j 1 l).symm)).symm)
    fun r o => (ren_pt h r).trans (pt_congr h ((d.and o).mono fun j a => by
      rw [show Ca.vm r Y j = Y j from funext fun ω => a.1 fun x m => (a.2 _ x m).symm.trans (congrFun ((r j).1.apply_symm_apply ω) x)]
      exact ⟨fun _ _ e => e, fun _ _ e => e⟩)).symm
  simp only [Function.leftInverse_invFun (j _) _, Pi.one_apply, one_smul] at this
  rw [red_pt h, coneInner_comm, ← ((c.pl v).S.op_iso _ u').cone_inner_map_map, ← ((c.pl v).S.op_iso _ u).cone_inner_map_map] at this
  exact this.trans_eq (congrArg₂ ip ((congrFun e _).trans (congrArg _ (congrFun e' _))).symm ((congrArg _ (op_pt h u')).trans (op_pt h u)))
end Gq
open Gq De Nw Classical
set_option backward.isDefEq.respectTransparency false in
theorem eGnStmt_of (j : JetProperty) (r : PartsDef34) (s : NodeLiftStatement) (w : NodesStatement) (hc : ScaleDataExist) : TieOverFieldThirdPart := fun k A dg 𝒮 𝒮₁ => by
  filter_upwards [j k A dg 𝒮 𝒮₁, r k A dg 𝒮 𝒮₁, s k A dg 𝒮 𝒮₁, w k A dg 𝒮 𝒮₁, at₀ k A dg 𝒮 𝒮₁]
    with C J H s w t _ _ _ _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ _ _ N e dg o _ _ N' y hy
  replace H := H _ _ _ c.toRc e₁ e₂ e₃ e₄
  replace J := J _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅
  obtain ⟨_, ⟨o₁, o₂⟩, two⟩ := (o.2.and (c.κ_top.eventually_ge_atTop 2)).exists
  obtain ⟨h, -⟩ := hc _ _ _ _ _ c.toRc c.V dg (le_trans (by norm_num) ((Nat.pow_le_pow_iff_right two).1 ((pow_mul _ 8 8).trans_le ((Nat.pow_le_pow_left o₁ 8).trans o₂))))
  filter_upwards [H.gh, Rc.most_in, (s _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅).1, prod_of (t _ _ _ c.toRc e₁ e₂ e₃ e₄), w _ _ _ c.toRc e₁ e₂ e₃ e₄ _ h _ N e y
    (o.1.mono fun j d s m => Finset.disjoint_left.1 d m (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ s)))) hy] with v Gh I L p w d κ t D
  replace L := L d _ _ _ t.hi.1
  replace w := w d _ _ _ (rw_inj 0) t.hi.1
  have G := good_hi t.hi.1
  have al := (H.alg v I).1
  have B : NodeJetData.Bk v t.a e t.q := ⟨I, t.hi.1, al.jetq⟩
  have dl : ∀ o (x : TaylorIndex₂ k c.V c.σU), dw k o x ≤ 2 * k := fun o x => by simp only [dp]; split_ifs <;> omega
  obtain ⟨Ψ, -⟩ := Cx.full_ex' G
  have fc : ∀ M (x : c.S.X M), Cx.Fam t.a (Cx.cn c.S t.a x) := fun _ _ => (c.bk.into _ _ _ (c.bk.const Ψ _ G)).1
  have qγ : PeriodBoundConeSystems.IsQuasiIsomorphism₂ (k := c.F.L) (ι := Cx.P v) (κ := Cx.P v) _ := .unit al.gam
  obtain ⟨⟨θ, R⟩, x⟩ := reduction_move_of_representsInCoordinates t.ch.2.1 (fc _ (c.K.S.op (κ := Cx.P v) (fun j => Rc.gamM v j _) (Rc.wd v 0 (dw k true) (c.sg (Cx.rw 0)) 0)))
  rw [reduction_extendPoint, (Gh _ _ _ (sm0 (rw_inj 0)).sm' (Rc.independent_rowForm (rw_inj 0))).wd 0 _ fun α => (zero_add _).trans_le (dl _ α), ← widen_copy_one_eq] at x
  obtain ⟨θ', R'⟩ := t.ch.1.1
  refine ⟨fun i => ⟨?_, ?_⟩, fun {Γ} Y C' f b => ?_⟩
  · rw [Cx.ThinCarrierChartShear.ThinCarrierOverSide.V, Cx.vp, (swap_isometry (v := v) i).box, XX, x]
    exact s1_box (swap_reduction_of_lift L ((R'.fam G).2 (Cx.up_fam t.hi.2 G)) i) (swap_reduction_of_lift L ((R.fam G).2 (fc _ _)) i)
  · rw [Cx.ThinCarrierChartShear.ThinCarrierOverSide.L, swap_induced]
    exact (L.st _ G).1 _ _ ((NodeJetData.mod_op_iff_of_quasiInvertible (.unit (eventually_isUnit_cast_integerSwap i _)) _).2 w.md.1)
  obtain ⟨I', f⟩ := De.eventually_exists_choice f
  have b' := (f.and b).mono fun j a => And.intro (⟨_, a.1.1⟩ : AbcFoundations.JetTheory.Loc (Y j)) a.2
  have h : (us c).Sm Y := ⟨C', b'⟩
  have z : 0 ≤ AbcFoundations.HCone.ip (Cx.tb v t.a (Cx.nab v κ.D) (Cx.wid (NodeModuleSystem v) t.a (XX v (Cx.rw 0) t.a true))) (t.pt Y) := by
    have m := flat₂ J R (fc _ (c.K.pt _ Y))
    replace m := (congrArg _ (exK h).symm).trans (m.trans (exK h))
    refine le_trans ?_ (((c.red_sh v _).ip _ _).trans_eq (congrArg₂ _ x.symm ((reduction_extendPoint _).trans (congrArg _ (red_pt h)))))
    rw [← m, R.iso.1.cone_inner_map_map, widenedCopy_isometry.cone_inner_map_map, AbcFoundations.HCone.coneInner_comm]
    exact (wd_pos H I (rw_inj 0) _ h).trans_eq (((c.K.S.op_iso _ qγ).cone_inner_map_map _ _).symm.trans (congrArg₂ _ (Ca.op_pt h qγ) rfl))
  have sw : ∀ i x, AbcFoundations.HCone.ip (Cx.sw v t.a i x) (t.pt Y) = AbcFoundations.HCone.ip x (t.pt Y) := fun i x => (congrArg _ (swap_fixes_point h i).symm).trans ((swap_isometry i).cone_inner_map_map _ _)
  refine ⟨par_mem h, lift_reduction_eq_widenedCopy_point h L B, z, fun i => ⟨le_of_le_of_eq ?_ (sw i _).symm, le_of_le_of_eq ?_ (sw i _).symm⟩⟩
  · have := AbcFoundations.HCone.coneInner_box_superadditive (t.pt Y) (Cx.dq v t.a κ.T t.x) (Cx.tb v t.a (Cx.nab v κ.D) (Cx.wid (NodeModuleSystem v) t.a (XX v (Cx.rw 0) t.a true)))
    simp only [AbcFoundations.HCone.coneInner_comm (t.pt Y)] at this
    exact (add_nonneg (D.pos Y C' b') z).trans this
  · exact (lq_pos B (rw_inj 0) h (f.mono fun _ a => a.1) (w.new I' (f.mono fun _ a => a.2.symm)).1 fun y e V r => p _ _ _ _ y e V r (dl _)).trans_eq
      ((widen_iso.cone_inner_map_map _ _).symm.trans (congrArg _ (induced_point_eq h)))

end TranscendenceDegreeOne.E
