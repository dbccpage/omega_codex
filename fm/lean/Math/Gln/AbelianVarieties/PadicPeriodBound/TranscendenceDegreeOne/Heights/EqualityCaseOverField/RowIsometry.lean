import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EqualityCaseOverField
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseOverField.LeastHullPoint
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.SplitPointsOnCover
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.JetsToModules
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.CyclicModules
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.Nodes.PiecesOnBlocks
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.ShearsAndPermutations
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part02
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.SmallPolynomials

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc
open JetTheory (NameSampleSpace Ren coord iv nm FZ)
open HadamardCones (co IsClosedConvex)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
namespace Cx
variable {N : c.PartialDegreeName c.V c.σU} {e a q : BoxSides c.b c.V} {N' : ℕ → ℕ} {v : Win c.F}
section
variable {R : ℕ → Type} [∀ j, CommRing (R j)] (S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily) (M : ExponentialSizeIndexSets c.b)
def eX (α β γ μ : Type) : (((α × Unit) × β) × γ) × μ ≃ ((α × μ) × β) × γ :=
  ⟨fun x => (((x.1.1.1.1, x.2), x.1.1.2), x.1.2), fun y => ((((y.1.1.1, ()), y.1.2), y.2), y.1.1.2), fun _ => rfl, fun _ => rfl⟩
theorem ex_iso : Iso (ex S e M) := (De.lw.op_iso _ (De.quasiInvertible_of_equiv (ι := (c.SideAuxiliaryType (one c.b) e).mul M) (κ := c.SideAuxiliaryType M e) fun _ => eX _ _ _ _)).1.comp (De.lw.cp_iso _)
theorem widen_iso : Iso (wid (M := M) S e) :=
  (De.lw.op_iso _ (De.quasiInvertible_of_equiv (ι := (c.Fx.mul (M.mul e.ix)).mul c.β) (κ := c.SideAuxiliaryType M e) fun _ => ⟨fun x => (((x.1.1, x.1.2.1), x.2), x.1.2.2),
    fun y => ((y.1.1.1, y.1.1.2, y.2), y.1.2), fun _ => rfl, fun _ => rfl⟩)).1.comp ((De.lw.cp_iso _).comp
      ((De.lw.op_iso _ (De.quasiInvertible_of_equiv (ι := (M.mul e.ix).mul c.Fx) (κ := c.Fx.mul (M.mul e.ix)) fun _ => Equiv.prodComm _ _)).1.comp (De.lw.cp_iso _)))
theorem modular_swap_operator {y : S.X ((one c.b).mul e.ix)} (m : S.Mod e y) :
    S.Mod e (S.op (ι := ((one c.b).mul e.ix).mul M) (κ := M.mul e.ix) (fun _ => mx _ fun x => (x.2, x.1.2)) (S.cp 1 y)) := by
  have := (Lf.modular_op_kroneckerOne_iff c.H_top (De.quasiInvertible_of_equiv (S := S) (ι := (one c.b).mul M) (κ := M) fun _ => .punitProd _)).2 (Lf.modular_copies c.H_top m (μ := M) 1)
  rw [show Lf.k1 _ e.ix = _ from funext fun _ => JetModuleSystems.S.functionMatrix_kronecker _] at this
  exact (congrArg _ (De.mm (ι := ((one c.b).mul e.ix).mul M) (κ := ((one c.b).mul M).mul e.ix) (μ := M.mul e.ix) (fun _ => De.eV _ _ _)
    (fun _ => (Equiv.punitProd _).prodCongr (.refl _)) (S.cp 1 y))).mp this
theorem q_sw₃ {ι ν : ExponentialSizeIndexSets c.b} : S.AsymptoticMatrixCondition (swM R ι ν M) := De.quasiInvertible_of_equiv (ι := (ι.mul ν).mul M) (κ := (ι.mul M).mul ν) fun _ => De.eV _ _ _
theorem induction_isometry {ι : ExponentialSizeIndexSets c.b} : Iso (Lf.WideningByCopies S (ι := ι) (e := e) (μ := M) 1) := (De.lw.op_iso _ (q_sw₃ S M)).1.comp (De.lw.cp_iso _)
theorem rename_copy_of_rename_eq {ι : ExponentialSizeIndexSets c.b} {g} {x : S.X ι} (E : S.ren g x = x) : S.ren g (S.cp (ν := M) 1 x) = S.cp 1 x := by
  have := (De.lw.rename_copies_rename₂ (ν := M) 1 g 1 x).trans ((congrArg (S.cp · x) (funext₂ fun _ _ => by simp)).trans (De.lw.rename_copies_rename₂ 1 1 g x).symm)
  rwa [E, De.lw.rename_one₂ 1 (.of_forall fun _ => rfl), De.lw.rename_one₂ 1 (.of_forall fun _ => rfl)] at this
theorem rename_induction_of_fixed {ι : ExponentialSizeIndexSets c.b} {g} {x : S.X ι} (E : S.ren g x = x) : S.ren g (Lf.WideningByCopies S (e := e) (μ := M) 1 (S.cp 1 x)) = Lf.WideningByCopies S 1 (S.cp 1 x) :=
  (De.lw.rename_operator_comm g _ (q_sw₃ S M) _).trans (congrArg _ (rename_copy_of_rename_eq _ _ (rename_copy_of_rename_eq _ _ E)))
variable {S M}
theorem o₂_ex {t : Mat R M M} (p : S.AsymptoticMatrixCondition t) (y) : o₂ S e (De.o1 c.Fx t) (ex S e M y) = ex S e M y := by
  have := (De.sub (S := S) (ι := (c.SideAuxiliaryType (one c.b) e).mul M) (κ := (c.SideAuxiliaryType (one c.b) e).mul M) (s := De.o1 _ t) (t := De.k1 e.ix (De.k1 c.β (De.o1 c.Fx t)))
    (fun _ => eX _ _ _ _) (fun _ => eX _ _ _ _) (fun j y x => by
      simp only [eX, Equiv.coe_fn_mk, kroneckerMap_apply, one_apply, Prod.ext_iff, and_true, ite_and]
      split_ifs <;> simp) (.inl (De.lw.quasiIso_kronecker _ _ De.q1 p))).2 (S.cp 1 y)
  rw [De.lw.copies_operator_compat 1 1 _ _ De.q1 p (.of_forall fun _ _ _ _ => rfl), De.lw.op_one] at this
  exact this.symm
end
theorem lift_row_isometry (L : Lift v a e q) : Iso fun y => frobeniusPowerSum v a e q (ex (NodeModuleSystem v) e (P v) y) := (L.iso _).1.comp (ex_iso _ _)
def sE (c : Cx A Φ K l k δ Ax) (i j : ℕ) : c.LevelRowIndex j ≃ c.LevelRowIndex j := (Equiv.refl _).prodCongr (.addRight (Fin.ofNat _ (i * card (c.V → Fin (2 * k)))))
abbrev rowSwapMatrix (v : Win c.F) (i : ℕ) : Mat (fun j => (v j).k) (P v) (P v) := fun j => tq v j (.lin (mx (v j).k (sE c i j))ᵀ)
theorem rowSwap_eq_op_rowSwapMatrix (i) : sw v a i = (NodeModuleSystem v).op (De.k1 a.ix (De.k1 c.β (De.o1 c.Fx (rowSwapMatrix v i)))) := rfl
theorem quasiInvertible_rowSwapMatrix (i) : (NodeModuleSystem v).AsymptoticMatrixCondition (rowSwapMatrix v i) := De.qU (.of_forall fun j => isUnit_affineActionMatrix (IsUnit.map Aff.lin (.of_mul_eq_one (mx _ (sE c i j).symm)ᵀ (by
  rw [← transpose_mul, JetModuleSystems.S.functionMatrix_mul, Equiv.symm_comp_self]; exact (congrArg _ JetModuleSystems.S.functionMatrix_id₂).trans transpose_one))))
theorem quasiInvertible_kronecker_rowSwapMatrix (i) : (NodeModuleSystem v).AsymptoticMatrixCondition (De.k1 a.ix (De.k1 c.β (De.o1 c.Fx (rowSwapMatrix v i)))) := De.qk (De.qk (De.lw.quasiIso_kronecker _ _ De.q1 (quasiInvertible_rowSwapMatrix i)))
theorem swap_isometry (i) : Iso (sw v a i) := (De.lw.op_iso _ (quasiInvertible_kronecker_rowSwapMatrix i)).1
theorem kronecker_four_mul {R X M β ν : Type} [CommRing R] [Fintype X] [Fintype M] [Fintype β] [Fintype ν] [DecidableEq X] [DecidableEq β] [DecidableEq ν] (s t : Matrix M M R) :
    (((1 : Matrix X X R) ⊗ₖ s) ⊗ₖ (1 : Matrix β β R)) ⊗ₖ (1 : Matrix ν ν R) * (((1 : Matrix X X R) ⊗ₖ t) ⊗ₖ (1 : Matrix β β R)) ⊗ₖ (1 : Matrix ν ν R) =
      ((1 ⊗ₖ (s * t)) ⊗ₖ 1) ⊗ₖ 1 := by simp only [← mul_kronecker_mul, Matrix.one_mul]
theorem rowSwapMatrix_mul (i i' j) : rowSwapMatrix v i j * rowSwapMatrix v i' j = rowSwapMatrix v (i + i') j := (affineActionMatrix_mul _ _).symm.trans (congrArg _ ((map_mul Aff.lin _ _).symm.trans (congrArg _ (by
  rw [← transpose_mul, JetModuleSystems.S.functionMatrix_mul]
  exact congrArg (fun f => (mx _ f)ᵀ) (funext fun x => Prod.ext rfl (Fin.ext (by simp [sE, Fin.val_add, add_mul, add_assoc, add_comm, add_left_comm])))))))
theorem rowSwap_add (i i' z) : sw v a i (sw v a i' z) = sw v a (i + i') z := by
  rw [rowSwap_eq_op_rowSwapMatrix, rowSwap_eq_op_rowSwapMatrix, rowSwap_eq_op_rowSwapMatrix, ← De.lw.op_mul _ _ (quasiInvertible_kronecker_rowSwapMatrix i) (quasiInvertible_kronecker_rowSwapMatrix i')]
  exact congrArg ((NodeModuleSystem v).op · z) (funext fun j => (kronecker_four_mul _ _).trans (by rw [rowSwapMatrix_mul]))
theorem rowSwap_zero (z) : sw v a 0 z = z := (swap_isometry 0).1.injective (rowSwap_add 0 0 z)
theorem swap_lift (L : Lift v a e q) (i y) : sw v a i (lf v a e q y) = lf v a e q y :=
  ((L.iso _).2.2.1 _ (De.o1 c.Fx (rowSwapMatrix v i)) _ (De.lw.quasiIso_kronecker (S := NodeModuleSystem v) _ _ De.q1 (quasiInvertible_rowSwapMatrix i))).symm.trans (congrArg _ (o₂_ex (quasiInvertible_rowSwapMatrix i) _))
theorem rw_inj : ∀ᶠ j in c.UU, Function.Injective (rw (c := c) 0 j) := by
  filter_upwards [c.J_top.eventually_gt_atTop (Finset.univ.sup fun x : c.V → Fin (2 * k) => lex x)] with j h x y E
  have l : ∀ x : c.V → Fin (2 * k), lex x < c.J j := fun x => (Finset.le_sup (Finset.mem_univ x)).trans_lt h
  have := congrArg (·.2.1) E
  simp only [rw, zero_mul, zero_add, Fin.val_ofNat, Nat.mod_eq_of_lt (l _)] at this
  exact Prod.ext (Subtype.ext (congrArg Prod.fst E)) (Vl.lex_inj.1 this)
abbrev hS (v : Win c.F) (y : c.K.S.X (c.O e)) := (NodeModuleSystem v).op (ι := (c.O e).mul (WindowMonomialIndex v)) (κ := (WindowMonomialIndex v).mul e.ix) (fun _ => mx _ fun x => (x.2, x.1.2)) ((NodeModuleSystem v).cp 1 (c.red v y))
theorem widening_over_field {M : ExponentialSizeIndexSets c.b} (y) : wid (M := M) c.S e y = cop c.K.S (c.Fx.mul c.β) Nw.fW (fun j x => c.π j (c.eF j x.1)) y := Nw.widen_unitIndex c.K.S _ y
theorem lift_induced (L : Lift v a e q) {y : c.K.S.X (c.O e)} (m : c.S.Mod e y) : lf v a e q (wid c.S e y) = wid (NodeModuleSystem v) a ((NodeModuleSystem v).op (frM _ (P v) a e q) ((NodeModuleSystem v).cp 1 (hS v y))) := by
  have b : IsAlmostBijective ((c.O e).mul (P v)) ((P v).mul e.ix) fun _ x => (x.2, x.1.2) := .of (fun _ x => (((), x.2), x.1)) (fun _ _ => rfl) fun _ _ => rfl
  rw [← L.wid _ _ (modular_swap_operator _ _ (NodeJetData.mod_red (c.g.r.D v) m)), lf, show c.red v (wid c.S e y) = _ from (congrArg _ (widening_over_field y)).trans (red_cop c.g.toGlobalLocalConeSystem Nw.bjW.1 Nw.bjW.2 _ _), Nw.widen_eq₂]
  exact congrArg _ (cop_comm (c.pl v).S Nw.bjW _ 1 (.of (fun _ => (eX _ _ _ _).symm) (fun _ _ => rfl) fun _ _ => rfl) b Nw.bjW
    (.of_forall fun _ _ _ => ⟨.one_left _, fun _ => rfl⟩) _)
theorem rename_point_eq_of_invariant {Γ : ℕ → Type} {Y : ∀ j, NameSampleSpace → Γ j} {C : ℝ} (b : ∀ᶠ j in c.UU, JetTheory.Loc (Y j) ∧ JetTheory.H (Y j) ≤ C * c.lg j) {r} (E : ∀ᶠ j in c.UU, vm r Y j = Y j)
    (ι : ExponentialSizeIndexSets c.b) : c.K.S.ren r (c.K.pt ι Y) = c.K.pt ι Y := by
  let u : Ca.Ut c.b := ⟨c.lg, fun _ => Real.log_natCast_nonneg _, c.tendsto_logScale_atTop₃⟩
  have sm : u.Sm Y := ⟨C, b⟩
  exact (Ca.ren_pt (S := c.K.S) (ι := ι) sm r).trans (c.K.S.par_congr (sm.vm r).tight (E.mono fun j E => funext fun _ => congrArg (u.fz _ j) E))
theorem eq_induced_copy {M : ExponentialSizeIndexSets c.b} (x : c.S.X M) : cn c.S e x = wid c.S e (c.S.cp 1 x) :=
  have : cn (M := M) c.S e x = cop c.K.S (c.Fx.mul c.β) Nw.fW (fun j x => c.π j (c.eF j x.1)) (c.K.S.cp 1 x) := Nw.cn₀ c.K.S _ x
  this.trans (widening_over_field _).symm
theorem perp_par {h : HullContext c.toRc c.V} (p : h.Prd) {y : c.K.S.X (c.O e)} (G : IsG (dw k false) N.G e y) (s : ∀ᶠ j in c.UU, ∀ u, e.e j u * c.τ j ^ 5 ≤ c.Q j)
    {Γ : ℕ → Type} {Y : ∀ j, NameSampleSpace → Γ j} {C : ℝ} (f : c.Fr N.I Y) (b : ∀ᶠ j in c.UU, JetTheory.H (Y j) ≤ C * c.lg j) : ip (wid c.S e y) (par e Y) = 0 := by
  obtain ⟨I, d, o⟩ := TE.fr_dep f
  rw [par, eq_induced_copy, (widen_iso _ _).cone_inner_map_map, ← (induction_isometry c.S (one c.b)).cone_inner_map_map, coneInner_comm]
  exact p.perp N false (fun _ => 2 * k) (one c.b) e y I _ (fun _ => le_rfl) (TE.namesDisjoint_symm o) G s (Lf.modular_copies c.H_top ((Lf.vw c.H_top c.S c.V).const e (Lf.JetModuleFamily _ e) _).1 1)
    fun g k => rename_induction_of_fixed c.S _ (rename_point_eq_of_invariant ((TE.fr_loc f).and b) (TE.rename_eq_of_keeps k d) _)
theorem induced_copy_eq {M : ExponentialSizeIndexSets c.b} (x : (NodeModuleSystem v).X M) : wid (NodeModuleSystem v) a ((NodeModuleSystem v).cp 1 x) = cn (NodeModuleSystem v) a x := by rw [Nw.widen_eq₂, Nw.splitPoint_aux_eq]; rfl
theorem norm_lift₂ (L : Lift v a e q) (y) : nrm (lf v a e q y) = nrm y := ((lift_row_isometry L).nrm_eq (c.red v y)).trans ((c.red_sh v _).2.1 y)
theorem rows_X {T z h W} (D : Deep v a (Uz δ) T z) (o : New v (Base (c := c)) W) (p : ∃ θ, RepresentsInCoordinates (NodeModuleSystem v) (ρq v) a 1 (tw' v h) θ) :
    0 ≤ ip (tb v a h (wid (NodeModuleSystem v) a (XX v (rw 0) a false))) (wid (NodeModuleSystem v) a (nb v a (dw (V := c.V) (σ := c.σU) k false) W)) := by
  have dl : HullContext.DepthCondition k (dw (V := c.V) (σ := c.σU) k false) := fun _ => (if_neg (by simp)).trans_le (Nat.sub_le _ _)
  rw [XX, induced_copy_eq]
  exact (D.rows _ _ (rw 0) dl rw_inj).2 _ _ W h dl o p _ (.inr rfl)
theorem key_at {κ : ThinCarrierChartShear N' v} (t : κ.ThinCarrierOverSide e) {y : c.K.S.X (c.O e)} (L : Lift v t.a e t.q) (m : c.S.Mod e y) (o : c.DisjointNames N.I (Base (c := c)))
    (d : Nod v (rw 0) t.a N e t.q y ((NodeModuleSystem v).op (frM _ (P v) t.a e t.q) ((NodeModuleSystem v).cp 1 (hS v y)))) (D : Deep v t.a (Uz δ) κ.T (dq v t.a κ.T t.x)) (x : CarrierChartLaws t (dq v t.a κ.T t.x))
    (G : LiftsAndTestPointProducts t N) (X : RowAtomsProperty t) {C : ℝ} (f : c.Fr N.I fun j ω α => letterCount₂ (c := c) N' (Uz δ) j α ω) (b : ∀ᶠ j in c.UU, JetTheory.H (fun ω α => letterCount₂ (c := c) N' (Uz δ) j α ω) ≤ C * c.lg j)
    (z : ip (t.lf (wid c.S e y)) (t.lf (FZ' e N')) = 0) : Key t N y := fun p => by
  obtain ⟨-, E, g₁, g₂⟩ := G.2 _ C f b
  obtain ⟨x₁, x₂, x₃, x₄⟩ := X _ rfl
  have w := lift_induced L m
  have n := (norm_lift₂ L (wid c.S e y)).trans ((widen_iso c.S _).nrm_eq y)
  have r := rows_X D (d.new _ o).2 t.ch.2.1
  have bx := congrArg (wid (NodeModuleSystem v) t.a) d.box.1
  have p₁ := x.pos _ C ((TE.fr_loc f).and b)
  have p₂ := (g₂ 0).2
  rw [x₂, ← d.eq, ← w] at r
  rw [(widen_iso _ _).box, (widen_iso _ _).box, ← w] at bx
  rw [ThinCarrierChartShear.ThinCarrierOverSide.L, rowSwap_zero] at p₂
  rw [← E] at p₁ p₂ g₁
  rw [← n]
  exact Co.key (sw v t.a) swap_isometry rowSwap_add rowSwap_zero (fun i => swap_lift L i _) (fun i => swap_lift L i _) p p₁ g₁ p₂ (x.box _ E) x₁ x₃ x₄ bx r z
end Cx

end TranscendenceDegreeOne.E
