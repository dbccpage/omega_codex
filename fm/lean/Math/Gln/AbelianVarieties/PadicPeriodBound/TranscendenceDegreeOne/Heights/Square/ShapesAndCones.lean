import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.Square
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Branches.SumOfCopies
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ValuesAtCentres
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.ChangeOfCentreEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.ValuesOnModules
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.CellsAndAtoms
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.Variance
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ReadingsOnGrid
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.Renamings

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
open JetTheory (NameSampleSpace Ren coord iv nm)
open HadamardCones (IsometryFamily co)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open JetTheory (Loc Indep FunOf pair variableMap₂)
open JetTheory.FiniteVariables X HadamardCones
namespace Si
theorem exists_choice_eventually {l : Filter ℕ} {P : ℕ → Type} [∀ j, Nonempty (P j)] {r : ∀ j, P j → Prop} (h : ∀ᶠ j in l, ∃ y, r j y) : ∃ f : ∀ j, P j, ∀ᶠ j in l, r j (f j) :=
  ⟨fun j => epsilon (r j), h.mono fun _ => epsilon_spec⟩
section
variable {X : Type*} [MetricSpace X] [Hadamard X] [HCone X] {E : IsometryFamily X} {x a a₁ a₂ : X} {C B : Set X}
theorem square (m : a₁ ∈ E.Fix) (p : nrm a₁ ^ 2 ≤ ip a₁ a₂) (q : ip a₂ (E.av a) ≤ ip a₁ (E.av a)) (d : dist a a₂ ^ 2 ≤ dist (E.av a) a₁ ^ 2) :
    a ⊞₂ a₁ = E.av a ⊞₂ a₂ := eq_of_sq (by
  have u := coneInner_box_superadditive (E.av a ⊞₂ a₂) a a₁
  have v := coneInner_box_superadditive a (E.av a) a₂
  have w := coneInner_box_superadditive a₁ (E.av a) a₂
  rw [coneInner_comm _ a, coneInner_comm _ a₁, coneInner_comm _ (a ⊞₂ a₁)] at u
  rw [dist_sq_eq, dist_sq_eq] at d
  rw [nrm_box_sq, nrm_box_sq]
  linarith [IsometryFamily.inner_le_inner_average m a, (E.norm_mean_le_and_inner_mean_eq_sq a).2, coneInner_comm a₁ (E.av a), coneInner_comm a₂ (E.av a)])
theorem perp_singleton_of_subset_cone (k : IsClosedUnderAddSmul C) (o : ∀ z ∈ C, ip x z = 0) (l : B ⊆ C) : Perp {x} B := .of_le (isCone_ray₂ x) k (Set.singleton_subset_iff.2 ⟨1, one_smul _ _⟩) l
  (by rintro _ rfl y m; exact (o y (l m)).ge) (by rintro _ ⟨r, rfl⟩ y m; simp [coneInner_smul_left, o y m])
end
section
variable {b : PeriodBoundConeSystems.Base} {s : Ca.Ut b} {k : ℕ → Type} [∀ j, Field (k j)] {S : Sys (fun _ => A.toLeveledPartitionPartyModel) b k} {ι : ExponentialSizeIndexSets b} {σ : Type} [Fintype σ] {m : ℕ → ℕ} {Δ : ℕ → Type}
theorem pt_pos {Y : Ca.Vr fun j => σ → ZMod (m j)} {Y' : Ca.Vr Δ} (u : ∀ᶠ j in (b.U : Filter ℕ), ∃ _ : NeZero (m j), JetTheory.Unif (Y j)) (h : s.Sm Y) (h' : s.Sm Y') :
    0 ≤ ip (s.pt S ι Y) (s.pt S ι Y') := by
  obtain ⟨E, e⟩ := exists_choice_eventually (show ∀ᶠ j in (b.U : Filter ℕ), ∃ E : NameSampleSpace → σ → ZMod (m j), (JetTheory.H E = JetTheory.H (Y j) ∧ Indep E (pair (Y j) (Y' j))) ∧
      Indep (fun ω => E ω + Y j ω) (Y' j) ∧ Indep (fun ω => E ω + Y j ω) E from (u.and h'.loc).mono fun j ⟨⟨_, u⟩, l⟩ =>
    let ⟨_, ua, i⟩ := Ca.exists_fresh (Γ := σ → ZMod (m j)) (u.1.pair l)
    ⟨_, ⟨ua.H.trans u.H.symm, i⟩, (JetTheory.ShiftOrder.shift ua i Prod.fst).2.mono (funOf_refl _) (funOf_snd _ _), by
      simpa only [add_comm, id] using (JetTheory.ShiftOrder.shift u (i.mono (funOf_refl _) (funOf_fst _ _)).symm id).2⟩)
  have a : s.Sm E := h.imp fun _ h => (h.and e).mono fun _ h => ⟨h.2.1.2.1, h.2.1.1.trans_le h.1.2⟩
  have a' : s.Sm fun j ω => E j ω + Y j ω := (a.pair h).mono (.of_forall fun _ _ _ z => congrArg₂ (· + ·) (congrArg Prod.fst z) (congrArg Prod.snd z))
  obtain ⟨C, k, o, f⟩ := Ca.pt_perp (S := S) (ι := ι) (Y' := Ca.pr2 Y Y') a (e.mono fun _ e => e.1.2)
  have f' := f h' (.of_forall fun _ => funOf_snd _ _)
  rw [← (perp_singleton_of_subset_cone k o (Set.pair_subset (f h (.of_forall fun _ => funOf_fst _ _)) f')).assoc.2.2.1,
    ← (Ca.pt_indep a h (e.mono fun _ e => e.1.2.mono (funOf_refl _) (funOf_fst _ _))).2, Ca.pt_congr (Y' := Ca.pr2 (fun j ω => E j ω + Y j ω) E) (a.pair h)
      (.of_forall fun j => ⟨fun _ _ z => ?_, fun _ _ z => ?_⟩), (Ca.pt_indep a' a (e.mono fun _ e => e.2.2)).2, coneInner_comm]
  · refine le_trans ?_ (coneInner_box_superadditive _ _ _)
    rw [coneInner_comm, (Ca.pt_indep a' h' (e.mono fun _ e => e.2.1)).1, coneInner_comm, o _ f', add_zero]
  all_goals obtain ⟨z, z'⟩ := Prod.ext_iff.1 z
  · exact Prod.ext z' (add_left_cancel (z.trans (congrArg (· + _) z'.symm)))
  · exact Prod.ext (congrArg₂ (· + ·) z z') z
end
section
variable {b : PeriodBoundConeSystems.Base} {R : ℕ → Type} [∀ j, CommRing (R j)] {S : UltrafilterModuleSystem b R CoverAuxTypeFamily} {ι κ ν : ExponentialSizeIndexSets b} {ρ ρ' : RenamingFamily ι} {y y' : S.X ((one b).mul ν)}
abbrev UnitSwapReindexing (ι ν : ExponentialSizeIndexSets b) : IndexEquiv₂ (((one b).mul ν).mul ι) (ι.mul ν) := fun _ => ⟨fun x => (x.2, x.1.2), fun y => (((), y.2), y.1), fun _ => rfl, fun _ => rfl⟩
theorem spread_eq_reindex_copy : renamedCopies S ρ y = om S (UnitSwapReindexing ι ν) (S.cp ρ y) := rfl
theorem spread_isometry (ρ : RenamingFamily ι) : Iso (renamedCopies S (ν := ν) ρ) := (reindex_isometry_surjective (UnitSwapReindexing ι ν)).1.comp ((X.lw S).cp_iso ρ)
theorem rename_spread_of_intertwine (g g') (h : ∀ q : ∀ j, ι.ι j, ∀ᶠ j in (b.U : Filter ℕ), g j * ρ j (q j) = ρ' j (q j) * g' j) : S.ren g (renamedCopies S ρ y) = renamedCopies S ρ' (S.ren g' y) := by
  have a := (X.lw S).rename_copies_rename₂ ρ g 1 y
  rw [renaming_one_apply₂] at a
  rw [spread_eq_reindex_copy, (X.lw S).rename_operator_comm _ _ (.equiv _), a]
  refine congrArg _ (TX.copies_eq_of_renaming_eq fun q => ?_)
  rw [← (X.lw S).ren_mul, ← (X.lw S).rename_one₂ (((fun j => ρ' j (q j)) * g') * (fun j => g j * ρ j (q j) * (1 : ℕ → Ren) j)⁻¹) ((h q).mono fun j h => by simp [h]) (S.ren _ y),
    ← (X.lw S).ren_mul, inv_mul_cancel_right]
theorem reindex_spread (E : IndexEquiv₂ ι κ) : om S (ι := ι.mul ν) (κ := κ.mul ν) (fun j => (E j).prodCongr (.refl _)) (renamedCopies S ρ y) = renamedCopies S (fun j x => ρ j ((E j).symm x)) y := by
  have a := (X.lw S).copies_operator_compat ρ (fun j x => ρ j ((E j).symm x)) (fun _ => 1) _ .one (.equiv E) (.of_forall fun j x' x r => by
    obtain rfl : x' = _ := by_contra fun z => r (if_neg z)
    rw [Equiv.symm_apply_apply]) y
  rw [(X.lw S).op_one] at a
  rw [spread_eq_reindex_copy, spread_eq_reindex_copy, ← a]
  refine op_op_eq_of_mul_eq₂ (.equiv _) (.equiv _) (.equiv _) ((X.lw S).quasiIso_kronecker _ _ .one (.equiv E)) (.of_forall fun j => ?_) _
  rw [← MumfordTateTateForms.N.functionMatrix_id, MumfordTateTateForms.N.functionMatrix_kronecker, MumfordTateTateForms.N.functionMatrix_mul_functionMatrix, MumfordTateTateForms.N.functionMatrix_mul_functionMatrix]; rfl
theorem op_spread_two : S.op (ι := (ι.mul ((one b).mul ν)).mul κ) (κ := ((ι.mul (one b)).mul κ).mul ν) (fun _ => mx _ fun x => (((x.1.1, x.1.2.1), x.2), x.1.2.2))
    (S.cp 1 (S.op (ι := ((one b).mul ν).mul ι) (κ := ι.mul ((one b).mul ν)) (fun _ => mx _ Prod.swap) (S.cp ρ y))) = renamedCopies S (ι := (ι.mul (one b)).mul κ) (fun j x => ρ j x.1.1) y := by
  let E : IndexEquiv₂ (ι.mul κ) ((ι.mul (one b)).mul κ) := fun _ => (Equiv.prodPUnit _).symm.prodCongr (.refl _)
  let E₁ : IndexEquiv₂ (((one b).mul ν).mul ι) (ι.mul ((one b).mul ν)) := fun _ => Equiv.prodComm _ _
  let E₂ : IndexEquiv₂ ((ι.mul ((one b).mul ν)).mul κ) (((ι.mul (one b)).mul κ).mul ν) := fun _ => ((Equiv.prodAssoc _ _ _).symm.prodCongr (.refl _)).trans (Lf.asE _ _ _)
  let E₃ : IndexEquiv₂ ((((one b).mul ν).mul ι).mul κ) (((one b).mul ν).mul (ι.mul κ)) := fun _ => Equiv.prodAssoc _ _ _
  have u := reindex_spread (S := S) (y := y) (ρ := fun j (x : (ι.mul κ).ι j) => (1 : RenamingFamily κ) j x.2 * ρ j x.1) E
  have v : om S E₃ (S.cp 1 (S.cp ρ y)) = _ := (X.lw S).cp_cp ρ 1 y
  rw [spread_eq_reindex_copy, ← v, reindex_reindex_trans, reindex_reindex_trans] at u
  refine Eq.trans ?_ (u.trans (congrArg (renamedCopies _ · y) (funext₂ fun _ _ => one_mul _)))
  exact (congrArg (om S E₂) (reindex_copy E₁ _).symm).trans (reindex_reindex_trans _ E₂ _)
theorem swap_copy_copy (ρ : RenamingFamily κ) (x : S.X ι) : S.op (swM R ι ν κ) (S.cp ρ (S.cp 1 x)) = S.cp 1 (S.cp ρ x) := by
  let E₁ : IndexEquiv₂ ((ι.mul κ).mul ν) ((ι.mul ν).mul κ) := fun _ => Lf.asE _ _ _
  let E₂ : IndexEquiv₂ ((ι.mul ν).mul κ) ((ι.mul κ).mul ν) := fun _ => Lf.asE _ _ _
  rw [← Lf.op_swap_copies_copies]
  exact (reindex_reindex_trans E₁ E₂ _).trans ((congrArg (S.op · _) (funext fun _ => MumfordTateTateForms.N.functionMatrix_id)).trans ((X.lw S).op_one _))
theorem keeps_polynomial_matrix_of_modular {V : Type} [Fintype V] [DecidableEq V] {e : BoxSides b V} (H : Tendsto b.H₀ b.U atTop) {u : S.X (ι.mul e.ix)} (m : S.Mod e u)
    (f : ∀ j, Option (κ.ι j) → Matrix (κ.ι j) (κ.ι j) (MvPolynomial V (R j))) : Lf.IsStableUnderMatrixSets S (ι := (ι.mul κ).mul e.ix)
      (fun j => Set.range fun i => truncatedMulMatrix (e.e j) (e.e j) ((1 : Matrix (ι.ι j) (ι.ι j) (MvPolynomial V (R j))) ⊗ₖ f j i)) (Lf.WideningByCopies S 1 u) := Lf.isStableUnderMatrixSets_of_span fun T h => by
  choose r z using fun j => (Submodule.mem_span_range_iff_exists_fun _).1 (h j)
  refine (Lf.le_copies_of_modular H m fun j => ∑ i, r j i • f j i).congr (.of_forall fun j => ?_)
  rw [← z, eq_comm]
  change Lf.atL (Lf.JetModuleFamily R e j) (Vl.oneKronecker (ι.ι j) (∑ i, r j i • f j i)) = ∑ i, r j i • Lf.atL (Lf.JetModuleFamily R e j) (Vl.oneKronecker (ι.ι j) (f j i))
  simp only [Lf.oneKronecker_sum_smul, map_sum, map_smul]
theorem grade_spread : S.gr (ι := ι.mul ν) (fun _ x => equivFin _ x.1) (fun j x => (ρ j x.1)⁻¹) (renamedCopies S ρ y) = renamedCopies S 1 y := by
  have f : ∀ {κ : ExponentialSizeIndexSets b} (e : ∀ j, κ.ι j → ι.ι j), IsConstantOnFibres (ι := κ) (fun j x => (equivFin _ (e j x) : ℕ)) fun j x => (ρ j (e j x))⁻¹ := fun e j x x' z => by
    simp only [(equivFin _).injective (Fin.ext z)]
  rw [spread_eq_reindex_copy, (X.lw S).gr_op (ι := ((one b).mul ν).mul ι) _ _ _ _ _ _ (f (κ := ((one b).mul ν).mul ι) fun _ x => x.2) (f (κ := ι.mul ν) fun _ x => x.1) (.equiv (UnitSwapReindexing ι ν)) (.of_forall fun j => ⟨fun u x => ?_, fun u x r => ?_⟩),
    (X.lw S).grading_copies_compat 0 _ 1 _ ρ 1 (fb _) (f (κ := ((one b).mul ν).mul ι) fun _ x => x.2) (by simp) (by simp), (X.lw S).gr_zero]
  · rfl
  · by_cases h : u = UnitSwapReindexing ι ν j x
    · subst h; simp [mx]
    · simp only [mx, if_neg h, ite_self, implies_true, and_self]
  · obtain rfl : u = _ := by_contra fun z => r (if_neg z)
    rfl
end
variable {e : BoxSides c.b c.V} {N : c.PartialDegreeName c.V c.σU} {Γ : ℕ → Type} {Y : Ca.Vr Γ} {t : ∀ j, c.AffineMapsAtLevel j}
theorem matrixOfMap_kronecker_one {k α β γ : Type} [CommRing k] [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ] (f : α → β) : mx k f ⊗ₖ (1 : Matrix γ γ k) = mx k (Prod.map f id) := by
  rw [← MumfordTateTateForms.N.functionMatrix_id, MumfordTateTateForms.N.functionMatrix_kronecker]
abbrev wz (y : c.S.X (c.O e)) : c.S.X (c.F₁.mul e.ix) :=
  c.S.op (Lf.k1 (ι := (one c.b).mul c.Fx) (κ := c.F₁) (fun _ => mx _ Prod.swap) e.ix) (Lf.WideningByCopies c.S (fun j x => c.π j (c.eF j x)) y)
theorem widen_eq₂ (y : c.S.X (c.O e)) : wid c.S e y = Lf.WideningByCopies c.S 1 (wz y) := by
  have p := (Lf.qi1 (Ca.swap_matrix_quasiIsometry (c := c) (ι := one c.b) (κ := c.Fx)) e.ix).mul UltrafilterModuleSystem.quasiIso_swap₂
  rw [Cx.wid, Cx.ind, Lf.WideningByCopies, wz, Lf.WideningByCopies, ← (X.lw c.S).op_mul _ _ (Lf.qi1 Ca.swap_matrix_quasiIsometry _) UltrafilterModuleSystem.quasiIso_swap₂, ← Lf.cp1 Ca.swap_matrix_quasiIsometry, ← Lf.cp1 p]
  exact Lf.op_sq (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (ι := (c.Fx.mul (c.O e)).mul c.β) (κ := c.SideAuxiliaryType (one c.b) e) fun _ => ((Equiv.prodAssoc _ _ _).symm.prodCongr (.refl _)).trans (Lf.asE _ _ _))
    (Lf.qi1 Ca.swap_matrix_quasiIsometry _) UltrafilterModuleSystem.quasiIso_swap₂ (Lf.qi1 p _) (.of_eq (.of_forall fun j => by simp only [Lf.k1, swM, matrixOfMap_kronecker_one, MumfordTateTateForms.N.functionMatrix_mul_functionMatrix]; rfl)) _
variable (c) in
theorem HT : Tendsto c.b.H₀ c.b.U atTop := tendsto_atTop_mono' _ c.H₀_ge ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.comp c.τ_top))
theorem isModule_inducedPoint {y : c.S.X (c.O e)} (m : c.S.Mod e y) : c.S.Mod e (wz y) := (Lf.modular_op_kroneckerOne_iff (HT c) Ca.swap_matrix_quasiIsometry).2 (Lf.modular_copies (HT c) m _)
variable (c) in
abbrev ρF : RenamingFamily c.F₁ := fun j x => c.π j (c.eF j x.1)
theorem widen_eq_spread (y : c.S.X (c.O e)) : wid c.S e y = renamedCopies c.S (ι := c.F₁.mul c.β) (fun j x => ρF c j x.1) y := op_spread_two
theorem widen_iso : Iso (wid c.S e (M := one c.b)) := funext (widen_eq_spread (e := e)) ▸ spread_isometry _
theorem widen_copy_eq_const (x : c.S.X (one c.b)) : wid c.S e (c.S.cp 1 x) = cn c.S e x := by
  rw [widen_eq₂, wz, Lf.WideningByCopies, Lf.WideningByCopies, swap_copy_copy, Lf.cp1 Ca.swap_matrix_quasiIsometry, swap_copy_copy]; rfl
abbrev pq (a : BoxSides c.b c.V) (Y : Ca.Vr Γ) : c.S.X (c.O a) := (Ca.ut c.toRc).pt c.K.S (c.O a) Y
abbrev Sm (c : Cx A Φ K l k δ Ax) (Y : Ca.Vr Γ) := (Ca.ut c.toRc).Sm Y
theorem copy_point_eq_copiedPoint (h : Sm c Y) : c.S.cp 1 (c.K.pt (one c.b) Y) = pq e Y := Ca.cp_pt (S := c.K.S) h (.of_forall fun _ _ => ⟨funOf_refl _, funOf_refl _⟩)
theorem partitionPoint_eq_widen_copiedPoint (h : Sm c Y) : par e Y = wid c.S e (pq e Y) := by rw [← copy_point_eq_copiedPoint h, widen_copy_eq_const]; rfl
theorem modular_copiedPoint (h : Sm c Y) : c.S.Mod e (pq e Y) := copy_point_eq_copiedPoint (e := e) h ▸ ((Lf.vw (HT c) c.S c.V).const e (Lf.JetModuleFamily _ e) _).1
theorem family_widen (G : c.cov.Good e) {y} (m : c.S.Mod e y) : Fam e (wid c.S e (M := one c.b) y) := by
  rw [widen_eq₂]
  exact ⟨G, Lf.modular_copies (HT c) (isModule_inducedPoint m) _, keeps_polynomial_matrix_of_modular (HT c) (isModule_inducedPoint m) c.cov.a⟩
abbrev rE (t : ∀ j, c.AffineMapsAtLevel j) : IndexEquiv₂ c.F₁ c.F₁ := fun j => (((c.eF j).trans (.mulRight (PeriodBoundGradedLattices.unitOrOne₂ (t j)))).trans (c.eF j).symm).prodCongr (.refl _)
theorem rightProductMap_eq : rightProductMap e t = o₂ c.S e (ι := c.F₁) (κ := c.F₁) fun j => mx K (rE t j) :=
  congrArg (o₂ c.S e (ι := c.F₁) (κ := c.F₁)) (funext fun j => show c.pm K (t j) ⊗ₖ (1 : Matrix Unit Unit K) = mx K (rE t j) from matrixOfMap_kronecker_one _)
theorem rightProductMap_eq_reindex : rightProductMap e t = om c.S (ι := c.SideAuxiliaryType (one c.b) e) (κ := c.SideAuxiliaryType (one c.b) e) fun j => ((rE t j).prodCongr (.refl _)).prodCongr (.refl _) := by
  rw [rightProductMap_eq]; exact congrArg (c.S.op (ι := c.SideAuxiliaryType (one c.b) e) (κ := c.SideAuxiliaryType (one c.b) e)) (funext fun _ => by beta_reduce; rw [matrixOfMap_kronecker_one, matrixOfMap_kronecker_one]; rfl)
theorem isometry_rightProductMap : Iso (rightProductMap e t) := by rw [rightProductMap_eq_reindex]; exact (reindex_isometry_surjective _).1
abbrev πi (t : ∀ j, c.AffineMapsAtLevel j) (j : ℕ) : Ren := c.π j (PeriodBoundGradedLattices.unitOrOne₂ (t j))⁻¹
theorem rightProductMap_widen (y) : rightProductMap e t (wid c.S e y) = wid c.S e (c.S.ren (πi t) y) := by
  rw [rightProductMap_eq_reindex, widen_eq_spread, widen_eq_spread, reindex_spread (ι := c.F₁.mul c.β) (κ := c.F₁.mul c.β) fun j => (rE t j).prodCongr (.refl _), ← renaming_one_apply₂ (renamedCopies _ _ y)]
  exact rename_spread_of_intertwine _ _ fun q => .of_forall fun j => by simp [ρF]
theorem π_off (j u ω) : ∀ a ∉ Base (c := c) j, (c.π j u).1 ω a = ω a := fun a m => (c.π_eq j u ω).2 a fun x z => m (by simp [Cx.Base, z])
theorem pi_preserves {I} (d : c.DisjointNames I (Base (c := c))) (u : ∀ j, (c.AffineMapsAtLevel j)ˣ) : c.KeepsNames I fun j => c.π j (u j) := d.mono fun j d ω a m => π_off j _ ω a (Finset.disjoint_left.1 d m)
theorem variableMove_eq_comp_inv {Γ : Type} (j u) (Y : NameSampleSpace → Γ) : variableMap₂ (c.π j u) Y = Y ∘ (c.π j u⁻¹).1 := by rw [map_inv]; rfl
theorem π_rn : ∀ᶠ j in c.UU, ∀ u, Renaming (c.π j u).1 (Base (c := c) j) := (Ca.N_bd (c := c)).mono fun j a u =>
  TN.rn_of (β := fun _ => l ^ c.ν j) (e := fun x => c.nl j (.inl x)) (fun _ => a.1.trans ((Ca.LP_le a.1 (by omega)).trans a.2.1)) (fun _ => by simp [Cx.Base])
    (fun ω => (c.π_eq j u ω).2) fun ω ω' z x => by
      rw [variableMove_eq_comp_inv]
      refine (congrFun (c.π_eq j _ ω).1 x).trans (.trans ?_ (congrFun (c.π_eq j _ ω').1 x).symm)
      congr 1 <;> funext y
      · exact TN.co_eq (z _ (by simp [Cx.Base]))
      · rcases y with ⟨_ | _, y⟩ <;> simp only [cond, Rc.ξ, iv] <;> rw [TN.co_eq (z _ (by simp [Cx.Base]))]
theorem exists_tiling_of_much_less {V : Type} [Fintype V] [DecidableEq V] {b : PeriodBoundConeSystems.Base} {a a' : BoxSides b V} (h : ∀ u, IsSmallAgainst b.U (a.e · u) (a'.e · u)) : ∃ r, Til a' a r := by
  have p : ∀ u, Tendsto (fun j => a'.e j u / a.e j u) b.U atTop := fun u => tendsto_atTop.2 fun i => ((h u).le i).mono fun j l => (Nat.le_div_iff_mul_le (a.pos j u)).2 l
  refine ⟨⟨fun j u => max 1 (a'.e j u / a.e j u), fun _ _ => lt_max_of_lt_left one_pos, a'.small.imp fun _ s => s.mono fun j s => le_trans (Real.log_le_log
    (Nat.cast_pos.2 (card_pos_iff.2 ⟨fun _ => ⟨0, lt_max_of_lt_left one_pos⟩⟩)) (Nat.cast_le.2 (by
      simpa only [card_pi, Fintype.card_fin] using Finset.prod_le_prod' fun u _ => max_le (a'.pos j u) (Nat.div_le_self _ _)))) s⟩, ?_⟩
  have q := (tendsto_finset_prod Finset.univ fun u _ => show Tendsto (fun j => (a'.e j u : ℝ) / (a.e j u * (a'.e j u / a.e j u) : ℕ)) b.U (𝓝 1) by
    have r := (tendsto_natCast_atTop_atTop (R := ℝ).comp (p u)).inv_tendsto_atTop.const_add 1
    rw [add_zero] at r
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r ?_ ?_ <;> filter_upwards [(p u).eventually_gt_atTop 0] with j o <;>
      have w : (0 : ℝ) < (a.e j u * (a'.e j u / a.e j u) : ℕ) := Nat.cast_pos.2 (mul_pos (a.pos j u) o)
    · exact (one_le_div w).2 (Nat.cast_le.2 (Nat.mul_div_le _ _))
    · have : (a'.e j u : ℝ) ≤ (a.e j u * (a'.e j u / a.e j u + 1) : ℕ) := Nat.cast_le.2 (Nat.lt_mul_div_succ _ (a.pos j u)).le
      have o' : (0 : ℝ) < (a'.e j u / a.e j u : ℕ) := Nat.cast_pos.2 o
      rw [div_le_iff₀ w]; refine this.trans_eq ?_
      simp only [Pi.inv_apply, Function.comp, Nat.cast_mul, Nat.cast_succ]; field_simp).sub_const 1
  rw [Finset.prod_const_one, sub_self] at q
  unfold Til
  refine q.congr' ((eventually_all.2 fun u => (p u).eventually_gt_atTop 0).mono fun j o => ?_)
  have w : ((∏ u, a.e j u * (a'.e j u / a.e j u) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun u _ => (mul_pos (a.pos j u) (o u)).ne')
  simp only [fun u => max_eq_right (Nat.succ_le_of_lt (o u)), fun u => min_eq_left (Nat.mul_div_le (a'.e j u) (a.e j u)), Finset.prod_div_distrib, ← Nat.cast_prod]
  field_simp; ring
theorem sixtyFour_le_exponent (o : Nok N 8) : 64 ≤ c.E := let ⟨_, u, v⟩ := (o.2.and (c.κ_top.eventually_ge_atTop 2)).exists
  (Nat.pow_le_pow_iff_right v).1 (le_trans (by rw [show 64 = 8 * 8 from rfl, pow_mul]; exact Nat.pow_le_pow_left u.1 _) u.2)
theorem side (s : Sid e c.Q₀) : c.cov.Good e ∧ (∀ u, IsSmallAgainst c.UU (c.sc 2) (e.e · u)) ∧ ∀ᶠ j in c.UU, ∀ u, e.e j u ≤ c.Q₀ j := by
  have p := c.E_pos
  refine ⟨c.good e ((s.and (c.κτ_Q₀ 3 (r := 0) (by omega)).lt).mono fun j a i => by rw [a.1]; simpa using a.2.le), fun u => ?_, s.mono fun j a u => ?_⟩
  · refine IsSmallAgainst.mono (c.sc_sc 0 (r := 0) (i := 2) (i' := 1) (by omega) (by omega)) (.of_forall fun _ => by simp) (s.mono fun j a => ?_)
    rw [a]; cases u; exacts [Nat.div_le_self _ _, le_rfl]
  · rw [a]; cases u; exacts [le_rfl, Nat.div_le_self _ _]
theorem exists_block_parameter_eq {h : HullContext c.toRc c.V} (T : TE.HullAuxiliaryLaws h) (s : Sid e c.Q₀) {y} (i : IsG (dw k false) N.G e y) : ∃ r, c.S.AsymptoticMatrixCondition (upM (one c.b) e h.e (blk _ h.e r)) ∧ y = hy h e r N.G := by
  obtain ⟨r, q⟩ := exists_tiling_of_much_less (a := h.e) (a' := e) fun u => ((side s).2.1 u).mono (h.e_eq.mono fun _ a => (a u).le) (.of_forall fun _ => le_rfl)
  have l := ((side s).2.2.and c.Q₀_le).mono fun _ a u => (a.1 u).trans a.2
  exact ⟨r, up_iff.2 q, i.rq.eq ((T.H.ex false _ _ (fun _ => le_rfl) (TE.gd_G T.M N)).2 e r (up_iff (S := c.S).2 q) l).rq l (.of_forall fun _ _ => rfl)⟩
end Si

end TranscendenceDegreeOne.E
