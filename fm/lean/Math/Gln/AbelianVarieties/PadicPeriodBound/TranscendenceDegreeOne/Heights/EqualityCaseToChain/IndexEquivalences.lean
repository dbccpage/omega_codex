import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.SmallJets.Statement
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.CyclicModules
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.BlocksOfMeans
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.ProjectionsInCone

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.FK
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.UltrafilterModuleSystem Classical Lf
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S (one)
open HadamardCones (IsometryFamily)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {ι κ μ ν ν' : ExponentialSizeIndexSets b}
abbrev Eqv (ι κ : ExponentialSizeIndexSets b) := ∀ j, ι.ι j ≃ κ.ι j
theorem rename_congr_of_eventually_eq {g g' : ∀ j, G j} (h : ∀ᶠ j in (b.U : Filter ℕ), g j = g' j) (x : S.X ι) : S.ren g x = S.ren g' x := by
  rw [← mul_inv_cancel_left g' g, (lw S).ren_mul, (lw S).rename_one₂ (g'⁻¹ * g) (h.mono fun j e => by simp [e])]
theorem rename_one_eq_self₂ (x : S.X ι) : S.ren 1 x = x := (lw S).rename_one₂ 1 (.of_forall fun _ => rfl) x
theorem gr_const (d : ℕ → ℕ) (g : ∀ j, G j) (x : S.X ι) : S.gr (fun j _ => d j) (fun j _ => g j) x = S.ren g x := by
  have := (lw S).grading_rename_compat 0 1 g 1 x fun _ _ _ _ => rfl
  rw [rename_one_eq_self₂, (lw S).gr_zero] at this
  rw [this]
  exact congrFun ((lw S).gr_congr _ _ _ _ (.of_forall fun j => ⟨by simp, by simp⟩) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl) x
theorem om (e : Eqv ι κ) (e' : Eqv κ μ) (x : S.X ι) :
    S.op (fun j => mx _ (e' j)) (S.op (fun j => mx _ (e j)) x) = S.op (fun j => mx _ ((e j).trans (e' j))) x :=
  ((lw S).op_mul _ _ (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv e') (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv e) x).symm.trans (congrArg (S.op · x) (funext fun _ => MumfordTateTateForms.N.functionMatrix_mul_functionMatrix _ _))
theorem auxiliary_matrix_lemma (e : Eqv ι κ) {d} {ρ : Rg G κ} (f : IsConstantOnFibres d ρ) (x : S.X ι) :
    S.gr d ρ (S.op (fun j => mx _ (e j)) x) = S.op (fun j => mx _ (e j)) (S.gr (fun j a => d j (e j a)) (fun j a => ρ j (e j a)) x) :=
  (lw S).gr_op _ _ _ _ _ _ (fun j _ _ h => f j _ _ h) f (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv e) (.of_forall fun j => ⟨fun a a' => by
    by_cases z : a = e j a' <;> simp [mx, z], fun a' a h => by rw [not_not.1 fun z => h (if_neg z)]⟩) x
variable (S) in
abbrev cm (E : Eqv (ι.mul ν) κ) (ρ : Rg G ν) (y : S.X ι) : S.X κ := S.op (fun j => mx _ (E j)) (S.cp ρ y)
theorem cm_ext (E : Eqv (ι.mul ν) κ) (E' : Eqv (ι.mul ν') κ) (f : Eqv ν ν') {ρ ρ'} (h : ∀ j a q, E' j (a, f j q) = E j (a, q)) (r : ∀ j q, ρ' j (f j q) = ρ j q) (y : S.X ι) :
    cm S E ρ y = cm S E' ρ' y := by
  have := (lw S).copies_operator_compat ρ ρ' _ _ .one (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv f) (.of_forall fun j q' q z => by rw [not_not.1 fun n => z (if_neg n), r]) y
  rw [(lw S).op_one] at this
  rw [cm, cm, ← this, ← (lw S).op_mul _ _ (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv E') (qi0 (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv f) ι)]
  refine congrArg (S.op · _) (funext fun j => ?_)
  rw [k0, Vl.oneKronecker, ← MumfordTateTateForms.N.functionMatrix_id, MumfordTateTateForms.N.functionMatrix_kronecker, MumfordTateTateForms.N.functionMatrix_mul_functionMatrix]
  exact congrArg _ (funext fun x => (h j x.1 x.2).symm)
theorem cm_cm {κ' : ExponentialSizeIndexSets b} (E : Eqv (ι.mul ν) κ) (F : Eqv (κ.mul μ) κ') (ρ) (y : S.X ι) : cm S F 1 (cm S E ρ y) = cm S (ν := ν.mul μ)
    (fun j => (Equiv.prodAssoc _ _ _).symm.trans (((E j).prodCongr (.refl _)).trans (F j))) (fun j q => ρ j q.1) y := by
  have := (lw S).cp_cp (ν' := μ) ρ 1 y
  simp only [Pi.one_apply, one_mul] at this
  rw [cm, cm, cm, ← this, ← cp1 (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv E)]
  refine op_sq (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv F) (qi1 (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv E) _) (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (ι := ι.mul (ν.mul μ)) _)
    (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (ι := (ι.mul ν).mul μ) (κ := ι.mul (ν.mul μ)) fun _ => Equiv.prodAssoc _ _ _) (.of_eq (.of_forall fun j => ?_)) _
  rw [k1, ← MumfordTateTateForms.N.functionMatrix_id, MumfordTateTateForms.N.functionMatrix_kronecker, MumfordTateTateForms.N.functionMatrix_mul_functionMatrix, MumfordTateTateForms.N.functionMatrix_mul_functionMatrix]; rfl
theorem copy_eq_copy_one_of_fixed {ρ : Rg G ν} {y : S.X ι} (h : ∀ q : ∀ j, ν.ι j, S.ren (fun j => ρ j (q j)) y = y) : S.cp ρ y = S.cp 1 y :=
  have P := piecesStatement_holds _ _ _ S
  dist_le_zero.1 ((P.le _ _ _ _ 0 (P.cp ρ y) (P.cp 1 y)).1 (.of_forall fun q => dist_le_zero.2 ((h q).trans (rename_one_eq_self₂ y).symm)))
theorem gr_cm (E : Eqv (ι.mul ν) κ) {d} {ρ : Rg G κ} (f : IsConstantOnFibres d ρ) {s : Rg G ν} (h : ∀ j a a' q, d j (E j (a, q)) = d j (E j (a', q)) ∧ ρ j (E j (a, q)) = s j q) (y : S.X ι) :
    S.gr d ρ (cm S E 1 y) = cm S E s y := by
  rw [auxiliary_matrix_lemma E f, (lw S).grading_copies_compat 0 _ 1 _ 1 s (fun _ _ _ _ => rfl) (fun j _ _ z => f j _ _ z) (fun j q a a' => by simp [(h j a a' q).1])
    (fun j a q => by simp [(h j a a q).2]), (lw S).gr_zero]
theorem rename_induced_one_comm (E : Eqv (ι.mul ν) κ) (r) (y : S.X ι) : S.ren r (cm S E 1 y) = cm S E 1 (S.ren r y) := by
  have a := (lw S).rename_copies_rename₂ (ν := ν) 1 r 1 y
  have a' := (lw S).rename_copies_rename₂ (ν := ν) 1 1 r y
  rw [rename_one_eq_self₂] at a a'
  rw [cm, (lw S).rename_operator_comm _ _ (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv E), a, cm, a']; simp
theorem gr_fix (E : Eqv (ι.mul ν) κ) {d : ∀ j, ν.ι j → ℕ} (i : ∀ j, (d j).Injective) (Γ : ∀ j, Subgroup (G j)) {ρ : Rg G ν} (m : ∀ᶠ j in (b.U : Filter ℕ), ∀ q, ρ j q ∈ Γ j)
    {x : S.X κ} (s : S.gr (fun j a => d j ((E j).symm a).2) 1 x = x) (h : ∀ g : ∀ j, Γ j, S.ren (fun j => g j) x = x) :
    S.gr (fun j a => d j ((E j).symm a).2) (fun j a => ρ j ((E j).symm a).2) x = x := by
  have P := piecesStatement_holds _ _ _ S
  have q := UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (S := S) E
  obtain ⟨x, rfl⟩ := ((lw S).op_iso _ q).2 x
  rw [auxiliary_matrix_lemma E fun _ _ _ _ => rfl] at s
  rw [auxiliary_matrix_lemma E fun j _ _ z => by rw [i j z]]
  simp only [Equiv.symm_apply_apply] at s ⊢
  obtain ⟨y, p⟩ := (P.ex x d i).2 (op_inj q s)
  refine congrArg _ (dist_le_zero.1 ((P.le _ _ _ _ 0 (P.gr _ _ x y (fun j _ _ z => by rw [i j z]) p) p).1 ?_))
  filter_upwards [pieces_fixed_of_fixed p Γ fun g => op_inj q (((lw S).rename_operator_comm _ _ q x).symm.trans (h g))] with u a
  rw [dist_le_zero, gr_const (fun j => d j (u j)) fun j => ρ j (u j)]
  exact (rename_congr_of_eventually_eq (m.mono fun j m => by rw [dif_pos (m _)]) _).trans (a fun j => if z : ρ j (u j) ∈ Γ j then ⟨_, z⟩ else 1)
theorem op_mean_eq_mean_op {t : Mat R κ ι} (q : S.AsymptoticMatrixCondition t) {I : Type} (g : I → ∀ j, G j) (a a') (x : S.X ι) :
    S.op t ((IsometryFamily.of (fun i => S.ren (g i)) a).av x) = (IsometryFamily.of (fun i => S.ren (g i)) a').av (S.op t x) :=
  have i := ((lw S).op_iso _ q).1
  ((See.mk isClosed_univ ⟨trivial, fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩ (fun x _ => i.nrm_eq x) fun x _ y _ => i.dist_eq x y).av (Set.mem_univ x)
    (by rintro _ ⟨i, rfl⟩ y -; exact ⟨trivial, _, ⟨i, rfl⟩, ((lw S).rename_operator_comm _ _ q y).symm⟩)
    (by rintro _ ⟨i, rfl⟩ y -; exact ⟨_, ⟨i, rfl⟩, ((lw S).rename_operator_comm _ _ q y).symm⟩)).2.1
theorem gr_coarse {d d' : ∀ j, ι.ι j → ℕ} {ρ ρ' : Rg G ι} (f : IsConstantOnFibres d ρ) (f' : IsConstantOnFibres d' ρ') (l : ∀ j a a', d j a = d j a' → d' j a = d' j a')
    (e : ∀ᶠ j in (b.U : Filter ℕ), ρ j = ρ' j) {x : S.X ι} (s : S.gr d 1 x = x) : S.gr d ρ x = S.gr d' ρ' x := by
  have := (lw S).gr_gr d d' 1 ρ' (fun _ _ _ _ => rfl) f' l x
  rw [s, mul_one] at this
  rw [this, (lw S).gr_congr d d ρ ρ' (e.mono fun _ e => ⟨fun _ _ => .rfl, e⟩) f fun j a a' z => f' j _ _ (l j _ _ z)]
variable {V : Type} [Fintype V] [DecidableEq V] {β : ExponentialSizeIndexSets b} {c : Cov R V β} {e : BoxSides b V}
theorem family_widening_of_modular (H : Tendsto b.H₀ b.U atTop) (g : c.Good e) {u : S.X (ι.mul e.ix)} (m : S.Mod e u) : c.Fam S e (Lf.WideningByCopies S 1 u) := by
  refine ⟨g, modular_copies H m _, isStableUnderMatrixSets_of_span fun T h => ?_⟩
  have : ∀ j, ∃ θ, T j = atM (JetModuleFamily R e j) (Vl.oneKronecker (ι.ι j) θ) := fun j => by
    refine Submodule.span_induction (p := fun t _ => ∃ θ, t = atM (JetModuleFamily R e j) (Vl.oneKronecker (ι.ι j) θ)) ?_ ⟨0, by ext; simp [atM]⟩ ?_ ?_ (h j)
    · rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩
    · rintro _ _ - - ⟨θ, rfl⟩ ⟨θ', rfl⟩; exact ⟨θ + θ', by ext; simp [atM, mul_add]⟩
    · rintro r _ - ⟨θ, rfl⟩; exact ⟨r • θ, by ext; simp [atM]⟩
  choose θ a using this
  exact funext a ▸ le_copies_of_modular H m θ
theorem family_copy_copy (H : Tendsto b.H₀ b.U atTop) (g : c.Good e) (x : S.X ι) : c.Fam S e (S.cp 1 (S.cp 1 x)) := by
  have := family_widening_of_modular (S := S) H g ((vw H S V).const e (JetModuleFamily R e) x).1
  rwa [Lf.WideningByCopies, op_swap_copies_copies] at this
theorem k1_eq (t : Eqv ι κ) : k1 (R := R) (fun j => mx _ (t j)) ν = fun j => mx _ ((t j).prodCongr (.refl _)) := funext fun j => by
  rw [k1, ← MumfordTateTateForms.N.functionMatrix_id, MumfordTateTateForms.N.functionMatrix_kronecker]; rfl
def eS (ι ν : ExponentialSizeIndexSets b) : Eqv (((one b).mul ν).mul ι) (ι.mul ν) := fun _ => ⟨fun x => (x.2, x.1.2), fun x => (((), x.2), x.1), fun _ => rfl, fun _ => rfl⟩
variable {S : UltrafilterModuleSystem b R CoverAuxTypeFamily}
theorem spread_eq_induced (ρ : RenamingFamily ι) (y : S.X ((one b).mul ν)) : renamedCopies S ρ y = cm S (eS ι ν) ρ y := rfl
theorem widen_unitIndex (ρ : RenamingFamily ι) (y : S.X ((one b).mul ν)) : S.op (ι := (ι.mul ((one b).mul ν)).mul β) (κ := ((ι.mul (one b)).mul β).mul ν) (fun _ => mx _ fun x => (((x.1.1, x.1.2.1), x.2), x.1.2.2))
    (S.cp 1 (S.op (ι := ((one b).mul ν).mul ι) (κ := ι.mul ((one b).mul ν)) (fun _ => mx _ Prod.swap) (S.cp ρ y))) = renamedCopies S (ι := (ι.mul (one b)).mul β) (fun j x => ρ j x.1.1) y := by
  refine (cm_cm (S := S) (ι := (one b).mul ν) (ν := ι) (κ := ι.mul ((one b).mul ν)) (μ := β) (κ' := ((ι.mul (one b)).mul β).mul ν) (fun _ => Equiv.prodComm _ _)
    (fun _ => ((Equiv.prodAssoc _ _ _).symm.prodCongr (.refl _)).trans (asE _ _ _)) ρ y).trans ?_
  rw [spread_eq_induced]
  refine cm_ext (ν := ι.mul β) (ν' := (ι.mul (one b)).mul β) _ _ (fun _ => (Equiv.prodUnique _ Unit).symm.prodCongr (.refl _)) ?_ ?_ y <;> intros <;> rfl
theorem spread_widening (y : S.X ((one b).mul e.ix)) : renamedCopies S (ι := ι.mul ν) 1 y = Lf.WideningByCopies S 1 (renamedCopies S 1 y) := by
  refine Eq.symm ((cm_cm (S := S) (eS ι e.ix) (κ' := (ι.mul ν).mul e.ix) (μ := ν) (fun _ => asE _ _ _) 1 y).trans ?_)
  rw [spread_eq_induced]
  refine cm_ext (ν := ι.mul ν) (ν' := ι.mul ν) _ _ (fun _ => .refl _) ?_ ?_ y <;> intros <;> rfl
theorem modular_spread (H : Tendsto b.H₀ b.U atTop) {y : S.X ((one b).mul e.ix)} (m : S.Mod e y) : S.Mod e (renamedCopies S (ι := ι) 1 y) := by
  have := (modular_op_kroneckerOne_iff H (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (S := S) (ι := (one b).mul ι) (κ := ι) fun _ => Equiv.uniqueProd _ Unit)).2 (modular_copies H m 1)
  rw [k1_eq] at this
  have z := om (S := S) (ι := ((one b).mul e.ix).mul ι) (κ := ((one b).mul ι).mul e.ix) (μ := ι.mul e.ix) (fun _ => asE _ _ _)
    (fun _ => (Equiv.uniqueProd _ Unit).prodCongr (.refl _)) (S.cp 1 y)
  refine (congrArg (S.Mod e) (z.trans ?_)).mp this
  rw [spread_eq_induced]
  refine cm_ext _ _ (fun _ => .refl _) ?_ ?_ y <;> intros <;> rfl
theorem op_perm_spread (t : Eqv ι ι) (y : S.X ((one b).mul ν)) : S.op (ι := ι.mul ν) (κ := ι.mul ν) (fun j => mx _ ((t j).prodCongr (.refl _))) (renamedCopies S 1 y) = renamedCopies S 1 y := by
  refine (om (S := S) (eS ι ν) (μ := ι.mul ν) _ _).trans ?_
  rw [spread_eq_induced]
  refine cm_ext _ _ t ?_ ?_ y <;> intros <;> rfl

end TranscendenceDegreeOne.E.FK
