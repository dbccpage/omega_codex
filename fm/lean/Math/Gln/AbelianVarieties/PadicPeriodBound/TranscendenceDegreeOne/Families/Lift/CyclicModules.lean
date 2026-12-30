import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.SingleMatrix

open Filter Topology Matrix Fintype NumberField MvPolynomial
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Lf
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP Classical
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S.Kv (le_one all')
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open JetModuleSystems.S (one)

theorem mem_of_eq_of_mem {k M : Type} [Semiring k] [AddCommMonoid M] [Module k M] {U : Submodule k M} {x y : M} (e : x = y) (h : y ∈ U) : x ∈ U := e ▸ h
section
variable {k V ι κ ν ν' μ : Type} [CommRing k] [Fintype V] [DecidableEq V] [Fintype ι] [Fintype κ] [Fintype ν] [Fintype ν'] [Fintype μ] [DecidableEq ι] [DecidableEq κ]
  [DecidableEq μ] {e n r : V → ℕ}
variable (ι) in
def lay (g : μ → Matrix ν' ν k) : Matrix (ι × ν') ((ι × ν) × μ) k := fun y x => if y.1 = x.1.1 then g x.2 y.2 x.1.2 else 0
theorem layer_matrix_mul {g : μ → Matrix ν' ν k} {T' : Matrix (κ × ν') (ι × ν') k} {T : Matrix (κ × ν) (ι × ν) k}
    (h : ∀ a i r, (Matrix.of fun p q => T' (a, p) (i, q)) * g r = g r * Matrix.of fun p q => T (a, p) (i, q)) : T' * lay ι g = lay κ g * T ⊗ₖ (1 : Matrix μ μ k) := by
  ext ⟨a, p⟩ ⟨⟨i, q⟩, r⟩
  simpa [Matrix.mul_apply, lay, sum_prod_type, one_apply] using congrFun₂ (h a i r) p q
variable (k n) in
def md (c : Bool) : PolynomialModuleStructure V k (ExponentBox₅ n) := cond c (CyclicPolynomialModule k n) (J k n)
theorem moduleAction_monomial_mul_boxMatrix (c) (h : ∀ v, n v = r v * e v) (a : ExponentBox₅ e) : md k n c (monomial (mon a) 1) * bw k e n r = mx k (tl h a) := by cases c; exacts [jet_monomial_mul_blockMatrix h a, cyclic_monomial_mul_blockMatrix h a]
theorem boxMatrix_mul_moduleAction (c) (h : ∀ v, n v = r v * e v) (p₀ : ∀ v, 0 < e v) (p) : bw k e n r * md k r c p = md k n c (ex k e p) * bw k e n r := by
  cases c; exacts [blockMatrix_mul_jet_eq_expand h p, blockMatrix_mul_cyclic_eq_expand h p₀ p]
theorem cutOrCyclicModule_monomial_mul (c) (a o : ExponentBox₅ e) (h : ∀ v, (o v : ℕ) = 0) : md k e c (monomial (mon a) 1) * mx k (fun _ : Unit => o) = mx k fun _ => a := by
  cases c
  · rw [← wp_mon, ← wp_mon, md, cond, J_wp, show mon o = 0 from Finsupp.ext h]; simp
  · rw [md, cond, cyclicModule_monomial, functionMatrix_mul₂]; congr; ext _ v; simp [rot, h, mon, Nat.mod_eq_of_lt]
theorem cutOrCyclicModule_map {k' : Type} [CommRing k'] (f : k →+* k') (c) (p : MvPolynomial V k) : (md k e c p).map f = md k' e c (p.map f) := by
  induction p using MvPolynomial.induction_on' with
  | add p q a a' => rw [map_add, map_add, map_add, ← a, ← a']; ext; simp
  | monomial s a =>
    rw [map_monomial, ← mul_one a, ← mul_one (f _), ← smul_eq_mul, ← smul_eq_mul (f _), ← smul_monomial, ← smul_monomial, map_smul, map_smul]
    cases c <;> ext <;> simp [md, cyclicModule_monomial, J_apply, mx, coeff_monomial, apply_ite f]
theorem shift_eq_cut_add_cyclic_sub {v d} (l : d ≤ e v) (y x) : auxiliaryTransform k ι e v d y x = oneKronecker ι (J k e (X v ^ d)) y x • 1 + (oneKronecker ι (CyclicPolynomialModule k e (X v ^ d)) - oneKronecker ι (J k e (X v ^ d))) y x • X v := by
  have q : (Finsupp.single v d + mon x.2 = mon y.2) ↔ y.2 = rot (.single v d) x.2 ∧ x.2 v + d < e v := ⟨fun h => ⟨funext fun u => Fin.ext (by
    have : Finsupp.single v d u + x.2 u = y.2 u := DFunLike.congr_fun h u
    exact (Nat.mod_eq_of_lt (y.2 u).2).symm.trans (congrArg (· % e u) (this.symm.trans (add_comm _ _)))), by
      have : Finsupp.single v d v + x.2 v = y.2 v := DFunLike.congr_fun h v
      have := (y.2 v).2; simp at *; omega⟩, fun ⟨h, l⟩ => Finsupp.ext fun u => by
    change Finsupp.single v d u + (x.2 u : ℕ) = y.2 u
    rw [h, add_comm]
    refine (Nat.mod_eq_of_lt ?_).symm
    by_cases z : u = v
    · subst z; simpa using l
    · simp [z]⟩
  rw [X_pow_eq_monomial, cyclicModule_monomial]
  simp only [auxiliaryTransform, Matrix.sub_apply, kroneckerMap_apply, J_apply, monomial_mul, coeff_monomial, q, mx, one_apply, Prod.ext_iff]
  by_cases o : x.2 v + d < e v
  · rw [Nat.div_eq_of_lt o]; split_ifs <;> simp_all
  · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by have := (x.2 v).2; omega)]; split_ifs <;> simp_all
end
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {ι κ μ ν β : ExponentialSizeIndexSets b}
  {V : Type} [Fintype V] [DecidableEq V] {e a q : BoxSides b V} {u : S.X (ι.mul e.ix)} {c : Bool}
abbrev cutOrCyclicModuleFamily (R : ℕ → Type) [∀ j, CommRing (R j)] (e : BoxSides b V) (c : Bool) : PolynomialModuleFamily R V e.ix := fun j => md (R j) (e.e j) c
abbrev o0 (R : ℕ → Type) [∀ j, CommRing (R j)] (e : BoxSides b V) : Mat R e.ix (one b) := fun j => mx _ fun _ v => ⟨0, e.pos j v⟩
abbrev fM (R : ℕ → Type) [∀ j, CommRing (R j)] (ι : ExponentialSizeIndexSets b) : Mat R ι (ι.mul (one b)) := fun _ => mx _ Prod.fst
theorem cyclicMatrix_boxModule_eq : cyM ι e (cutOrCyclicModuleFamily R e c) (o0 R e) = fM R _ := funext fun _ => cyclic_eq_functionMatrix fun a => cutOrCyclicModule_monomial_mul c a _ fun _ => rfl
theorem quasiIso_fstMatrix : S.AsymptoticMatrixCondition (fM R ι) := UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (ι := ι.mul (one b)) (κ := ι) fun _ => Equiv.prodPUnit _
theorem admissible_cyclicMatrix_boxModule : S.AsymptoticMatrixCondition (cyM ι e (cutOrCyclicModuleFamily R e c) (o0 R e)) := by rw [cyclicMatrix_boxModule_eq]; exact quasiIso_fstMatrix
theorem op_fstMatrix_copies (x : S.X ι) : S.op (fM R ι) (S.cp 1 x) = x := by
  rw [(lw S).cp_one 1 (fun _ => ()) x (.of_forall fun _ => rfl), show S.ren (fun j => (1 : Rg G (one b)) j ()) x = x from (lw S).rename_one₂ _ (.of_forall fun _ => rfl) x,
    ← (lw S).op_mul _ _ quasiIso_fstMatrix (show S.AsymptoticMatrixCondition (κ := ι.mul (one b)) fun _ => mx _ fun a => (a, ()) from UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (ι := ι) (κ := ι.mul (one b)) fun _ => (Equiv.prodPUnit _).symm)]
  exact (congrArg (S.op · x) (funext fun _ => (functionMatrix_mul₂ _ _).trans functionMatrix_id₃)).trans (op_one' x)
theorem near_evalModule_jetModule {θ : PM R V κ ι} (s : e.HasLittleODegrees θ) : S.AreNearMatrices (aM (cutOrCyclicModuleFamily R e c) θ) (aM (JetModuleFamily R e) θ) := by
  have h := cyc_nr (S := S) (ψ := cutOrCyclicModuleFamily R e c) (w := o0 R e) s
  have h' := cyc_nr (S := S) (ψ := cutOrCyclicModuleFamily R e false) (w := o0 R e) s
  rw [cyclicMatrix_boxModule_eq, cyclicMatrix_boxModule_eq] at h h'
  exact nr_R quasiIso_fstMatrix (h.trans h'.symm)
def Tm (a e q : BoxSides b V) : Prop := ∀ᶠ j in (b.U : Filter ℕ), ∀ v, a.e j v = e.e j v * q.e j v
theorem frM_eq {j} (h : ∀ v, a.e j v = e.e j v * q.e j v) : frM R ι a e q j = lay _ fun r => mx _ (tl h r) := by
  ext y x
  have : (∀ v, (y.2 v : ℕ) = x.2 v + q.e j v * x.1.2 v) ↔ y.2 = tl h x.2 x.1.2 := ⟨fun a => funext fun v => Fin.ext (a v), fun a v => congrArg (fun z => (z v : ℕ)) a⟩
  rw [frM, lay, mx]; split_ifs <;> first | rfl | tauto
theorem boxLiftMatrix_eq_matrixOfMap {j} (h : ∀ v, a.e j v = e.e j v * q.e j v) : frM R ι a e q j = mx _ fun x => (x.1.1, tl h x.2 x.1.2) := by
  rw [frM_eq h]; ext y x; rw [lay, mx, mx]; have := @Prod.ext_iff _ _ y (x.1.1, tl h x.2 x.1.2); split_ifs <;> first | rfl | tauto
theorem admissible_boxLiftMatrix (h : Tm a e q) : S.AsymptoticMatrixCondition (frM R ι a e q) := .left (.of_eq (h.mono fun j h => by simp [h, Finset.prod_mul_distrib, mul_assoc])) (h.mono fun j h => ⟨_, by
  rw [boxLiftMatrix_eq_matrixOfMap h]
  exact transpose_indexMatrix_mul_self fun x y l => by simpa [Prod.ext_iff, and_assoc, and_comm, and_left_comm] using boxTiling_injective h (a₁ := ((x.1.1, x.2), x.1.2)) (a₂ := ((y.1.1, y.2), y.1.2)) l⟩)
abbrev eX (q : BoxSides b V) (θ : PM R V κ ι) : PM R V κ ι := fun j => (θ j).map (ex (R j) (q.e j))
theorem fr_at {j} (h : ∀ v, a.e j v = e.e j v * q.e j v) (θ : PM R V κ ι) : aM (cutOrCyclicModuleFamily R a c) (eX q θ) j * frM R ι a e q j = frM R κ a e q j * k1 (aM (cutOrCyclicModuleFamily R e c) θ) q.ix j := by
  rw [frM_eq h, frM_eq h]
  refine layer_matrix_mul fun x i r => (?_ : md _ (a.e j) c (ex _ (q.e j) (θ j x i)) * mx _ (tl h r) = mx _ (tl h r) * md _ (e.e j) c (θ j x i))
  rw [← moduleAction_monomial_mul_boxMatrix c, Matrix.mul_assoc, boxMatrix_mul_moduleAction c h (q.pos j), ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_mul, ← map_mul, mul_comm]
variable (S a q) in
abbrev Fr (u : S.X (ι.mul e.ix)) : S.X (ι.mul a.ix) := S.op (frM R ι a e q) (S.cp 1 u)
theorem fr_op (h : Tm a e q) {θ : PM R V κ ι} (p : S.AsymptoticMatrixCondition (aM (cutOrCyclicModuleFamily R e c) θ)) :
    S.AsymptoticMatrixCondition (aM (cutOrCyclicModuleFamily R a c) (eX q θ)) ∧ ∀ u, Fr S a q (S.op (aM (cutOrCyclicModuleFamily R e c) θ) u) = S.op (aM (cutOrCyclicModuleFamily R a c) (eX q θ)) (Fr S a q u) := by
  have n : S.AreNearMatrices _ _ := .of_eq (h.mono fun j h => fr_at (c := c) h θ)
  have o := ((((admissible_boxLiftMatrix h).mul (qi1 p _)).nr n.symm).of_mul (admissible_boxLiftMatrix (S := S) h).sim).1
  exact ⟨o, fun u => by rw [Fr, ← cp1 p, op_sq o (admissible_boxLiftMatrix h) (admissible_boxLiftMatrix h) (qi1 p _) n]⟩
theorem fr_le (h : Tm a e q) {θ : PM R V ι ι} (p : S.MatrixCarriesInto (aM (cutOrCyclicModuleFamily R e c) θ) u u) : S.MatrixCarriesInto (aM (cutOrCyclicModuleFamily R a c) (eX q θ)) (Fr S a q u) (Fr S a q u) :=
  (le_via (admissible_boxLiftMatrix h) (.of_eq (h.mono fun _ h => fr_at h θ))).1 (le_kroneckerOne_copies_iff.2 p)
abbrev cS (V : Type) (t : Mat R κ ι) : PM R V κ ι := fun j => (t j).map C
theorem evalModule_const (ψ : PolynomialModuleFamily R V ν) (t : Mat R κ ι) : aM ψ (cS V t) = k1 t ν := funext fun _ => evalAtModule_map_C _
theorem quasiIso_evalModule_const {ψ : PolynomialModuleFamily R V ν} {t : Mat R κ ι} (p : S.AsymptoticMatrixCondition t) : S.AsymptoticMatrixCondition (aM ψ (cS V t)) := by rw [evalModule_const]; exact qi1 p _
theorem expand_const₂ (t : Mat R κ ι) : eX q (cS V t) = cS V t := by funext j; ext1; exact aeval_C _ _
theorem matrix_entries_spec (t : Mat R κ ι) : e.HasLittleODegrees (cS V t) := fun _ _ => .of_forall fun _ _ _ _ => by simp; positivity
theorem fr_k1 (h : Tm a e q) {t : Mat R κ ι} (p : S.AsymptoticMatrixCondition t) (u) : Fr S a q (S.op (k1 t e.ix) u) = S.op (k1 t a.ix) (Fr S a q u) := by
  have := (fr_op (c := false) (θ := cS V t) h (quasiIso_evalModule_const p)).2 u
  rwa [expand_const₂, evalModule_const, evalModule_const] at this
def asE (α β γ : Type) : (α × β) × γ ≃ (α × γ) × β := ⟨fun a => ((a.1.1, a.2), a.1.2), fun a => ((a.1.1, a.2), a.1.2), fun _ => rfl, fun _ => rfl⟩
theorem op_swap_copies_copies (ρ : Rg G μ) (x : S.X ι) : S.op (swM R ι μ ν) (S.cp 1 (S.cp ρ x)) = S.cp ρ (S.cp 1 x) := by
  have s : S.AsymptoticMatrixCondition (ι := μ.mul ν) (κ := ν.mul μ) fun _ => mx _ Prod.swap := UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (ι := μ.mul ν) (κ := ν.mul μ) fun _ => Equiv.prodComm _ _
  have t : ∀ μ ν : ExponentialSizeIndexSets b, S.AsymptoticMatrixCondition (ι := (ι.mul μ).mul ν) (κ := ι.mul (μ.mul ν)) fun _ => mx _ fun a => (a.1.1, a.1.2, a.2) := fun μ ν =>
    UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (ι := (ι.mul μ).mul ν) (κ := ι.mul (μ.mul ν)) fun _ => Equiv.prodAssoc _ _ _
  refine op_inj (t ν μ) ?_
  rw [op_sq (t ν μ) quasiIso_swap₂ (qi0 s ι) (t μ ν) (.of_eq (.of_forall fun j => by simp only [swM, kronecker_one_functionMatrix, functionMatrix_mul₂]; rfl)), (lw S).cp_cp, (lw S).cp_cp]
  refine ((lw S).copies_operator_compat _ _ _ _ .one s (.of_forall fun j p p' h => ?_) x).trans (by rw [op_one'])
  obtain rfl : p = p'.swap := by simpa [mx] using fun n => h (if_neg n)
  simp
variable (S) in
abbrev WideningByCopies (ρ : Rg G μ) (u : S.X (ι.mul e.ix)) : S.X ((ι.mul μ).mul e.ix) := S.op (swM R ι e.ix μ) (S.cp ρ u)
theorem boxLift_widen_comm (h : Tm a e q) (ρ : Rg G μ) (u : S.X (ι.mul e.ix)) : Fr S a q (WideningByCopies S ρ u) = WideningByCopies S ρ (Fr S a q u) := by
  rw [Fr, WideningByCopies, WideningByCopies, ← cp1 quasiIso_swap₂, ← (lw S).copies_operator_compat ρ ρ _ _ (admissible_boxLiftMatrix h) .one (.of_forall fun j p p' n => by rw [not_not.1 fun z => n (one_apply_ne z)]), ← op_swap_copies_copies,
    ← (lw S).op_mul _ _ (qi1 (admissible_boxLiftMatrix h) μ) quasiIso_swap₂]
  refine op_sq (admissible_boxLiftMatrix h) (qi1 quasiIso_swap₂ _) quasiIso_swap₂ ((qi1 (admissible_boxLiftMatrix h) μ).mul quasiIso_swap₂) (.of_eq (.of_forall fun j => ?_)) _
  change _ * mx _ _ ⊗ₖ 1 = mx _ (asE _ _ _) * (_ * mx _ _)
  rw [← MumfordTateTateForms.N.functionMatrix_id, MumfordTateTateForms.N.functionMatrix_kronecker, MumfordTateTateForms.N.indexMatrix_equiv_mul_eq_submatrix]
  ext y x; simp [mul_functionMatrix, frM, asE, one_apply, Prod.ext_iff, ite_and]; split_ifs <;> simp_all
variable (H : Tendsto b.H₀ b.U atTop)
include H
theorem value_eq_self_of_modular (m : S.Mod e u) : S.vl e (cutOrCyclicModuleFamily R e c) u = u := by rw [(vw H S V).full e _ _ (cyM ι e (cutOrCyclicModuleFamily R e c) (o0 R e)) u (fun _ => rfl) admissible_cyclicMatrix_boxModule m, cyclicMatrix_boxModule_eq, op_fstMatrix_copies]
theorem kept_boxModule (m : S.Mod e u) (c) : IsStableUnderMatrixSets S (ι := ι.mul e.ix) (fun j => {t | ∃ s, (∀ p, s * cutOrCyclicModuleFamily R e c j p = cutOrCyclicModuleFamily R e c j p * s) ∧ t = oneKronecker _ s}) u := by
  have := kept_hom (ψ := cutOrCyclicModuleFamily R e c) H m; rwa [value_eq_self_of_modular H m] at this
theorem le_sc (m : S.Mod e u) (p : ∀ j, MvPolynomial V (R j)) : S.MatrixCarriesInto (k0 ι fun j => cutOrCyclicModuleFamily R e c j (p j)) u u :=
  Into.one (kept_boxModule H m c) (.of_forall fun j => Submodule.subset_span ⟨_, fun _ => by rw [← map_mul, mul_comm, map_mul], rfl⟩)
theorem mod_of (h : ∀ v (d : ℕ → ℕ) c, (∀ j, d j ≤ e.e j v) → S.MatrixCarriesInto (k0 ι fun j => cutOrCyclicModuleFamily R e c j (MvPolynomial.X v ^ d j)) u u) : S.Mod e u := by
  obtain ⟨r, t⟩ := ex_long (V := V) H
  refine ⟨r, r.mul e, fun _ _ => rfl, t, fun d v l => (fix_le (quasiInvertible_shiftMatrix (fun _ _ => rfl) t l)).2 ((le_via (t := fun j => atM (J _ (r.e j)) (auxiliaryTransform _ _ _ v (d j)))
    (quasiInvertible_blockFamily fun _ _ => rfl) (.of_eq (.of_forall fun j => ?_))).1 (MatrixCarriesInto.tn (Into.union (h v d false l) (h v d true l)) (.of_forall fun j p p' => ?_)))⟩
  · rw [shiftMatrix_eq_oneKronecker, blockMatrix_eq_cyclic]; exact (cyclic_mul_shift_eq_kronecker_mul (blockMatrix_mul_jet_eq_expand fun _ => rfl) _ _).symm
  · refine mem_of_eq_of_mem ?_ (add_mem (Submodule.smul_mem _ ((1 : Matrix _ _ (R j)) p p') (Submodule.subset_span (.inl rfl)))
      (Submodule.smul_mem _ (J _ _ (MvPolynomial.X v) p p') (sub_mem (Submodule.subset_span (.inr rfl)) (Submodule.subset_span (.inl rfl)))))
    ext y x; rw [of_apply, atM, shift_eq_cut_add_cyclic_sub (l j), map_add, map_smul, map_smul, map_one]; exact congrArg₂ (fun a b : R j => a + b) (mul_comm _ _) (mul_comm _ _)
theorem modular_copies (m : S.Mod e u) (ρ : Rg G μ) : S.Mod e (WideningByCopies S ρ u) := ((vw H S V).cp e (JetModuleFamily R e) ρ u m).1
theorem mod_op {θ : PM R V κ ι} (s : e.HasLittleODegrees θ) (p : S.AsymptoticMatrixCondition (aM (JetModuleFamily R e) θ)) : S.Mod e (S.op (aM (JetModuleFamily R e) θ) u) ↔ S.Mod e u := ((vw H S V).op e θ _ u s (fun _ => rfl) p).1
theorem modular_op_kroneckerOne_iff {t : Mat R κ ι} (p : S.AsymptoticMatrixCondition t) : S.Mod e (S.op (k1 t e.ix) u) ↔ S.Mod e u := by rw [← evalModule_const (JetModuleFamily R e)]; exact mod_op H (matrix_entries_spec t) (quasiIso_evalModule_const p)
omit H in
abbrev oneKroneckerPolynomialMatrix (ι : ExponentialSizeIndexSets b) (θ : PM R V β β) : PM R V (ι.mul β) (ι.mul β) := fun j => oneKronecker (ι.ι j) (θ j)
theorem le_copies_of_modular (m : S.Mod e u) (θ : PM R V β β) : S.MatrixCarriesInto (aM (JetModuleFamily R e) (oneKroneckerPolynomialMatrix ι θ)) (WideningByCopies S 1 u) (WideningByCopies S 1 u) := by
  refine (le_via (t := fun j => (aM (JetModuleFamily R e) (oneKroneckerPolynomialMatrix ι θ) j).submatrix (asE _ _ _) (asE _ _ _)) quasiIso_swap₂ (.of_eq (.of_forall fun j => ?_))).1
    (MatrixCarriesInto.tn (kept_boxModule H m false) (.of_forall fun j p p' => Submodule.subset_span ⟨J _ _ (θ j p p'), fun _ => ?_, ?_⟩))
  · change _ * mx _ (asE _ _ _) = mx _ (asE _ _ _) * _
    rw [MumfordTateTateForms.N.indexMatrix_equiv_mul_eq_submatrix, MumfordTateTateForms.N.mul_functionMatrix]; rfl
  · exact ((Commute.all _ _).map (Vl.J (R j) (e.e j))).eq
  · ext y x; by_cases z : y.1 = x.1 <;> simp [atM, asE, one_apply, z]

end TranscendenceDegreeOne.E.Lf
