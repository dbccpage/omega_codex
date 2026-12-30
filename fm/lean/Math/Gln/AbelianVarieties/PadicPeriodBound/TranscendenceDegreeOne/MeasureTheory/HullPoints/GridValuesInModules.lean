import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.GridMatrices
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.Main
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.LaurentMatrices

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.TX
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems JetModuleSystems
open JetModuleSystems.S (one)
open MumfordTateTateForms.N (Tri mx)
variable {b : Base} {R G A A' : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] [∀ j, CommRing (A j)] [∀ j, CommRing (A' j)] {S : UltrafilterModuleSystem b R G}
  {V : Type} [Fintype V] [DecidableEq V] {ι κ ν ν' μ : ExponentialSizeIndexSets b} {e : BoxSides b V}
theorem lw (S : UltrafilterModuleSystem b R G) : S.Laws := moduleSystemLawsStatement_holds _ _ _ S
theorem op_ev {θ θ' : Mat R κ ι} (q : S.AsymptoticMatrixCondition θ) (h : ∀ᶠ j in (b.U : Filter ℕ), θ j = θ' j) : S.op θ' = S.op θ := (lw S).op_nr _ _ q (.of_eq h)
variable (S ι) in
abbrev Sc (c : ∀ j, R j) : Prop := S.AsymptoticMatrixCondition (ι := ι) (κ := ι) fun j => c j • (1 : Matrix _ _ (R j))
theorem Sc.mul {c c'} (h : Sc S ι c) (k : Sc S ι c') : Sc S ι (c * c') := (UltrafilterModuleSystem.AsymptoticMatrixCondition.mul h k).nr (.of_eq (.of_forall fun j => by simp [smul_smul, mul_comm]))
theorem Sc.up {c} (h : Sc S (one b) c) : Sc S ι c :=
  ((UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (ι := (one b).mul ι) (κ := ι) fun _ => Equiv.punitProd _).mul ((UltrafilterModuleSystem.AsymptoticMatrixCondition.kron1 h ι).mul
    (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (κ := (one b).mul ι) (ι := ι) fun _ => (Equiv.punitProd _).symm))).nr (.of_eq (.of_forall fun j => by
      ext x y; simp [mx, Matrix.mul_apply, Fintype.sum_prod_type, one_apply, Prod.ext_iff]))
theorem Sc.all {c : ∀ j, R j} {n : ℕ → ℕ} (h : Sc S (one b) fun j => c j ^ n j) (k : Sc S (one b) fun j => (n j).factorial)
    (l : ∀ᶠ j in (b.U : Filter ℕ), ∀ u, e.e j u = n j) : Sc S ι fun j => ∏ u, c j ^ e.e j u * c j ^ e.e j u * (e.e j u).factorial :=
  UltrafilterModuleSystem.AsymptoticMatrixCondition.nr (Finset.prod_induction (s := Finset.univ) (fun _ : V => (fun j => c j ^ n j) * (fun j => c j ^ n j) * fun j => ((n j).factorial : R j)) (Sc S ι)
    (fun _ _ => Sc.mul) (UltrafilterModuleSystem.AsymptoticMatrixCondition.one.nr (.of_eq (.of_forall fun j => by simp))) fun _ _ => ((h.mul h).mul k).up) (.of_eq (l.mono fun j l => by simp [l]))
variable (e) in
abbrev E (φ : ∀ j, A j →+* Matrix (ν.ι j) (ν.ι j) (R j)) (N : ∀ j, A j) (x : ∀ j, V → A j) : Mat R (((one b).mul ν).mul e.ix) (((one b).mul e.ix).mul ν) :=
  fun j => swapFactorsMatrix (φ j) (GridEvaluationMatrix (e.e j) (N j) (x j))
variable (e) in
abbrev I (φ : ∀ j, A j →+* Matrix (ν.ι j) (ν.ι j) (R j)) (N : ∀ j, A j) (x : ∀ j, V → A j) : Mat R (((one b).mul e.ix).mul ν) (((one b).mul ν).mul e.ix) :=
  fun j => atI (φ j) (SecondGridMatrix (e.e j) (N j) (x j))
variable {φ : ∀ j, A j →+* Matrix (ν.ι j) (ν.ι j) (R j)} {N : ∀ j, A j} {x x' : ∀ j, V → A j}
theorem nearlyInvertible_gridEval {c : ∀ j, R j} {n : ℕ → ℕ} (h : Sc S (one b) fun j => c j ^ n j) (k : Sc S (one b) fun j => (n j).factorial)
    (l : ∀ᶠ j in (b.U : Filter ℕ), ∀ u, e.e j u = n j) (a : ∀ᶠ j in (b.U : Filter ℕ), φ j (N j) = c j • (1 : Matrix _ _ (R j))) :
    S.AsymptoticMatrixCondition (E e φ N x) ∧ S.AsymptoticMatrixCondition (I e φ N x) ∧ ∀ z, S.op (I e φ N x) (S.op (E e φ N x) z) = z := by
  have d := h.all (ι := ((one b).mul ν).mul e.ix) k l
  have m := a.mono fun j a => (swapFactorsMatrix_gridEval_mul_inverse (e := e.e j) (φ j) a (x j)).symm
  have q : S.AsymptoticMatrixCondition (E e φ N x) ∧ S.AsymptoticMatrixCondition (I e φ N x) := UltrafilterModuleSystem.AsymptoticMatrixCondition.of_mul (φ := E e φ N x) (θ := I e φ N x) (UltrafilterModuleSystem.AsymptoticMatrixCondition.nr d (.of_eq m)) (.of_eq (.of_forall fun j => by simp [mul_comm]))
  refine ⟨q.1, q.2, fun z => ((lw S).op_iso _ q.1).1.1.injective ?_⟩
  rw [← (lw S).op_mul _ _ q.1 q.2, op_ev (θ' := fun j => E e φ N x j * I e φ N x j) d m]
  exact (congrFun ((lw S).op_smul _ (fun _ => 1) d).2 _).trans ((lw S).op_one _)
theorem eq_of_pieces_eq {z z' : S.X (ι.mul ν)} {y y'} (h : S.IsDirectSumOfPieces z y) (k : S.IsDirectSumOfPieces z' y') (l : ∀ q, y q = y' q) : z = z' :=
  dist_le_zero.1 (((piecesStatement_holds _ _ _ S).le _ _ _ _ 0 h k).1 (.of_forall fun q => by rw [l, dist_self]))
theorem copies_eq_of_renaming_eq {ρ ρ' : Rg G ν} {y y' : S.X ι} (l : ∀ q : ∀ j, ν.ι j, S.ren (fun j => ρ j (q j)) y = S.ren (fun j => ρ' j (q j)) y') : S.cp ρ y = S.cp ρ' y' :=
  eq_of_pieces_eq ((piecesStatement_holds _ _ _ S).cp _ _) ((piecesStatement_holds _ _ _ S).cp _ _) l
theorem op_copies_left {θ : Mat R κ ι} (q : S.AsymptoticMatrixCondition θ) (ρ : Rg G ν) (y) :
    S.op (ι := ι.mul ν) (κ := κ.mul ν) (fun j => θ j ⊗ₖ (1 : Matrix (ν.ι j) _ (R j))) (S.cp ρ y) = S.cp ρ (S.op θ y) :=
  (lw S).copies_operator_compat ρ ρ θ (fun _ => 1) q UltrafilterModuleSystem.AsymptoticMatrixCondition.one (.of_forall fun j s t h => by rw [not_imp_comm.1 one_apply_ne h]) y
theorem op_right_copies {t : Mat R ν' ν} (q : S.AsymptoticMatrixCondition t) (y : S.X ι) :
    S.op (ι := ι.mul ν) (κ := ι.mul ν') (fun j => (1 : Matrix (ι.ι j) _ (R j)) ⊗ₖ t j) (S.cp 1 y) = S.cp 1 y :=
  ((lw S).copies_operator_compat 1 1 (fun _ => 1) t UltrafilterModuleSystem.AsymptoticMatrixCondition.one q (.of_forall fun _ _ _ _ => rfl) y).trans (by rw [(lw S).op_one])
variable (R e) in
abbrev GridShiftMatrix (s : ℕ → V → ℕ) : Mat R ((one b).mul e.ix) ((one b).mul e.ix) := fun j => shB _ (e.e j) (s j ·)
theorem nearlyInvertible_gridShift (s) : S.AsymptoticMatrixCondition (GridShiftMatrix R e s) := .left (.refl _) (.of_forall fun j => ⟨shB _ _ (-fun u => (s j u : R j)), (boxShiftMatrix_mul _ _).trans ((congrArg _ (neg_add_cancel _)).trans boxShiftMatrix_zero)⟩)
theorem Sh_add (s t y) : S.op (GridShiftMatrix R e (s + t)) y = S.op (GridShiftMatrix R e s) (S.op (GridShiftMatrix R e t) y) := by
  rw [← (lw S).op_mul _ _ (nearlyInvertible_gridShift s) (nearlyInvertible_gridShift t)]
  exact congrArg (S.op · y) (funext fun j => (congrArg _ (funext fun u => Nat.cast_add _ _)).trans (boxShiftMatrix_mul _ _).symm)
theorem gridShift_op_copy (s) (z : S.X (one b)) : S.op (GridShiftMatrix R e s) (S.cp 1 z) = S.cp 1 z := by
  have q : S.AsymptoticMatrixCondition (ι := e.ix) (κ := e.ix) fun j => kp fun u => sh _ (s j u : R j) := .left (.refl _) (.of_forall fun j => ⟨kp fun u => sh _ (-s j u), by
    simp only [kroneckerPi_mul₂, sh_mul, neg_add_cancel, sh_zero, kroneckerProd_smul]; simp⟩)
  exact (congrArg (S.op · _) (funext fun j => by ext y x; simp [shB])).trans (op_right_copies q z)
theorem value_shift_module (ψ : PolynomialModuleFamily R V ν) (s y) : S.vl e (fun j => sf (ψ j) (s j)) y = S.vl e ψ (S.op (GridShiftMatrix R e s) y) := by
  have : S.IsVal e (fun j => sf (ψ j) (s j)) y = S.IsVal e ψ (S.op (GridShiftMatrix R e s) y) := funext fun z => by
    rw [UltrafilterModuleSystem.IsVal, UltrafilterModuleSystem.IsVal, ← op_copies_left (nearlyInvertible_gridShift s), ← (lw S).op_mul _ _ UltrafilterModuleSystem.quasiInvertible_tau ((nearlyInvertible_gridShift s).kron1 ν)]
    simp only [tau_mul_boxShiftMatrix]
  classical exact congrArg (fun P : _ → Prop => if h : ∃ y, P y then h.choose else 0) this
theorem ev (L : S.ValLaws V) (ψ : PolynomialModuleFamily R V ν) (q : S.AsymptoticMatrixCondition (E e (fun j => (ψ j).toRingHom) 1 fun _ => .X)) {T : Rg G e.ix} {y} (m : S.Mod e y)
    (h : ∀ s : ∀ j, e.ix.ι j, S.op (GridShiftMatrix R e fun j u => s j u) y = S.ren (fun j => T j (s j)) y) :
    S.op (E e (fun j => (ψ j).toRingHom) 1 fun _ => .X) (S.cp 1 y) = S.cp T (S.vl e ψ y) := by
  let Ψ : PolynomialModuleFamily R V (ν.mul e.ix) := fun j => blockDiagonalModule fun s => sf (ψ j) (s ·)
  let t : Mat R ((one b).mul (ν.mul e.ix)) (((one b).mul e.ix).mul ν) := fun j => cyc _ _ (Ψ j) (mx _ Prod.fst)ᵀ
  let w : Mat R (((one b).mul ν).mul e.ix) ((one b).mul (ν.mul e.ix)) := fun j => mx _ fun a => ((a.1, a.2.1), a.2.2)
  have a : E e (fun j => (ψ j).toRingHom) 1 (fun _ => .X) = fun j => w j * t j := funext fun j => (cyclic_blockDiagonal_eq_swapFactorsMatrix (ψ j)).symm
  rw [a] at q ⊢
  have k := UltrafilterModuleSystem.AsymptoticMatrixCondition.of_mul (φ := w) (θ := t) q (.of_eq (.of_forall fun j => by simp [mul_comm]))
  rw [(lw S).op_mul _ _ k.1 k.2, ← L.full (μ := ν) e Ψ (fun _ => (mx _ Prod.fst)ᵀ) t y (fun _ => rfl) k.2 m]
  exact eq_of_pieces_eq (L.pc (μ := e.ix) e (fun j s => sf (ψ j) (s ·)) Ψ y (fun _ _ => rfl) m) ((piecesStatement_holds _ _ _ S).cp _ _) fun s =>
    (value_shift_module ψ (fun j u => s j u) y).trans (by rw [h, (L.ren e ψ _ y m).2])
variable {T : Rg G e.ix} {y : S.X ((one b).mul e.ix)} {z z' : S.X ((one b).mul ν)}
theorem hom {φ' : ∀ j, A' j →+* Matrix (ν'.ι j) (ν'.ι j) (R j)} {N' x' z'} {t : Mat R ν' ν} (q : S.AsymptoticMatrixCondition (E e φ N x)) (q' : S.AsymptoticMatrixCondition (E e φ' N' x')) (k : S.AsymptoticMatrixCondition t)
    (h : S.op (E e φ N x) (S.cp 1 y) = S.cp T z) (h' : S.op (E e φ' N' x') (S.cp 1 y) = S.cp T z')
    (l : ∀ᶠ j in (b.U : Filter ℕ), t j * φ j (N j) = φ' j (N' j) * t j ∧ ∀ u, t j * φ j (x j u) = φ' j (x' j u) * t j) :
    S.op (ι := (one b).mul ν) (κ := (one b).mul ν') (fun j => (1 : Matrix Unit Unit (R j)) ⊗ₖ t j) z = z' := by
  have a := (UltrafilterModuleSystem.AsymptoticMatrixCondition.one (ι := one b)).kron k
  have c := (UltrafilterModuleSystem.AsymptoticMatrixCondition.one (ι := (one b).mul e.ix)).kron k
  refine ((lw S).cp_iso T).1.injective ?_
  rw [← op_copies_left a, ← h, ← h', ← (lw S).op_mul _ _ (a.kron1 _) q, op_ev (q'.mul c) (l.mono fun j l =>
    (kronecker_mul_swapFactorsMatrix _ _ fun s m => rel_Ev _ _ (intertwinedPairs₂ (t j)) l.1 l.2 s m).symm), (lw S).op_mul _ _ q' c, op_right_copies k]
theorem graded_copy_family (d : ∀ j, ν.ι j → ℕ) (ρ s : Rg G ν) (f : IsConstantOnFibres d ρ) (y : S.X ι) :
    S.gr (ι := ι.mul ν) (fun j a => d j a.2) (fun j a => ρ j a.2) (S.cp s y) = S.cp (ρ * s) y :=
  ((lw S).grading_copies_compat 0 _ 1 _ s (ρ * s) (fun _ _ _ _ => rfl) (fun j _ _ => f j _ _) (by simp) (by simp) y).trans (by rw [(lw S).gr_zero])
theorem tri {φ' : ∀ j, A' j →+* Matrix (ν.ι j) (ν.ι j) (R j)} {N' x'} {d : ∀ j, ν.ι j → ℕ} (q' : S.AsymptoticMatrixCondition (E e φ' N' x'))
    (h : S.op (E e φ N x) (S.cp 1 y) = S.cp T z) (h' : S.op (E e φ' N' x') (S.cp 1 y) = S.cp T z')
    (l : ∀ᶠ j in (b.U : Filter ℕ), Tri (d j) (d j) (φ j (N j)) (φ' j (N' j)) ∧ ∀ u, Tri (d j) (d j) (φ j (x j u)) (φ' j (x' j u))) :
    S.gr (ι := (one b).mul ν) (fun j a => d j a.2) 1 z = z' := by
  refine ((lw S).cp_iso T).1.injective ?_
  rw [← (lw S).grading_copies_compat (ι := (one b).mul ν) (ν := e.ix) _ (fun j a => d j a.1.2) 1 1 T T (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (by simp) (by simp), ← h, ← h',
    (lw S).gr_op (ι := ((one b).mul e.ix).mul ν) (fun j a => d j a.2) _ 1 1 (E e φ N x) _ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) q' (l.mono fun j l =>
      ⟨fun a a' => (show Tri (d j) (d j) _ _ from rel_Ev (φ j) (φ' j) (rT _ (d j)) l.1 l.2 a.2 a'.1.2) a.1.2 a'.2, fun _ _ _ => rfl⟩)]
  exact congrArg _ ((graded_copy_family d 1 1 (fun _ _ _ _ => rfl) y).trans (by rw [mul_one]))
theorem spare (q : S.AsymptoticMatrixCondition (I e φ N x)) (i : ∀ z, S.op (I e φ N x) (S.op (E e φ N x) z) = z) (q' : S.AsymptoticMatrixCondition (E e φ N x'))
    (h : S.op (E e φ N x) (S.cp 1 y) = S.cp T z) (h' : S.op (E e φ N x') (S.cp 1 y) = S.cp T z') {d : ∀ j, e.ix.ι j → ℕ} {ρ : Rg G e.ix} (f : IsConstantOnFibres d ρ)
    (l : ∀ᶠ j in (b.U : Filter ℕ), ∀ s t, d j s ≠ d j t → ∃ u, x' j u = x j u ∧ s u ≠ t u) (k : S.cp (ρ * T) z = S.cp T z) : S.cp (ρ * T) z' = S.cp T z' := by
  have a : S.op (fun j => E e φ N x' j * I e φ N x j) (S.cp T z) = S.cp T z' := by rw [(lw S).op_mul _ _ q' q, ← h, i, h']
  rw [← graded_copy_family d ρ T f, ← a, (lw S).gr_op (ι := ((one b).mul ν).mul e.ix) (fun j a => d j a.2) _ (fun j a => ρ j a.2) _ _ _ (fun j _ _ => f j _ _)
    (fun j _ _ => f j _ _) (q'.mul q) (l.mono fun j l => ?_), graded_copy_family d ρ T f, k]
  have o : ∀ a a', d j a.2 ≠ d j a'.2 → (E e φ N x' j * I e φ N x j) a a' = 0 := fun a a' n => let ⟨u, r, s⟩ := l _ _ n
    by rw [swapFactorsMatrix_mul_apply, gridEval_mul_gridInverse_apply_eq_zero _ r s, map_zero, Matrix.zero_apply]
  exact ⟨fun a a' => ⟨fun n => o a a' n.ne, by split_ifs with n; exacts [rfl, o a a' n]⟩, fun a a' n => f j _ _ (not_imp_comm.1 (o a a') n)⟩

end TranscendenceDegreeOne.E.TX
