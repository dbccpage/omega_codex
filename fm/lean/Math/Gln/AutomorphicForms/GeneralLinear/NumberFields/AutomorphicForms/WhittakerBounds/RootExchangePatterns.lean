import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.WhittakerBounds.RootExchangeBounds

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Main.Top
open GeneralLinearForms.ConverseTheoremPreliminaries (nm)
namespace RootExchange₄
variable {k : Type} [Field k] [NumberField k] {M n q : ℕ} {E : ℕ → ℕ → Prop} {Φ : G k M → ℂ} {u u' : G k M}

def lo (n q a b : ℕ) : Prop := n ≤ a ∧ a < q ∧ b < n
def vv (n q a b : ℕ) : Prop := n ≤ a ∧ a ≤ q ∧ b = q + 1
theorem ab_lo : IsSquareZeroPattern (lo n q) := fun a b c => by unfold lo; omega
theorem isSquareZeroPattern_vv : IsSquareZeroPattern (vv n q) := fun a b c => by unfold vv; omega
def IsIdentityOutsideRows (n q : ℕ) (u : G k M) : Prop := HasEntriesSupportedIn (fun a _ => n ≤ a ∧ a < q) (u.val - 1)
theorem supported_top (Z : Matrix (Fin M) (Fin M) (Ad k)) : HasEntriesSupportedIn (fun _ _ => True) Z := fun _ _ h => absurd trivial h
theorem IsIdentityOutsideRows.mul (h : IsIdentityOutsideRows n q u) (h' : IsIdentityOutsideRows n q u') : IsIdentityOutsideRows n q (u * u') := by
  rw [IsIdentityOutsideRows, Units.val_mul, show u.val * u'.val - 1 = (u.val - 1) * u'.val + (u'.val - 1) by rw [sub_mul]; simp]
  exact (HasEntriesSupportedIn.mul h (supported_top _) fun _ _ _ e _ => e).add h'
theorem hq_el_of_row_bounds {Z} (e : IsSquareZeroPattern E) (h : HasEntriesSupportedIn E Z) (e' : ∀ a b, E a b → n ≤ a ∧ a < q) : IsIdentityOutsideRows n q (el Z : G k M) := by
  rw [IsIdentityOutsideRows, onePlus_val (h.zero h e), add_sub_cancel_left]; exact h.mono e'
theorem isIdentityOutsideRows_onePlus_mask (x) : IsIdentityOutsideRows n q (el (maskedMatrix (lo n q) x) : G k M) := hq_el_of_row_bounds ab_lo (supported_mask _ x) fun _ _ h => ⟨h.1, h.2.1⟩
def IsPatternInvariant (E : ℕ → ℕ → Prop) (Φ : G k M → ℂ) : Prop := ∀ Z : Matrix (Fin M) (Fin M) k, HasEntriesSupportedIn E Z → ∀ g, Φ (el (Z.map (algebraMap k (Ad k))) * g) = Φ g
theorem isPatternInvariant_of_invariant (h : IsInvariantRationalUnipotentFromRow q Φ) (e : IsSquareZeroPattern E) (e' : ∀ a b, E a b → a < q) : IsPatternInvariant E Φ := fun Z s g => by
  rw [← onePlus_map _ (s.zero s e)]; exact h _ g (qs_el_of_row_lt e s e')
theorem continuous_el_mask (e : IsSquareZeroPattern E) : Continuous fun x => (el (maskedMatrix E x) : G k M) := continuous_onePlus continuous_mask e (supported_mask E)
theorem cp (c : Continuous Φ) (e : IsSquareZeroPattern E) (h : IsPatternInvariant E Φ) (g) : Continuous (fun x => Φ (el (maskedMatrix E x) * g)) ∧ Per fun x => Φ (el (maskedMatrix E x) * g) :=
  ⟨c.comp ((continuous_el_mask e).mul continuous_const), fun ξ x => by
    simp only [mask_add₂, onePlus_add₂ e (supported_mask _ _) (supported_mask _ _), mul_assoc]
    exact (congrArg (fun Z => Φ (el Z * _)) (mask_map₂ (algebraMap k (Ad k)) ξ)).symm.trans (h _ (supported_mask _ _) _)⟩
theorem el_msk_mul_el_mul (e : IsSquareZeroPattern E) {Z} (s : HasEntriesSupportedIn E Z) (x) (g : G k M) : el (maskedMatrix E x) * (el Z * g) = el (maskedMatrix E (x + fun p => Z p.1 p.2)) * g := by
  rw [mask_add₂, s.maskedMatrix_eq_self_of_supported, onePlus_add₂ e (supported_mask _ _) s, mul_assoc]

variable [AdeleTopologyProperties k]
def Lo (E : ℕ → ℕ → Prop) (Φ : G k M → ℂ) (g : G k M) : ℂ := avg fun x => Φ (el (maskedMatrix E x) * g)
section
variable (c : Continuous Φ) (hq : n ≤ q) (h : IsPatternInvariant (lo n (q + 1)) Φ)
include c hq h
theorem lo_rw (hu : IsIdentityOutsideRows n q u) (x : Fin n → Ad k) (g) : Lo (lo n q) Φ (u * (el (rw q x) * g)) = Lo (lo n q) Φ (el (rw q x) * (u * g)) := by
  have s : HasEntriesSupportedIn (lo n q) ((u.val - 1) * rw q x) := HasEntriesSupportedIn.mul hu (supported_rowMatrix q x) fun _ _ _ e e' => ⟨e.1, e.2, e'.2⟩
  obtain ⟨c1, p1⟩ := cp c (ab_lo (n := n) (q := q)) (fun Z s => h Z (s.mono fun a b => by unfold lo; omega)) (el (rw q x) * (u * g))
  rw [← mul_assoc u, mul_el_eq_el_mul_el_mul u (ab_lo (n := n) (q := q + 1)) ((supported_rowMatrix q x).mono fun a b => by unfold lo; omega) (s.mono fun a b => by unfold lo; omega)
    ((supported_rowMatrix q x).zero hu fun a b c => by omega), mul_assoc, mul_assoc]
  simp only [Lo, el_msk_mul_el_mul ab_lo s]
  exact (adelicAnalysis_average_holds k _).shift _ _ c1 p1
theorem lo_per (hu : IsIdentityOutsideRows n q u) (ξ : Fin n → k) (g) : Lo (lo n q) Φ (u * (el (rw q (ra ξ)) * g)) = Lo (lo n q) Φ (u * g) := by
  rw [lo_rw c hq h hu]
  refine congrArg avg (funext fun x => ?_)
  rw [← mul_assoc, onePlus_comm (ab_lo (n := n) (q := q + 1)) ((supported_mask _ x).mono fun a b => by unfold lo; omega) ((supported_rowMatrix q _).mono fun a b => by unfold lo; omega), mul_assoc]
  exact (congrArg (fun Z => Φ (el Z * _)) (rw_map (algebraMap k (Ad k)) q ξ)).symm.trans (h _ ((supported_rowMatrix q _).mono fun a b => by unfold lo; omega) _)
theorem lo_succ (hu : IsIdentityOutsideRows n q u) (g) : avg (fun x : Fin n → Ad k => Lo (lo n q) Φ (u * (el (rw q x) * g))) = Lo (lo n (q + 1)) Φ (u * g) := by
  obtain ⟨c1, p1⟩ := cp c ab_lo h (u * g)
  simp only [lo_rw c hq h hu]
  rw [Lo, split c1 p1 (f := fun (x : Fin n → Ad k) p => rw q x p.1 p.2) (g := fun y p => if p.1.val = q ∧ p.2.val < n then 0 else y p)
    ⟨continuous_pi fun p => by simp only [rw_ap]; split_ifs; exacts [continuous_apply _, continuous_const],
      fun x y => funext fun p => by simp only [rw_ap, Pi.add_apply]; split_ifs <;> simp, fun ξ => ⟨fun p => rw q ξ p.1 p.2, funext fun p => by
        simp only [rw_ap, ra]; split_ifs <;> simp⟩⟩
    ⟨continuous_pi fun p => by split_ifs; exacts [continuous_const, continuous_apply _], fun x y => funext fun p => by simp only [Pi.add_apply]; split_ifs <;> simp,
      fun ξ => ⟨fun p => if p.1.val = q ∧ p.2.val < n then 0 else ξ p, funext fun p => by simp only [ra]; split_ifs <;> simp⟩⟩
    fun z => ⟨fun b => if e : q < M then z (⟨q, e⟩, ⟨b, by omega⟩) else 0, z, funext fun p => by
      simp only [rw_ap, Pi.add_apply]
      split_ifs with e e'
      · obtain ⟨rfl, -⟩ := e; simp
      · omega
      · simp⟩]
  refine congrArg avg (funext fun x => congrArg avg (funext fun y => ?_))
  rw [← mul_assoc, ← onePlus_add₂ (ab_lo (n := n) (q := q + 1)) ((supported_mask _ y).mono fun a b => by unfold lo; omega) ((supported_rowMatrix q _).mono fun a b => by unfold lo; omega)]
  refine congrArg (fun Z => Φ (el Z * _)) (Matrix.ext fun a b => ?_)
  simp only [maskedMatrix, of_apply, Matrix.add_apply, Pi.add_apply, rw_ap]
  split_ifs <;> first | (unfold lo at *; omega) | simp
end

theorem lo_top (c : Continuous Φ) (h : IsCuspidalFunction₂ Φ) (hn : 0 < n) (hM : n < M) (g) : Lo (lo n M) Φ g = 0 := by
  have h1 := (s_GodementJacquet_St_iota k M Φ c h).2 n hn hM (transposeInverse₃ g)
  obtain ⟨c1, p1⟩ := cp c (ab_lo (n := n) (q := M)) (isPatternInvariant_of_invariant h.1 ab_lo fun _ _ e => e.2.1) g
  rw [Lo, split c1 p1 (f := fun (x : Blk M n → Ad k) p => -blk x p.2 p.1) (g := fun y p => if p.2.val < n ∧ n ≤ p.1.val then 0 else y p)
    ⟨continuous_pi fun p => by simp only [blk, of_apply]; split_ifs; exacts [(continuous_apply _).neg, continuous_const],
      fun x y => funext fun p => by simp only [blk, of_apply, Pi.add_apply]; split_ifs <;> simp [add_comm], fun ξ => ⟨fun p => -blk ξ p.2 p.1, funext fun p => by
        simp only [blk, of_apply, ra]; split_ifs <;> simp⟩⟩
    ⟨continuous_pi fun p => by split_ifs; exacts [continuous_const, continuous_apply _], fun x y => funext fun p => by simp only [Pi.add_apply]; split_ifs <;> simp,
      fun ξ => ⟨fun p => if p.2.val < n ∧ n ≤ p.1.val then 0 else ξ p, funext fun p => by simp only [ra]; split_ifs <;> simp⟩⟩
    fun z => ⟨fun b => -z b.1.swap, z, funext fun p => by simp only [blk, of_apply, Pi.add_apply]; split_ifs <;> simp⟩, ← h1]
  refine congrArg avg (funext fun x => Eq.trans (congrArg avg (funext fun y => congrArg Φ (Units.ext ?_))) (L_c69.avg_const adelicAnalysis_average_holds _ _))
  rw [Units.val_mul, onePlus_val ((supported_mask _ _).zero (supported_mask _ _) ab_lo)]
  show _ = (g.valᵀ * (1 - blk x))ᵀ
  rw [transpose_mul, transpose_transpose, transpose_sub, transpose_one, sub_eq_add_neg]
  congr 2
  refine Matrix.ext fun a b => ?_
  have := a.2
  simp only [maskedMatrix, of_apply, Matrix.neg_apply, Pi.add_apply, transpose_apply, blk, lo]
  split_ifs <;> first | omega | simp

def LowerColumnMean (n : ℕ) (a b : Fin M) (Φ : G k M → ℂ) (g : G k M) : ℂ := cf (fun x => Φ (el (maskedMatrix (vv n a) x) * g)) (Pi.single (a, b) 1)
omit [AdeleTopologyProperties k] in
theorem rational_single_dotProduct {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι) (x : ι → Ad k) : ra (Pi.single p (1 : k)) ⬝ᵥ x = x p := by
  rw [show ra (Pi.single p (1 : k)) = Pi.single p 1 from funext fun i => by simp only [ra, Pi.single_apply]; split_ifs <;> simp, single_dotProduct, one_mul]
variable {a b : Fin M} (c : Continuous Φ) (hq : n ≤ a.val) (hb : b.val = a.val + 1) (h : IsInvariantRationalUnipotentFromRow (a.val + 1) Φ)
include h
theorem iv_Vv_of_row_lt (e : IsSquareZeroPattern fun i j => vv n a i j ∨ E i j) (e' : ∀ i j, E i j → i < a.val + 1) : IsPatternInvariant E (LowerColumnMean n a b Φ) := fun Z s g => by
  refine congrArg (cf · _) (funext fun x => ?_)
  rw [← mul_assoc, onePlus_comm e ((supported_mask _ x).mono fun _ _ => .inl) ((s.map _).mono fun _ _ => .inr), mul_assoc, isPatternInvariant_of_invariant h (fun i j l p p' => e i j l (.inr p) (.inr p')) e' Z s]
include c hq
theorem Vv_mul_el_cl_eq_psi_mul (hu : IsIdentityOutsideRows n (a + 1) u) (z : Fin n → Ad k) (g) :
    LowerColumnMean n a b Φ (u * (el (cl (a + 1) z) * g)) = psi (((u.val - 1) * cl (M := M) (a + 1) z) a b) * LowerColumnMean n a b Φ (el (cl (a + 1) z) * (u * g)) := by
  have s : HasEntriesSupportedIn (vv n a) ((u.val - 1) * cl (a + 1) z) := HasEntriesSupportedIn.mul hu (supported_columnMatrix _ z) fun _ _ _ => by unfold vv; omega
  obtain ⟨c1, p1⟩ := cp c (isSquareZeroPattern_vv (n := n) (q := a)) (isPatternInvariant_of_invariant h isSquareZeroPattern_vv fun _ _ => by unfold vv; omega) (el (cl (a + 1) z) * (u * g))
  rw [← mul_assoc u, mul_el_eq_el_mul_el_mul (E := fun i j => i ≤ a ∧ j = a + 1) u (fun _ _ _ => by omega) ((supported_columnMatrix _ z).mono fun _ _ => by omega) (s.mono fun _ _ => by unfold vv; omega)
    ((supported_columnMatrix _ z).zero hu fun _ _ _ => by omega), mul_assoc, mul_assoc]
  simp only [LowerColumnMean, el_msk_mul_el_mul isSquareZeroPattern_vv s]
  refine (fourierCoeff_translate c1 p1 _ _).trans ?_
  rw [rational_single_dotProduct]
theorem Vv_mul_el_cl_comm (hu : IsIdentityOutsideRows n a u) (z : Fin n → Ad k) (g) : LowerColumnMean n a b Φ (u * (el (cl (a + 1) z) * g)) = LowerColumnMean n a b Φ (el (cl (a + 1) z) * (u * g)) := by
  rw [Vv_mul_el_cl_eq_psi_mul c hq h (HasEntriesSupportedIn.mono hu fun _ _ => by omega), HasEntriesSupportedIn.mul hu (supported_top _) (fun _ _ _ e _ => e) a b (by omega), ← map_zero (algebraMap k (Ad k)), (adelic_analysis_additive_character k).2.2.2.1, one_mul]
include hb
theorem Vv_el_rw_el_cl_heisenberg (hu : IsIdentityOutsideRows n a u) (x z : Fin n → Ad k) (g) :
    LowerColumnMean n a b Φ (u * (el (rw a x) * (el (cl (a + 1) z) * g))) = psi (x ⬝ᵥ z) * LowerColumnMean n a b Φ (u * (el (cl (a + 1) z) * (el (rw a x) * g))) := by
  rw [Vv_mul_el_cl_comm c hq h hu, ← mul_assoc u, Vv_mul_el_cl_eq_psi_mul c hq h (IsIdentityOutsideRows.mul (HasEntriesSupportedIn.mono hu fun _ _ => by omega) (hq_el_of_row_bounds (ab_rw hq) (supported_rowMatrix _ x) fun _ _ => by omega)), mul_assoc u,
    Units.val_mul, onePlus_val (rw_sq hq _), show u.val * (1 + rw a x) - 1 = (u.val - 1) * (1 + rw a x) + rw a x by rw [sub_mul, one_mul]; abel, add_mul, mul_assoc,
    Matrix.add_apply, HasEntriesSupportedIn.mul hu (supported_top _) (fun _ _ _ e _ => e) a b (by omega), zero_add, ← hb, rw_cl (by omega)]
theorem step_succ_eq_avg_Vv (g) : step 1 (a + 1) Φ g = avg fun z : Fin n → Ad k => LowerColumnMean n a b Φ (el (cl (a + 1) z) * g) := by
  have P := adelic_analysis_additive_character k
  have ls : ∀ x : Fin (a + 1) → Ad k, lastEntry x = x (Fin.last _) := fun x => by
    rw [lastEntry, Finset.sum_eq_single (Fin.last _) (fun i _ e => if_neg fun d => e (Fin.ext (by simpa using d))) (by simp), if_pos (by simp)]
  have hb' := b.2
  rw [step, split ((FourierCoefficientOneStep.cont_int adelic_analysis_additive_character 1 _ Φ c).uncurry_left g) (fun ξ x => by
      have e := ((reductionTheory_matrix_holds k M).map _ (algebraMap k (Ad k))).1 _ ξ
      simp only [((reductionTheory_matrix_holds (Ad k) M).col _ _ _).2.1, ls, Pi.add_apply, map_one, one_mul, P.1, ra, P.2.2.2.1, mul_assoc]
      exact congrArg (· * _) ((congrArg (fun y => Φ (y * _)) e).symm.trans (h _ _ fun i j _ => ((reductionTheory_matrix_holds k M).col _ ξ ξ).1.1 i j)))
    (f := fun (z : Fin n → Ad k) i => if e : i.val < n then z ⟨i, e⟩ else 0) (g := fun (y : Fin M × Fin M → Ad k) i => if i.val < n then 0 else y (⟨i, by omega⟩, b))
    ⟨continuous_pi fun p => by split_ifs; exacts [continuous_apply _, continuous_const], fun x y => funext fun p => by simp only [Pi.add_apply]; split_ifs <;> simp,
      fun ξ => ⟨fun i => if e : i.val < n then ξ ⟨i, e⟩ else 0, funext fun p => by simp only [ra]; split_ifs <;> simp⟩⟩
    ⟨continuous_pi fun p => by split_ifs; exacts [continuous_const, continuous_apply _], fun x y => funext fun p => by simp only [Pi.add_apply]; split_ifs <;> simp,
      fun ξ => ⟨fun i => if i.val < n then 0 else ξ (⟨i, by omega⟩, b), funext fun p => by simp only [ra]; split_ifs <;> simp⟩⟩
    fun z => ⟨fun i => z ⟨i, by omega⟩, fun p => if e : p.1.val < a + 1 then z ⟨p.1, e⟩ else 0, funext fun p => by
      simp only [Pi.add_apply, p.2, dite_true]; split_ifs <;> simp⟩]
  refine congrArg avg (funext fun z => congrArg avg (funext fun y => ?_))
  have e : IsSquareZeroPattern fun i j => i ≤ a ∧ j = a + 1 := fun _ _ _ => by omega
  have s1 := (supported_mask (vv n a) y).mono (E' := fun i j => i ≤ a ∧ j = a + 1) fun _ _ => by unfold vv; omega
  have s2 := (supported_columnMatrix (M := M) (a + 1) z).mono (E' := fun i j => i ≤ a ∧ j = a + 1) fun _ _ => by omega
  beta_reduce
  rw [rational_single_dotProduct, ls, map_one, one_mul, ← mul_assoc, ← onePlus_add₂ e s1 s2]
  congr 3
  · refine Units.ext ((congrArg (1 + ·) (Matrix.ext fun i j => ?_)).trans (onePlus_val ((s1.add s2).zero (s1.add s2) e)).symm)
    simp only [maskedMatrix, of_apply, Matrix.add_apply, Pi.add_apply, cl_ap, blk]
    split_ifs <;> first | (unfold vv at *; omega) | (simp; done) | (obtain rfl : j = b := Fin.ext (by omega); simp)
  · simp [hq.not_gt]

end RootExchange₄
end GeneralLinearForms.Growth
