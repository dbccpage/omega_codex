import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.Statements
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.PoincareSeries.OpenCellIwahori
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Basic
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.CuspFormClasses

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Pointwise

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Steinberg (AdicGeneralLinear Fix IsLocalWhittakerFunction off)
open GeneralLinearForms.Steinberg.Base
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi wl)
open GeneralLinearForms.Arcs (intAt muAt)
namespace SeedP
variable {n r : ℕ}

section
variable {R : Type} [CommRing R]
theorem inc_vec (x : Fin r → R) : inc R (r + 1) r *ᵥ x = Fin.snoc x 0 := by
  funext a
  refine Fin.lastCases ?_ (fun a => ?_) a
  · have : ∀ b : Fin r, ¬r = b.val := fun b => b.2.ne'
    simp [inc, mulVec, dotProduct, this]
  · simp [inc, mulVec, dotProduct, Fin.val_inj]
theorem transpose_inclusion_mulVec (w : Fin (r + 1) → R) : (inc R (r + 1) r)ᵀ *ᵥ w = Fin.init w := by
  funext a
  have : ¬r = a.val := a.2.ne'
  simp [inc, mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.val_inj, this, Fin.init]
theorem up_val (x : GL (Fin r) R) : (up r.le_succ x).val = 1 + inc R (r + 1) r * (x.val - 1) * (inc R (r + 1) r)ᵀ := rfl
theorem up_vec (x : GL (Fin r) R) (w : Fin (r + 1) → R) : (up r.le_succ x).val *ᵥ w = Fin.snoc (x.val *ᵥ Fin.init w) (w (Fin.last r)) := by
  rw [up_val, add_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, transpose_inclusion_mulVec, inc_vec, sub_mulVec, one_mulVec]
  funext a
  refine Fin.lastCases ?_ (fun a => ?_) a
  · simp
  · simp [Fin.init]
theorem up_det (x : GL (Fin r) R) : (up r.le_succ x).val.det = x.val.det := by
  rw [up_val, det_one_add_mul_comm, ← Matrix.mul_assoc, inc_mul r.le_succ, Matrix.one_mul, add_sub_cancel]
theorem col_val (y : Fin r → R) (a b) : (RankinSelbergDefinitions.col r y : GL (Fin (r + 1)) R).val a b =
    (1 : Matrix _ _ R) a b + if b = Fin.last r then Fin.snoc (α := fun _ => R) y 0 a else 0 := by
  show (1 : Matrix _ _ R) a b + blk _ a b = _
  congr 1
  refine Fin.lastCases ?_ (fun a => ?_) a
  · simp [blk]
  · refine Fin.lastCases ?_ (fun b => ?_) b
    · simp [blk]
    · simp [blk]
theorem col_vec (y : Fin r → R) (w : Fin (r + 1) → R) :
    (RankinSelbergDefinitions.col r y : GL (Fin (r + 1)) R).val *ᵥ w = Fin.snoc (Fin.init w + w (Fin.last r) • y) (w (Fin.last r)) := by
  funext a
  simp only [mulVec, dotProduct, col_val, add_mul, Finset.sum_add_distrib, one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  refine Fin.lastCases ?_ (fun a => ?_) a
  · simp
  · simp [Fin.init, mul_comm]
theorem col_add (y z : Fin r → R) : (RankinSelbergDefinitions.col r (y + z) : GL (Fin (r + 1)) R) = RankinSelbergDefinitions.col r y * RankinSelbergDefinitions.col r z :=
  Units.ext (ext_iff_mulVec.2 fun w => by
    rw [Units.val_mul, ← mulVec_mulVec]
    simp only [col_vec, Fin.init_snoc, Fin.snoc_last, smul_add]
    congr 1; abel)
theorem col_inv (y : Fin r → R) : (RankinSelbergDefinitions.col r y : GL (Fin (r + 1)) R)⁻¹ = RankinSelbergDefinitions.col r (-y) := by
  have : (RankinSelbergDefinitions.col r (0 : Fin r → R) : GL (Fin (r + 1)) R) = 1 := by simpa using col_add (0 : Fin r → R) 0
  rw [inv_eq_iff_mul_eq_one, ← col_add, add_neg_cancel, this]
theorem col_up (x : GL (Fin r) R) (y : Fin r → R) : RankinSelbergDefinitions.col r y * up r.le_succ x = up r.le_succ x * RankinSelbergDefinitions.col r ((x⁻¹).val *ᵥ y) :=
  Units.ext (ext_iff_mulVec.2 fun w => by
    rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    simp only [col_vec, up_vec, Fin.init_snoc, Fin.snoc_last, mulVec_add, mulVec_smul, mulVec_mulVec, Units.mul_inv, one_mulVec])
theorem map_col {R' : Type} [CommRing R'] (f : R →+* R') (y : Fin r → R) :
    GeneralLinearGroup.map f (RankinSelbergDefinitions.col r y : GL (Fin (r + 1)) R) = RankinSelbergDefinitions.col r fun i => f (y i) := by
  ext a b
  show f ((RankinSelbergDefinitions.col r y : GL (Fin (r + 1)) R).val a b) = _
  rw [col_val, col_val, map_add, one_apply, one_apply]
  refine Fin.lastCases ?_ (fun a => ?_) a <;> simp [apply_ite f]
theorem map_up {R' : Type} [CommRing R'] (f : R →+* R') (x : GL (Fin r) R) :
    GeneralLinearGroup.map f (up r.le_succ x) = up r.le_succ (GeneralLinearGroup.map f x) := Proofs₂.BandIdentityComparison.map_up f _ x
theorem map_cyc {R' : Type} [CommRing R'] (f : R →+* R') : GeneralLinearGroup.map f (cyc r) = cyc r := by
  rw [cyc, cyc, map_mul, map_up, ((converseParameterLists_wl_holds R _).2.2.2.2.2 R' f).1, ((converseParameterLists_wl_holds R _).2.2.2.2.2 R' f).1]
def lc (g : GL (Fin (r + 1)) R) : Fin (r + 1) → R := fun i => g.inv i (Fin.last r)
theorem lc_mul (g h : GL (Fin (r + 1)) R) : lc (g * h) = (h⁻¹).val *ᵥ lc g := rfl
theorem lc_one : lc (1 : GL (Fin (r + 1)) R) = Pi.single (Fin.last r) 1 := by
  funext i
  show (1 : Matrix _ _ R) i _ = _
  rw [one_apply, Pi.single_apply]
variable [TopologicalSpace R] [IsTopologicalRing R]
theorem cont_lc (i) : Continuous fun g : GL (Fin (r + 1)) R => lc g i := Units.continuous_coe_inv.matrix_elem i _
theorem cont_up : Continuous (up r.le_succ : GL (Fin r) R → GL (Fin (r + 1)) R) := Continuous.units_map _
  (continuous_const.add ((continuous_const.matrix_mul (continuous_id.sub continuous_const)).matrix_mul continuous_const))
theorem cont_col : Continuous (RankinSelbergDefinitions.col r : (Fin r → R) → GL (Fin (r + 1)) R) := by
  have c : Continuous fun y : Fin r → R => (RankinSelbergDefinitions.col r y : GL (Fin (r + 1)) R).val := continuous_matrix fun a b => by
    simp only [col_val]
    refine continuous_const.add (Continuous.if_const _ ?_ continuous_const)
    refine Fin.lastCases ?_ (fun a => ?_) a
    · simpa using continuous_const
    · simpa using continuous_apply a
  refine Units.continuous_iff.2 ⟨c, ?_⟩
  simp only [col_inv]
  exact c.comp continuous_neg
end

variable {v : Pl ℚ}
instance ultra : IsUltrametricDist (v.adicCompletion ℚ) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => (((adelic_analysis_basis_statement ℚ).nrm v x).2.2 y).2
def openBruhatCell (v : Pl ℚ) (r : ℕ) : Set (AdicGeneralLinear v (r + 1)) := {g | lc g (Fin.last r) ≠ 0}
def openCellUnipotentCoord (g : AdicGeneralLinear v (r + 1)) : Fin r → v.adicCompletion ℚ := -(lc g (Fin.last r))⁻¹ • Fin.init (lc g)
theorem cell_open : IsOpen (openBruhatCell v r) := isOpen_ne_fun (cont_lc _) continuous_const

theorem lower {g : AdicGeneralLinear v (r + 1)} (h : Lower g) : g ∈ openBruhatCell v r ∧ openCellUnipotentCoord g = 0 := by
  have e (i) : lc g i * g.val (Fin.last r) (Fin.last r) = (1 : Matrix _ _ _) i (Fin.last r) := by
    rw [← g.inv_val, mul_apply, Finset.sum_eq_single (Fin.last r) (fun b _ hb => by rw [h b hb, mul_zero]) (by simp)]; rfl
  have e1 := e (Fin.last r)
  rw [one_apply_eq] at e1
  refine ⟨left_ne_zero_of_mul_eq_one e1, funext fun i => ?_⟩
  have e2 := e i.castSucc
  rw [one_apply_ne (Fin.castSucc_ne_last i)] at e2
  simp [openCellUnipotentCoord, Fin.init, (mul_eq_zero.1 e2).resolve_right (right_ne_zero_of_mul_eq_one e1)]

theorem princ_data (L : St_local) (v : Pl ℚ) (n m : ℕ) : ∃ K : Subgroup (AdicGeneralLinear v n), IsOpen (K : Set (AdicGeneralLinear v n)) ∧ IsCompact (K : Set (AdicGeneralLinear v n)) ∧ ↑K = princ v n m := by
  obtain ⟨c, o, ⟨K, e⟩, -⟩ := L.grp v n m (princ v n m) (by simp)
  exact ⟨K, e ▸ o, e ▸ c, e⟩
theorem princ_nhds (L : St_local) (v : Pl ℚ) (n m : ℕ) : princ v n m ∈ 𝓝 1 := by
  obtain ⟨K, o, -, e⟩ := princ_data L v n m
  exact e ▸ o.mem_nhds K.one_mem

theorem cell (L : St_local) : Cell (up r.le_succ) (RankinSelbergDefinitions.col r) (fun x y => (x⁻¹).val *ᵥ y) (openBruhatCell v r) openCellUnipotentCoord where
  cup := cont_up
  cu := cont_col
  ca := (Units.continuous_coe_inv.comp continuous_snd).matrix_mulVec continuous_fst
  add := col_add
  swap := col_up
  zero _ := mulVec_zero _
  op := cell_open
  cy := by
    have c : Continuous fun g : AdicGeneralLinear v (r + 1) => Fin.init (lc g) := continuous_pi fun i => cont_lc i.castSucc
    exact ((cont_lc _).continuousOn.inv₀ fun _ h => h).neg.smul c.continuousOn
  one := lower fun _ h => one_apply_ne h
  uu g h y := by
    have h' : lc g (Fin.last r) ≠ 0 := h
    simp only [openBruhatCell, openCellUnipotentCoord, Set.mem_setOf_eq, lc_mul, col_inv, col_vec, Fin.snoc_last, Fin.init_snoc, smul_add, smul_smul]
    exact ⟨h, by rw [neg_mul, inv_mul_cancel₀ h', neg_one_smul, neg_neg]⟩
  xx g h x := by
    simp only [openBruhatCell, openCellUnipotentCoord, Set.mem_setOf_eq, lc_mul, ← map_inv, up_vec, Fin.snoc_last, Fin.init_snoc, mulVec_smul]
    exact ⟨h, trivial⟩
  smallG U h := by
    obtain ⟨m, hm⟩ := L.nhds v _ U h
    obtain ⟨K, o, c, e⟩ := princ_data L v (r + 1) m
    exact ⟨K, o, c, e ▸ hm⟩
  smallV U h := by
    obtain ⟨ε, p, hε⟩ := Metric.mem_nhds_iff.1 h
    exact ⟨_, IsUltrametricDist.isClopen_ball 0 ε, Metric.mem_ball_self p, hε⟩

structure Good (k : AdicGeneralLinear v r → ℂ) (A A' : AdicGeneralLinear v (r + 1) → ℂ) : Prop where
  step : Step A
  step' : Step A'
  cell : ∀ g, A g ≠ 0 → g ∈ openBruhatCell v r
  eq : ∀ g, Lower g → ∀ y, A (g * RankinSelbergDefinitions.col r y) = ∫ x, k x * A' (g * up r.le_succ x * RankinSelbergDefinitions.col r y) ∂muAt r v

theorem one_prime (L : St_local) (Kir : St_kirillov) (hr : 1 ≤ r) {k : AdicGeneralLinear v r → ℂ} (hk : Generic k) {W : AdicGeneralLinear v (r + 1) → ℂ} {m : ℕ} (w : IsLocalWhittakerFunction v W)
    (f : Fix v (.id _) (princ v (r + 1) m) W) (ne : W ≠ 0) : ∃ y A A', Good k A A' ∧ ∫ x, conj (A x) * W (cyc r * x * y) ∂muAt (r + 1) v ≠ 0 := by
  have dm (x y : AdicGeneralLinear v (r + 1)) : ‖(x * y).val.det‖ = ‖x.val.det‖ * ‖y.val.det‖ := by rw [Units.val_mul, det_mul, norm_mul]
  obtain ⟨y, hy⟩ := Kir r hr v k (fun g => ‖g.val.det‖ * W g) m hk
    (fun y g h => by simp only [dm, w y g h, Proofs₂.HermiteNormalFormExistence.uni_det h, norm_one, one_mul]; ring)
    (fun x h g => by
      have := f x h g
      simp only [MonoidHom.id_apply] at this ⊢
      rw [this, dm, (Arcs.LocalHaarMeasure.mem_K.1 h.1).2, mul_one])
    (by
      obtain ⟨g, hg⟩ := Function.ne_iff.1 ne
      exact Function.ne_iff.2 ⟨g, mul_ne_zero (by simpa using det_ne v g) hg⟩)
  have hW : ∀ᶠ z in 𝓝 (1 : AdicGeneralLinear v (r + 1)), ∀ g, W (cyc r * (g * z) * y) = W (cyc r * g * y) := by
    have c : Continuous fun z : AdicGeneralLinear v (r + 1) => y⁻¹ * z * y := (continuous_const.mul continuous_id).mul continuous_const
    refine ((c.tendsto' 1 1 (by simp)).eventually_mem (princ_nhds L v _ m)).mono fun z hz g => ?_
    rw [← f (y⁻¹ * z * y) hz (cyc r * g * y), MonoidHom.id_apply]
    generalize (cyc r : AdicGeneralLinear v (r + 1)) = α
    congr 1; group
  obtain ⟨A, A', s, s', d, e, z⟩ := (cell L).main (muAt (r + 1) v) (Measure.pi fun _ => volume) (muAt r v) (χ := fun x => ‖x.val.det‖) (fun _ => norm_nonneg _)
    (fun x U o => by
      have c : Continuous fun y : Fin r → v.adicCompletion ℚ => (x⁻¹).val *ᵥ y := continuous_const.matrix_mulVec continuous_id
      have i : ‖(x⁻¹).val.det‖⁻¹ = ‖x.val.det‖ := inv_eq_of_mul_eq_one_right (by rw [← norm_mul, ← det_mul, Units.inv_mul, det_one, norm_one])
      rw [← Measure.map_apply c.measurable o.measurableSet, GodementJacquet.LocalFieldLinearChange.vec_map _ Arcs.LocalHaarMeasure.scal _ (det_ne v _), i]
      rfl)
    hk.1.1.continuous hk.1.2 (W := fun g => W (cyc r * g * y)) hW (fun z => hy (by
      rw [Arcs.LocalHaarMeasure.int, ← mul_zero ((‖(cyc r : AdicGeneralLinear v (r + 1)).val.det‖ * ‖y.val.det‖ : ℝ) : ℂ), ← z, ← integral_const_mul]
      simp only [dm, up_det]
      congr 1; funext x; push_cast; ring))
  exact ⟨y, A, A', ⟨s, s', d, fun g h => e g (lower h).1 (lower h).2⟩, z⟩

theorem type_cell (δ : (v.adicCompletion ℚ)ˣ) (g : AdicGeneralLinear v (r + 1)) : ∃ s : AdicGeneralLinear v (r + 1), ∀ u x, InJ v δ u x → g * x⁻¹ * s⁻¹ ∈ openBruhatCell v r := by
  have c : lc g ≠ 0 := fun e => by
    have := lc_mul g g⁻¹
    rw [mul_inv_cancel, e, mulVec_zero, lc_one] at this
    simpa using congrFun this (Fin.last r)
  obtain ⟨a, h⟩ := entry (norm_pos_iff.2 δ.ne_zero) c
  refine ⟨GeneralLinearGroup.swap _ (Fin.last r) a, fun u x j => ?_⟩
  show lc _ _ ≠ 0
  rw [lc_mul, lc_mul, inv_inv, inv_inv]
  refine (swap_mulVec_apply _ _ _).trans_ne (h _ ?_ (fun b l => ?_) fun b l => ?_)
  · have := j.2 a a
    rw [ite_eq_right (lt_irrefl a), ite_eq_left rfl, ← j.1] at this
    rw [← sub_add_cancel (x.val a a) u, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne, max_eq_right this.le, j.1]
  · simpa only [ite_eq_left l] using j.2 a b
  · simpa only [ite_eq_right l.not_gt, ite_eq_right l.ne'] using j.2 a b

end SeedP
end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
