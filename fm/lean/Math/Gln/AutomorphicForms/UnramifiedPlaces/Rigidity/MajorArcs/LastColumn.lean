import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.Statements
import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.MajorArcs.PoincareSeriesIntegral
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Basic

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator Pointwise

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.AdelicAnalysis (ra)
open GeneralLinearForms.Steinberg (AdicGeneralLinear cv)
open GeneralLinearForms.Steinberg.Base
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.ConverseTheoremPreliminaries (wl IsTrivialOffPlaces)
open GeneralLinearForms.Arcs (Bump)
namespace Major
open GeneralLinearForms.Proofs₂.IwahoriBlockMatrices (mk mk_cc mk_cl mk_lc blockMatrix_last_last ext2 col_val)
open GeneralLinearForms.Proofs₂.MirabolicBlockMatrices (up_val)
variable {n r : ℕ}

section
variable {R R' : Type} [CommRing R] [CommRing R']
def lc (g : GL (Fin (r + 1)) R) : Fin (r + 1) → R := fun i => (g⁻¹).val i (Fin.last r)
theorem lc_mul (g h : GL (Fin (r + 1)) R) : lc (g * h) = (h⁻¹).val *ᵥ lc g := by
  funext i
  rw [lc, _root_.mul_inv_rev, Units.val_mul]
  rfl
theorem lc_eq (g h : GL (Fin (r + 1)) R) : lc g = h.val *ᵥ lc (g * h) := by
  rw [lc_mul, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
theorem up_c (h : GL (Fin r) R) (V : Fin (r + 1) → R) (i : Fin r) : ((up r.le_succ h).val *ᵥ V) i.castSucc = (h.val *ᵥ fun l => V l.castSucc) i := by
  rw [up_val]; simp [mulVec, dotProduct, Fin.sum_univ_castSucc]
theorem up_l (h : GL (Fin r) R) (V : Fin (r + 1) → R) : ((up r.le_succ h).val *ᵥ V) (Fin.last r) = V (Fin.last r) := by
  rw [up_val]; simp [mulVec, dotProduct, Fin.sum_univ_castSucc]
theorem col_c (y : Fin r → R) (V : Fin (r + 1) → R) (i : Fin r) : ((RankinSelbergDefinitions.col r y : GL (Fin (r + 1)) R).val *ᵥ V) i.castSucc = V i.castSucc + y i * V (Fin.last r) := by
  rw [col_val]; simp [mulVec, dotProduct, Fin.sum_univ_castSucc, one_apply]
theorem col_l (y : Fin r → R) (V : Fin (r + 1) → R) : ((RankinSelbergDefinitions.col r y : GL (Fin (r + 1)) R).val *ᵥ V) (Fin.last r) = V (Fin.last r) := by
  rw [col_val]; simp [mulVec, dotProduct, Fin.sum_univ_castSucc]
theorem col_inv (y : Fin r → R) : (RankinSelbergDefinitions.col r y : GL (Fin (r + 1)) R)⁻¹ = RankinSelbergDefinitions.col r (-y) := GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance.col_inv y
theorem col_up (y : Fin r → R) (h : GL (Fin r) R) : (RankinSelbergDefinitions.col r y : GL (Fin (r + 1)) R) * up r.le_succ h = up r.le_succ h * RankinSelbergDefinitions.col r (h.inv *ᵥ y) :=
  (GeneralLinearForms.Proofs₂.MirabolicBlockMatrices.main R r h 0 y).2.1
theorem col_add (a b : Fin r → R) : (RankinSelbergDefinitions.col r a : GL (Fin (r + 1)) R) * RankinSelbergDefinitions.col r b = RankinSelbergDefinitions.col r (a + b) := by
  refine Units.ext (ext_iff_mulVec.2 fun V => funext fun i => ?_)
  rw [Units.val_mul, ← mulVec_mulVec]
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [col_l]
  · simp only [col_c, col_l, Pi.add_apply]; ring
theorem map_mk (f : R →+* R') (A : Matrix (Fin r) (Fin r) R) (c : Fin r → R) : (mk A c 0 1).map f = mk (A.map f) (f ∘ c) 0 1 :=
  ext2 (fun _ _ => by simp) (fun _ => by simp) (fun _ => by simp) (by simp)
theorem map_up (f : R →+* R') (h : GL (Fin r) R) : GeneralLinearGroup.map f (up r.le_succ h) = up r.le_succ (GeneralLinearGroup.map f h) := by
  refine Units.ext ?_
  show (up r.le_succ h).val.map f = _
  rw [up_val, up_val, map_mk, show f ∘ (0 : Fin r → R) = 0 from funext fun _ => map_zero f]
  rfl
theorem map_col (f : R →+* R') (y : Fin r → R) : GeneralLinearGroup.map f (RankinSelbergDefinitions.col r y : GL (Fin (r + 1)) R) = RankinSelbergDefinitions.col r (f ∘ y) := by
  refine Units.ext ?_
  show (RankinSelbergDefinitions.col r y : GL (Fin (r + 1)) R).val.map f = _
  rw [col_val, col_val, map_mk, Matrix.map_one _ (map_zero f) (map_one f)]
theorem map_longestWeylElement (f : R →+* R') : GeneralLinearGroup.map f (wl n) = wl n := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  show f ((1 : Matrix _ _ R) a.rev b) = (1 : Matrix _ _ R') a.rev b
  simp only [one_apply, apply_ite f, map_one, map_zero]
theorem map_cyc (f : R →+* R') : GeneralLinearGroup.map f (cyc r) = cyc r := by rw [cyc, map_mul, map_up, map_longestWeylElement, map_longestWeylElement, cyc]
theorem up_inj : Function.Injective (up r.le_succ : GL (Fin r) R → _) := fun a b e => Units.ext (Matrix.ext fun i l => by
  have := congrArg (fun g : GL (Fin (r + 1)) R => g.val i.castSucc l.castSucc) e
  simpa only [up_val, mk_cc] using this)
theorem up_single (h : GL (Fin r) R) (a : R) : (up r.le_succ h).val *ᵥ Pi.single (Fin.last r) a = Pi.single (Fin.last r) a := by
  funext i
  refine Fin.lastCases (up_l _ _) (fun i => ?_) i
  simp only [up_c, Pi.single_eq_of_ne (Fin.castSucc_ne_last _)]
  exact dotProduct_zero _
theorem cyc_last (i : Fin (r + 1)) : (cyc r : GL (Fin (r + 1)) R).val i (Fin.last r) = (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) R) i 0 := by
  have := congrFun (mulVec_mulVec (Pi.single (Fin.last r) 1) (wl (r + 1) : GL _ R).val (up r.le_succ (wl r)).val) i
  rw [up_single, mulVec_single_one, mulVec_single_one] at this
  refine this.symm.trans ?_
  show (1 : Matrix _ _ R) i.rev (Fin.last r) = _
  simp only [one_apply, Fin.rev_eq_iff, Fin.rev_last]
theorem det_up (h : GL (Fin r) R) : GeneralLinearGroup.det (up r.le_succ h) = GeneralLinearGroup.det h := by
  refine Units.ext ?_
  show (1 + inc R (r + 1) r * (h.val - 1) * (inc R (r + 1) r)ᵀ).det = h.val.det
  rw [det_one_add_mul_comm, ← Matrix.mul_assoc, inc_mul r.le_succ, Matrix.one_mul, add_sub_cancel]
theorem det_uni {i : ℕ} (x : Blk n i → R) : GeneralLinearGroup.det (uni x) = 1 := by
  have z (a b : Fin n) (h : b ≤ a) : blk x a b = 0 := dite_eq_right fun c => by have := Fin.le_def.1 h; omega
  refine Units.ext ?_
  show (1 + blk x).det = 1
  rw [det_of_isUpperTriangular fun a b (h : b < a) => by rw [Matrix.add_apply, z a b h.le, one_apply_ne h.ne', add_zero]]
  exact Finset.prod_eq_one fun a _ => by rw [Matrix.add_apply, z a a le_rfl, one_apply_eq, add_zero]
theorem uni_zero {i : ℕ} (x : Blk (r + 1) i → R) (a : Fin (r + 1)) : (uni x).val a 0 = (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) R) a 0 := by
  have : blk x a 0 = 0 := dite_eq_right fun c => by have : (0 : Fin (r + 1)).val = 0 := rfl; omega
  show (1 + blk x) a 0 = _
  rw [Matrix.add_apply, this, add_zero]
theorem lower {g : GL (Fin (r + 1)) R} {a : Rˣ} (h : lc g = Pi.single (Fin.last r) a.val) (i : Fin (r + 1)) (hi : i ≠ Fin.last r) : g.val i (Fin.last r) = 0 := by
  have e := congrFun (lc_eq 1 g) i
  rw [one_mul, h, lc, inv_one, Units.val_one, one_apply_ne hi, mulVec, dotProduct_single] at e
  exact a.mul_left_eq_zero.1 e.symm

variable [TopologicalSpace R] [IsTopologicalRing R]
theorem cont_up : Continuous (up r.le_succ : GL (Fin r) R → _) :=
  Continuous.units_map _ (continuous_const.add ((continuous_const.matrix_mul (continuous_id.sub continuous_const)).matrix_mul continuous_const))
theorem cont_col (l : ℕ) : Continuous (RankinSelbergDefinitions.col l : (Fin l → R) → GL (Fin n) R) := by
  have c : Continuous fun x : Fin l → R => blk (n := n) (i := l) fun p => if p.1.2.val = l then x ⟨p.1.1, p.2.1⟩ else 0 :=
    continuous_matrix fun a b => by
      simp only [blk, of_apply]
      split_ifs <;> fun_prop
  exact Units.continuous_iff.2 ⟨continuous_const.add c, continuous_const.sub c⟩
omit [IsTopologicalRing R] in
theorem cont_lc (i : Fin (r + 1)) : Continuous fun g : GL (Fin (r + 1)) R => lc g i := Units.continuous_coe_inv.matrix_elem _ _
end

theorem logNorm_one₆ : ln (1 : (Ad ℚ)ˣ) = 0 := by simpa using (adelic_analysis_logarithm_statement ℚ).mul 1 1
theorem logNorm_idele_inv₂ (a : (Ad ℚ)ˣ) : ln a⁻¹ = -ln a := by
  have := (adelic_analysis_logarithm_statement ℚ).mul a a⁻¹
  rw [mul_inv_cancel, logNorm_one₆] at this
  linarith
theorem logNormDet_mul₈ (g h : G ℚ n) : lnd (g * h) = lnd g + lnd h := by rw [lnd, map_mul, (adelic_analysis_logarithm_statement ℚ).mul]; rfl
theorem logNormDet_inv₃ (g : G ℚ n) : lnd g⁻¹ = -lnd g := by rw [lnd, map_inv, logNorm_idele_inv₂]; rfl
theorem logNormDet_rational₅ (γ : GL (Fin n) ℚ) : lnd (rat γ : G ℚ n) = 0 :=
  (congrArg ln (GeneralLinearGroup.map_det _ γ)).trans ((adelic_analysis_logarithm_statement ℚ).rat _)
theorem logNormDet_blockEmbedding₂ (h : G ℚ r) : lnd (up r.le_succ h) = lnd h := congrArg ln (det_up h)
theorem logNormDet_column (l : ℕ) (y : Fin l → Ad ℚ) : lnd (RankinSelbergDefinitions.col l y : G ℚ n) = 0 := (congrArg ln (det_uni _)).trans logNorm_one₆
theorem lnd_cyc_eq_zero : lnd (cyc r : G ℚ (r + 1)) = 0 := (congrArg lnd (map_cyc (algebraMap ℚ (Ad ℚ))).symm).trans (logNormDet_rational₅ _)
theorem logNormDet_scalar₄ (z : (Ad ℚ)ˣ) : lnd (blockScalarDiagonal n z : G ℚ n) = n * ln z := by
  have e : GeneralLinearGroup.det (blockScalarDiagonal n z : G ℚ n) = z ^ n := Units.ext (by simp [scalarMatrix_val₃])
  have p (m : ℕ) : ln (z ^ m) = m * ln z := by
    induction m with
    | zero => simp [logNorm_one₆]
    | succ m ih => rw [pow_succ, (adelic_analysis_logarithm_statement ℚ).mul, ih]; push_cast; ring
  rw [lnd, e, p]
theorem continuous_logNormDet_adelic : Continuous (lnd : G ℚ n → ℝ) :=
  (adelic_analysis_logarithm_statement ℚ).cont.comp (Units.continuous_iff.2 ⟨Units.continuous_val.matrix_det, Units.continuous_coe_inv.matrix_det⟩)
theorem det_ginf_eq_pinf_det₂ (g : G ℚ n) : (glInfiniteComponent g).val.det = pinf g.val.det := (pinf.map_det g.val).symm
theorem logNormDet_finiteInclusion (v : Pl ℚ) (x : AdicGeneralLinear v n) : lnd (finitePlaceEmbedding v x : G ℚ n) = Real.log ‖x.val.det‖ := by
  have J := (adelicAnalysis_aux_three_holds ℚ n).jF v x
  rw [lnd, (adelic_analysis_logarithm_statement ℚ).fin _ {v} (by rw [GeneralLinearGroup.val_det_apply, ← det_ginf_eq_pinf_det₂, J.1]; simp)
    (fun u hu => by rw [GeneralLinearGroup.val_det_apply, ← det_localComponent, J.2.2 u (by simpa using hu)]; simp),
    Finset.sum_singleton, GeneralLinearGroup.val_det_apply, ← det_localComponent, J.2.1]
theorem lnd_eq_log_norm_det_ginf {x : G ℚ n} (h : IsTrivialOff ∅ x) : lnd x = Real.log ‖(glInfiniteComponent x).val.det‖ := by
  rw [lnd, ln, GeneralLinearGroup.val_det_apply, norm_eq, det_ginf_eq_pinf_det₂, finprod_eq_one_of_forall_eq_one fun v => by rw [← det_localComponent, h v id]; simp, mul_one]
theorem norm_det {v : Pl ℚ} (x : AdicGeneralLinear v n) : ‖x.val.det‖ = q v ^ ordDet x⁻¹ := by
  have e : ‖(x⁻¹).val.det‖ = q v ^ (-ordDet x⁻¹) := (((adelic_analysis_basis_statement ℚ).nrm v _).2.1 _).1 (by
    rw [ordDet, Arcs.ordAt, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 (det_ne v _))])
  have b : x.val.det * (x⁻¹).val.det = 1 := by rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  rw [eq_inv_of_mul_eq_one_left b, norm_inv, e, _root_.zpow_neg, inv_inv]
theorem ultra (v : Pl ℚ) : IsUltrametricDist (v.adicCompletion ℚ) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => (((adelic_analysis_basis_statement ℚ).nrm v x).2.2 y).2
theorem one_le_q (v : Pl ℚ) : 1 ≤ q v := Nat.one_le_cast.2 (Nat.cast_pos.1 (q_pos v))
theorem norm_mul_infinitePart (a b : EE ℚ) : ‖a * b‖ = ‖a‖ * ‖b‖ := by simp only [← norm_eq, map_mul]

def truncateAt (w : Pl ℚ) (m : ℕ) (f : Fn n) : Fn n := fun g => if gv w g ∈ lastColumnCongruence w n m then f g else 0
theorem cut_cc (H : St_local) (w : Pl ℚ) (m : ℕ) {f : Fn n} (hf : IsContinuousCompactSupport₆ f) : IsContinuousCompactSupport₆ (truncateAt w m f) := by
  obtain ⟨-, a, ⟨K, hK⟩, -⟩ := H.grp w n m (lastColumnCongruence w n m) (by simp)
  have cl : IsClopen (lastColumnCongruence w n m) := ⟨hK ▸ K.isClosed_of_isOpen (hK ▸ a), a⟩
  refine ⟨(cl.preimage ((adelicAnalysis_aux_three_holds ℚ n).cont.2.2 w)).continuous_indicator hf.1, hf.2.mono fun g hg e => hg ?_⟩
  simp [truncateAt, e]

end Major
end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
