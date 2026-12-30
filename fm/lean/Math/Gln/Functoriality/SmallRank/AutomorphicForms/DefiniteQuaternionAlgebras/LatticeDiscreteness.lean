import Gln.Functoriality.SmallRank.Statements.JacquetLanglands.Correspondence
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Gln.Functoriality.SmallRank.Adeles.DivisionAlgebra.LocalAlgebras
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
import Gln.Functoriality.SmallRank.Lattices.FundamentalDomains.ShortVectorsLatticeDual
open scoped NumberField Quaternion Classical Topology Pointwise
open NumberField Matrix Filter MeasureTheory
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP FiniteAdeles₄ reE abI adelicDet principalIdele₂ IdeleGroup₃)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.Lat
variable {F : Type} [Field F] [NumberField F]
instance t2M : T2Space (Multiplicative (RP F → ℝ)) := inferInstanceAs (T2Space (RP F → ℝ))
instance scM : SecondCountableTopology (Multiplicative (RP F → ℝ)) :=
  inferInstanceAs (SecondCountableTopology (RP F → ℝ))
instance tgG : IsTopologicalGroup (FiniteAdelicGL2 F) := (SimpleTraceFormula.soft F 2).lgF.toIsTopologicalGroup
instance lcG : LocallyCompactSpace (FiniteAdelicGL2 F) := (SimpleTraceFormula.soft F 2).lgF.toLocallyCompactSpace
instance t2G : T2Space (FiniteAdelicGL2 F) := (SimpleTraceFormula.soft F 2).lgF.toT2Space
instance scG : SecondCountableTopology (FiniteAdelicGL2 F) := (SimpleTraceFormula.soft F 2).lgF.toSecondCountableTopology
theorem locallyCompactGroup_quaternion_adelic : SimpleTraceFormula.LG (RealCenterTimesFiniteGL2 F) := { toBorelSpace := ⟨rfl⟩ }
def nf (g : FiniteAdelicGL2 F) : ℝ := Real.log (abI (adelicDet (((1, 1), g) : GA F (Fin 2))))
theorem nf_cont : Continuous (nf (F := F)) :=
  (AutomorphicRepresentationsGL.abDet_cont.comp (continuous_const.prodMk continuous_id)).log fun _ => (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne'
theorem nf_mul (a b : FiniteAdelicGL2 F) : nf (a * b) = nf a + nf b := by
  have e : (((1, 1), a * b) : GA F (Fin 2)) = ((1, 1), a) * ((1, 1), b) := by simp
  rw [nf, e, AutomorphicRepresentationsGL.adelicDet_mul, AutomorphicRepresentationsGL.ideleNorm_mul₃, Real.log_mul (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne' (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne']; rfl
def nH (x : RealCenterTimesFiniteGL2 F) : ℝ := ∑ w, x.1.toAdd w + nf x.2
theorem continuous_logNorm : Continuous (nH (F := F)) :=
  (continuous_finsetSum _ fun w _ => (continuous_apply w).comp (continuous_toAdd.comp continuous_fst)).add
    (nf_cont.comp continuous_snd)
theorem logNorm_mul₂ (a b : RealCenterTimesFiniteGL2 F) : nH (a * b) = nH a + nH b := by
  simp only [nH, Prod.fst_mul, Prod.snd_mul, nf_mul, toAdd_mul, Pi.add_apply, Finset.sum_add_distrib]
  ring
theorem nf_one : nf (1 : FiniteAdelicGL2 F) = 0 := by
  have := nf_mul (1 : FiniteAdelicGL2 F) 1
  rw [mul_one] at this; linarith
theorem centralGenerator_zpow (c : ℝ) (k : ℤ) : aD F c ^ k = (Multiplicative.ofAdd fun _ => 2 * c * k, 1) := by
  refine Prod.ext ?_ ?_
  · show MonoidHom.fst _ _ (aD F c ^ k) = _
    rw [map_zpow]
    show (Multiplicative.ofAdd fun _ => 2 * c) ^ k = _
    rw [← ofAdd_zsmul]
    congr 1; ext w; simp; ring
  · show MonoidHom.snd _ _ (aD F c ^ k) = _
    rw [map_zpow]; exact one_zpow k
theorem centralGenerator_mul_comm (c : ℝ) (g : RealCenterTimesFiniteGL2 F) : aD F c * g = g * aD F c :=
  Prod.ext (mul_comm _ _) (by simp [aD])
theorem centralGenerator_zpow_mul_comm (c : ℝ) (k : ℤ) (g : RealCenterTimesFiniteGL2 F) : aD F c ^ k * g = g * aD F c ^ k :=
  ((show Commute (aD F c) g from centralGenerator_mul_comm c g).zpow_left k).eq
instance zpN (c : ℝ) : (Subgroup.zpowers (aD F c)).Normal := ⟨fun n hn g => by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
  rw [← centralGenerator_zpow_mul_comm c k g, mul_inv_cancel_right]
  exact hn⟩
variable (Q : Quat F)
theorem mem_Gam (c : ℝ) (g : RealCenterTimesFiniteGL2 F) : g ∈ Q.Gam c ↔ ∃ (d : Q.Dˣ) (k : ℤ), g = Q.rat d * aD F c ^ k := by
  rw [← SetLike.mem_coe, Quat.Gam, Subgroup.mul_normal]
  constructor
  · rintro ⟨_, ⟨d, rfl⟩, _, h, rfl⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 h
    exact ⟨d, k, rfl⟩
  · rintro ⟨d, k, rfl⟩
    exact ⟨_, ⟨d, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
theorem rat_snd (d : Q.Dˣ) : (Q.rat d).2 = Q.u d := rfl
theorem rat_fst (d : Q.Dˣ) (w : RP F) :
    (Q.rat d).1.toAdd w = Real.log (Quaternion.normSq (Q.φ w d.val)) := rfl
end QuaternionJacquetLanglands.Lat
namespace QuaternionJacquetLanglands
open QuaternionJacquetLanglands.Lat
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] (Q : Quat F)
theorem reducedNorm_properties (hA : Alg) : (∀ d, (Q.ι d).det = algebraMap F _ (Q.reducedNorm₂ d)) ∧
    (∀ d w, reE w (Q.reducedNorm₂ d) = Quaternion.normSq (Q.φ w d)) ∧ (∀ a b, Q.reducedNorm₂ (a * b) = Q.reducedNorm₂ a * Q.reducedNorm₂ b) ∧
    ∀ a : F, Q.reducedNorm₂ (algebraMap F _ a) = a ^ 2 := by
  obtain ⟨-, h1, h2, h3, -⟩ := hA F Q
  exact ⟨fun d => (h1 d).2.1, fun d w => ((h1 d).2.2.2.2.1 w).1, fun a b => (h2 a b).1, fun a => (h3 a).2⟩
theorem reducedNorm_val_ne_zero (hA : Alg) (d : Q.Dˣ) : Q.reducedNorm₂ d.val ≠ 0 := fun h => by
  obtain ⟨-, -, h2, h3⟩ := reducedNorm_properties Q hA
  have := h2 d.val (d⁻¹).val
  rw [Units.mul_inv, h, zero_mul, ← map_one (algebraMap F Q.D), h3] at this
  simp at this
def qn (hA : Alg) (d : Q.Dˣ) : Fˣ := Units.mk0 _ (reducedNorm_val_ne_zero Q hA d)
theorem reducedNorm_pos (hA : Alg) (d : Q.Dˣ) (w : RP F) : 0 < reE w (Q.reducedNorm₂ d.val) := by
  rw [(reducedNorm_properties Q hA).2.1]
  exact lt_of_le_of_ne (Quaternion.normSq_nonneg) (Ne.symm (by simp))
theorem nH_rat_eq_zero (hA : Alg) (d : Q.Dˣ) : nH (Q.rat d) = 0 := by
  obtain ⟨h0, h1, -, -⟩ := reducedNorm_properties Q hA
  have e := AutomorphicRepresentationsGL.ideleNorm_principal_eq_one (qn Q hA d)
  rw [AutomorphicRepresentationsGL.ideleNorm_eq_prod] at e
  have a1 : ∏ w : AutomorphicRepresentationsGL.CP F, ‖(((principalIdele₂ F (qn Q hA d)).1.2 w : ℂˣ) : ℂ)‖ ^ 2 = 1 := by
    have : IsEmpty (AutomorphicRepresentationsGL.CP F) := ⟨fun w => by
      have := IsTotallyReal.isReal w.1
      exact (InfinitePlace.not_isReal_iff_isComplex.2 w.2) this⟩
    simp
  have a2 : ∏ w : RP F, |(((principalIdele₂ F (qn Q hA d)).1.1 w : ℝˣ) : ℝ)| = ∏ w : RP F, reE w (Q.reducedNorm₂ d.val) :=
    Finset.prod_congr rfl fun w _ => abs_of_pos (reducedNorm_pos Q hA d w)
  have a3 : nf (Q.u d) = Real.log (AutomorphicRepresentationsGL.abF (principalIdele₂ F (qn Q hA d)).2) := by
    have : GeneralLinearGroup.det (Q.u d) = (principalIdele₂ F (qn Q hA d)).2 := Units.ext (h0 d.val)
    simp [nf, adelicDet, AutomorphicRepresentationsGL.ideleNorm_eq_prod, this]
  rw [a1, a2, mul_one] at e
  have pf := fun w (_ : w ∈ (Finset.univ : Finset (RP F))) => (reducedNorm_pos Q hA d w).ne'
  have l := congrArg Real.log e
  rw [Real.log_mul (Finset.prod_ne_zero_iff.2 pf) (AutomorphicRepresentationsGL.finiteIdeleNorm_pos₂ _).ne', Real.log_prod pf, Real.log_one] at l
  rw [nH, rat_snd, a3, ← l]
  congr 1
  exact Finset.sum_congr rfl fun w _ => by rw [rat_fst, h1]
theorem card_pos : 0 < (Fintype.card (RP F) : ℝ) := by
  have : Nonempty (RP F) := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    exact ⟨⟨w, IsTotallyReal.isReal w⟩⟩
  exact_mod_cast Fintype.card_pos
theorem nH_rat_mul_aD_zpow (hA : Alg) (d : Q.Dˣ) (c : ℝ) (k : ℤ) :
    nH (Q.rat d * aD F c ^ k) = 2 * c * k * Fintype.card (RP F) := by
  rw [logNorm_mul₂, nH_rat_eq_zero Q hA, centralGenerator_zpow]
  simp [nH, nf_one]; ring
theorem fin_inter (hA : Alg) (hC : Cls) {c : ℝ} (hc : 0 < c) {A : Set (RealCenterTimesFiniteGL2 F)} (hAc : IsCompact A) :
    (A ∩ Q.Gam c : Set (RealCenterTimesFiniteGL2 F)).Finite := by
  obtain ⟨B, hB⟩ := hAc.exists_bound_of_continuousOn (f := nH) continuous_logNorm.continuousOn
  obtain ⟨R, hR⟩ := hAc.exists_bound_of_continuousOn (f := fun x : RealCenterTimesFiniteGL2 F => x.1.toAdd)
    (continuous_toAdd.comp continuous_fst).continuousOn
  have n0 := card_pos (F := F)
  set n := (Fintype.card (RP F) : ℝ)
  set T : ℝ := B / (2 * c * n)
  obtain ⟨-, hC2, -⟩ := hC F Q
  have f1 := hC2 _ (R + 2 * c * T |> Real.exp) (hAc.image continuous_snd)
  have f2 : {k : ℤ | |(k : ℝ)| ≤ T}.Finite := by
    refine (Set.finite_Icc (-⌈T⌉) ⌈T⌉).subset fun k hk => ?_
    have hk' : |(k : ℝ)| ≤ T := hk
    have h1 := (abs_le.1 hk').1
    have h2 := (abs_le.1 hk').2
    have h3 := Int.le_ceil T
    constructor
    · have : (-⌈T⌉ : ℤ) ≤ k := by
        have : ((-⌈T⌉ : ℤ) : ℝ) ≤ k := by push_cast; linarith
        exact_mod_cast this
      exact this
    · have : ((k : ℤ) : ℝ) ≤ ⌈T⌉ := by linarith
      exact_mod_cast this
  refine ((f1.prod f2).image fun p => Q.rat p.1 * aD F c ^ p.2).subset ?_
  rintro g ⟨hg, hg'⟩
  obtain ⟨d, k, rfl⟩ := (mem_Gam Q c g).1 hg'
  have k1 : |(k : ℝ)| ≤ T := by
    have := hB _ hg
    rw [nH_rat_mul_aD_zpow Q hA, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos n0, abs_of_pos hc] at this
    rw [le_div_iff₀ (by positivity)]
    simp only [Nat.abs_ofNat] at this
    nlinarith
  refine ⟨(d, k), ⟨⟨?_, fun w => ?_⟩, k1⟩, rfl⟩
  · exact ⟨_, hg, by simp [centralGenerator_zpow, rat_snd]⟩
  · have b1 := (norm_le_pi_norm _ w).trans (hR _ hg)
    have e : (Q.rat d * aD F c ^ k).1.toAdd w = Real.log (reE w (Q.reducedNorm₂ d.val)) + 2 * c * k := by
      rw [centralGenerator_zpow, (reducedNorm_properties Q hA).2.1]
      rfl
    rw [e, Real.norm_eq_abs] at b1
    have b2 := (abs_le.1 b1).2
    have b3 : 2 * c * -(k : ℝ) ≤ 2 * c * T := by
      have := (abs_le.1 k1).1
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [← Real.exp_log (reducedNorm_pos Q hA d w)]
    exact Real.exp_le_exp.2 (by linarith)
end QuaternionJacquetLanglands
