import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsGeometric.TorusHeights
open scoped Classical ENNReal NNReal Pointwise SimpleTraceFormula
open MeasureTheory Filter Matrix Topology Set NumberField
open SimpleTraceFormula (ElementCentralizer cp)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ ev reE coE abI adelicDet principalIdele₂ IdeleGroup₃ scA aI)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.DiagonalTorusHeights
variable {F : Type} [Field F] [NumberField F]
def rA (t : AdelicGL2₂ F) : ℝ := Real.log (ht (Pi.single 0 1) t) - Real.log (ht (Pi.single 1 1) t)
theorem continuous_rA : Continuous (rA (F := F)) :=
  ((CutoffInvariance.ht_cont _).log fun x => (hpos 0 x).ne').sub ((CutoffInvariance.ht_cont _).log fun x => (hpos 1 x).ne')
theorem rA_dA_mul [IsTotallyReal F] (x y : IdeleGroup₃ F) (z : AdelicGL2₂ F) : rA (dA x y * z) = lg x - lg y + rA z := by
  simp only [rA, ht0, ht1, lg]
  rw [Real.log_mul (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne' (hpos 0 z).ne', Real.log_mul (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne' (hpos 1 z).ne']
  ring
theorem rA_dA_eq_lg_sub [IsTotallyReal F] (x y : IdeleGroup₃ F) : rA (dA x y) = lg x - lg y := by
  have := rA_dA_mul x y 1
  rw [mul_one] at this
  rw [this]; simp [rA, ht_one]
theorem cut_eq_zero_or_one (T : ℝ) (x : AdelicGL2₂ F) : cut T x = 0 ∨ cut T x = 1 := by unfold cut; split_ifs <;> simp
theorem ideleNorm_det_pos (x : AdelicGL2₂ F) : 0 < abI (adelicDet x) := AutomorphicRepresentationsGL.ideleNorm_pos₂ _
theorem key [IsTotallyReal F] (T : ℝ) (x y : IdeleGroup₃ F) (z : AdelicGL2₂ F) :
    (∀ i : Fin 2, Real.exp (-T) * abI (adelicDet (dA x y * z)) ≤ ht (Pi.single i 1) (dA x y * z) ^ 2) ↔
    rA (dA x y) ∈ Icc (-T + lg (adelicDet z) - 2 * Real.log (ht (Pi.single 0 1) z))
      (T + 2 * Real.log (ht (Pi.single 1 1) z) - lg (adelicDet z)) := by
  rw [Fin.forall_fin_two, rA_dA_eq_lg_sub, ht0, ht1, AutomorphicRepresentationsGL.adelicDet_mul, detA_dA]
  have p0 := hpos 0 z
  have p1 := hpos 1 z
  have px := AutomorphicRepresentationsGL.ideleNorm_pos₂ x
  have py := AutomorphicRepresentationsGL.ideleNorm_pos₂ y
  have pd := AutomorphicRepresentationsGL.ideleNorm_pos₂ (adelicDet z)
  simp only [AutomorphicRepresentationsGL.ideleNorm_mul₃]
  have q := mul_pos (Real.exp_pos (-T)) (mul_pos (mul_pos px py) pd)
  rw [← Real.log_le_log_iff q (pow_pos (mul_pos px p0) 2), ← Real.log_le_log_iff q (pow_pos (mul_pos py p1) 2),
    Real.log_pow, Real.log_pow, Real.log_mul px.ne' p0.ne', Real.log_mul py.ne' p1.ne',
    Real.log_mul (Real.exp_pos _).ne' (mul_pos (mul_pos px py) pd).ne', Real.log_mul (mul_pos px py).ne' pd.ne',
    Real.log_mul px.ne' py.ne', Real.log_exp, mem_Icc]
  simp only [lg]
  push_cast
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
theorem mul_realPlaceInclusion_fst (x : AdelicGL2₂ F) (w : RP F) (h : GL (Fin 2) ℝ) : (x * AutomorphicRepresentationsGL.jR w h).1.1 = x.1.1 * Pi.mulSingle w h := rfl
theorem mul_realPlaceInclusion_snd (x : AdelicGL2₂ F) (w : RP F) (h : GL (Fin 2) ℝ) : (x * AutomorphicRepresentationsGL.jR w h).2 = x.2 := mul_one _
theorem cut (hS : SimpleTraceFormula.AdelicGroupProperties) (hA : SimpleTraceFormula.AdelicToriProperties) (h0 : CutoffBasicProperties) : SplitClassWeight := by
  intro F _ _ _ a b k Ω w₁ w₂ hab hΩ hw A
  have s := hS F 2
  have := s.lgA
  have memA := mem_A hab k
  have comm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := fun x hx y hy => by
    obtain ⟨x1, x2, rfl⟩ := (memA x).1 hx
    obtain ⟨y1, y2, rfl⟩ := (memA y).1 hy
    exact adelicDiagonal_mul_comm _ _ _ _
  refine ⟨isClosed_adelicCentralizer _, comm, proper_centralizer_latticeElement_diagonal hA hab k, fun ν hν => ⟨ex_fd s _ ν, fun E hE => ?_⟩⟩
  have := cnt s A
  have dp := dpos (F := F)
  obtain ⟨κ, hκ⟩ := push (A := A) (Γ := (ΓA F).subgroupOf A) (ν := ν) (fun x y => Subtype.ext (comm _ x.2 _ y.2)) hE
    (ρ := fun t => rA t.1) (continuous_rA.comp continuous_subtype_val)
    (fun t u => by
      obtain ⟨x, y, e⟩ := (memA t.1).1 t.2
      rw [Subgroup.coe_mul, e, rA_dA_mul, rA_dA_eq_lg_sub])
    (fun γ hγ => by
      obtain ⟨x, y, e⟩ := (memA γ.1).1 γ.2
      rw [Subgroup.mem_subgroupOf, e] at hγ
      obtain ⟨a', b', z, e'⟩ := exists_rational_of_adelicDiagonal_mem_lattice s w₁ hγ
      rw [e, e', rA_dA_eq_lg_sub, logIdeleNorm_mul, logIdeleNorm_mul, logIdeleNorm_rational, logIdeleNorm_rational, sub_self])
    (fun r => ⟨⟨dA (aI (r / AutomorphicRepresentationsGL.dK F)) 1, (memA _).2 ⟨_, _, rfl⟩⟩, by
      show rA _ = r
      rw [rA_dA_eq_lg_sub, logIdeleNorm_archimedeanExp, show lg (1 : IdeleGroup₃ F) = 0 by simp [lg, AutomorphicRepresentationsGL.ideleNorm_one₂], sub_zero, mul_div_cancel₀ _ dp.ne']⟩)
    (fun l u => by
      obtain ⟨Q, hQ, hc⟩ := cover (F := F) l u
      refine ⟨_, (isClosed_adelicCentralizer _).isClosedEmbedding_subtypeVal.isCompact_preimage hQ, fun t ht => ?_⟩
      obtain ⟨x, y, e⟩ := (memA t.1).1 t.2
      obtain ⟨x', y', h1, h2⟩ := hc x y (by rw [← rA_dA_eq_lg_sub, ← e]; exact ht)
      refine ⟨⟨dA x' y', (memA _).2 ⟨_, _, rfl⟩⟩, Subgroup.mem_subgroupOf.2 h1, ?_⟩
      show dA x' y' * t.1 ∈ Q
      rw [e]; exact h2)
  obtain ⟨B, hB⟩ := (hΩ.image (Lc_cont (F := F))).bddBelow
  filter_upwards [(h0 F).2.2 a b Ω hab hΩ, eventually_ge_atTop (-B)] with T hT hTB
  set W₁ : AdelicGL2₂ F → ℝ := fun y => κ * (2 * ell (y.1.1 w₂))
  set W₂ : AdelicGL2₂ F → ℝ := fun y => κ * (2 * T + 2 * LogHeightProduct y) - W₁ y
  have c1 : Continuous W₁ := continuous_const.mul (continuous_const.mul
    (ell_cont.comp ((continuous_apply w₂).comp (continuous_fst.comp continuous_fst))))
  have e2 : ∀ y, W₂ y = κ * (2 * T + 2 * (∑ w ∈ Finset.univ.erase w₂, ell (y.1.1 w) + FiniteLogHeightPart y.2)) := fun y => by
    simp only [W₂, W₁, Lc_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ w₂)]
    ring
  refine ⟨W₁, W₂, c1, (continuous_const.mul (continuous_const.add (continuous_const.mul Lc_cont))).sub c1,
    fun t htA x => ?_, fun x h => ⟨?_, ?_⟩, fun t htA y hy => ⟨?_, ?_⟩⟩
  · obtain ⟨x1, x2, rfl⟩ := (memA t).1 htA
    have : W₁ (dA x1 x2 * x) = W₁ x := by
      simp only [W₁]; rw [show (dA x1 x2 * x).1.1 w₂ = d2 (x1.1.1 w₂) (x2.1.1 w₂) * x.1.1 w₂ from rfl, ell_d2]
    exact ⟨this, by simp only [W₂, this, logHeightProduct_diagonal_mul]⟩
  · simp only [W₁, mul_realPlaceInclusion_fst, Pi.mul_apply, Pi.mulSingle_eq_of_ne hw.symm, mul_one]
  · rw [e2, e2, mul_realPlaceInclusion_snd]
    congr 4
    refine Finset.sum_congr rfl fun w hw' => ?_
    rw [mul_realPlaceInclusion_fst, Pi.mul_apply, Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hw'), mul_one]
  · have : B ≤ LogHeightProduct y := hB ⟨y, hy, rfl⟩
    have : W₁ y + W₂ y = κ * (2 * T + 2 * LogHeightProduct y) := by simp only [W₂]; ring
    rw [this]; exact mul_nonneg κ.2 (by linarith)
  · have hW : W₁ y + W₂ y = κ * ((T + 2 * Real.log (ht (Pi.single 1 1) y) - lg (adelicDet y) - rA t) -
        (-T + lg (adelicDet y) - 2 * Real.log (ht (Pi.single 0 1) y) - rA t)) := by
      simp only [W₂, LogHeightProduct]; ring
    rw [hW, ← hκ]
    have mS : MeasurableSet ((fun u : A => rA u.1) ⁻¹' Icc (-T + lg (adelicDet y) - 2 * Real.log (ht (Pi.single 0 1) y) - rA t)
        (T + 2 * Real.log (ht (Pi.single 1 1) y) - lg (adelicDet y) - rA t)) :=
      (continuous_rA.comp continuous_subtype_val).measurable measurableSet_Icc
    rw [← Measure.restrict_apply mS, ← lintegral_indicator_one mS]
    refine lintegral_congr fun u => ?_
    have hm : rA (u.1 * t) = rA u.1 + rA t := by
      obtain ⟨p1, p2, e⟩ := (memA u.1).1 u.2
      rw [e, rA_dA_mul, rA_dA_eq_lg_sub]
    obtain ⟨x1, x2, e⟩ := (memA (u.1 * t)).1 (mul_mem u.2 htA)
    have hc := hT (u.1 * t) ((mem_A hab 0 _).2 ⟨x1, x2, e⟩) y hy
    rw [e, key] at hc
    rw [← mul_assoc, e]
    rw [e] at hm
    simp only [Set.indicator, mem_preimage, Pi.one_apply, mem_Icc]
    split_ifs with h
    · rw [hc.2 ⟨by linarith [h.1], by linarith [h.2]⟩, ENNReal.ofReal_one]
    · rcases cut_eq_zero_or_one T (dA x1 x2 * y) with h' | h'
      · rw [h', ENNReal.ofReal_zero]
      · exact absurd (hc.1 h') fun h'' => h ⟨by linarith [h''.1], by linarith [h''.2]⟩
end QuaternionJacquetLanglands.DiagonalTorusHeights
