import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InducedModel.RankOneCharacters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedModelRankOne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.MirabolicExpansion GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.EisensteinSums GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.TwistAdmissibility (scalar_GL1_val scalar_GL1_inv_apply scalar_det_GL1 det_scalar_GL1 near_local_scalar_GL1 norm_det_of_mem_integralGL1 unr th_cont th_mul lev det_rat)
open GeneralLinearForms.Proofs₂.BandIdentityComparison (logDet_mul_eq_add₂ logDet_continuous logDet_localEmbed_eq_log_norm_det logDet_rational)

variable {k : Type} [Field k] [NumberField k]

section pure
variable {R : Type} [CommRing R]
theorem unipotent_rank_one_eq_one (y : GL (Fin 1) R) (h : Uni y) : y = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [h a b (by rw [Subsingleton.elim a b]), Units.val_one, Matrix.one_apply]
theorem uni_one : Uni (1 : GL (Fin 1) R) := fun a b _ => by rw [Units.val_one, Matrix.one_apply]
theorem diagonal_rank_one_eq_scalarBlock (t : Fin 1 → Rˣ) : dg t = blockScalarDiagonal 1 (t 0) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [scalar_GL1_val, Subsingleton.elim a 0, Subsingleton.elim b 0]
  show (Matrix.diagonal fun i => ((t i : Rˣ) : R)) 0 0 = _
  rw [Matrix.diagonal_apply_eq]
theorem wl1 : (wl 1 : GL (Fin 1) R) = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  show (1 : Matrix (Fin 1) (Fin 1) R) (Fin.revPerm a) b = (1 : Matrix (Fin 1) (Fin 1) R) a b
  rw [Subsingleton.elim (Fin.revPerm a) a]
end pure

variable {v : Pl k}

def RankOneLocalFunction (v : Pl k) (θ : (Ad k)ˣ →* ℂ) (z : ℝ) (x : GL (Fin 1) (v.adicCompletion k)) : ℂ := RankOneTwistedCharacter θ z (finitePlaceEmbedding v x)

theorem rankOneLocalFunction_mul (hl : AllIdeleLogNormProperties) (θ : (Ad k)ˣ →* ℂ) (z : ℝ) (x y : GL (Fin 1) (v.adicCompletion k)) : RankOneLocalFunction v θ z (x * y) = RankOneLocalFunction v θ z x * RankOneLocalFunction v θ z y := by
  unfold RankOneLocalFunction; rw [map_mul, rankOneCharacter_mul hl]

theorem rankOneLocalFunction_one (hl : AllIdeleLogNormProperties) (θ : (Ad k)ˣ →* ℂ) (z : ℝ) : RankOneLocalFunction v θ z 1 = 1 := by
  unfold RankOneLocalFunction; rw [map_one, rankOneCharacter_one hl]

theorem character_eq_rankOneLocalFunction (hc : St_cmp) (hl : AllIdeleLogNormProperties) (hq : NumberFieldPlaces.St_q1) (θ : (Ad k)ˣ →* ℂ) (ξ : ℕ → (v.adicCompletion k)ˣ →* ℂ) (hξ : ∀ t, ξ 0 t = cu θ v t) (z : ℝ) (t : (v.adicCompletion k)ˣ) :
    chX v ξ [(((q v) ^ (-z) : ℝ) : ℂ)] 0 t = RankOneLocalFunction v θ z (blockScalarDiagonal 1 t) := by
  have q1 : 1 < q v := by linarith [(hq k).1 v]
  have q0 : 0 < q v := by linarith
  have lq : Real.log (q v) ≠ 0 := (Real.log_pos q1).ne'
  unfold RankOneLocalFunction chX IwahoriForms.chU
  rw [Ph_jFin_eq_cu_det_mul_exp hc hl, det_scalar_GL1, hξ]
  congr 1
  show (((q v) ^ (-z) : ℝ) : ℂ) ^ ((-Real.log ‖t.val‖ / Real.log (q v) : ℝ) : ℂ) = _
  rw [← Complex.ofReal_cpow (Real.rpow_nonneg q0.le _), ← Real.rpow_mul q0.le, Real.rpow_def_of_pos q0]
  congr 2
  field_simp

theorem rankOneLocalFunction_mem_induced (hc : St_cmp) (hl : AllIdeleLogNormProperties) (hq : NumberFieldPlaces.St_q1) (θ : (Ad k)ˣ →* ℂ) (ξ : ℕ → (v.adicCompletion k)ˣ →* ℂ) (hξ : ∀ t, ξ 0 t = cu θ v t) (z : ℝ) :
    Ind (chX v ξ [(((q v) ^ (-z) : ℝ) : ℂ)]) (RankOneLocalFunction v θ z) := by
  intro y t g hy
  rw [unipotent_rank_one_eq_one y hy, one_mul, rankOneLocalFunction_mul hl, diagonal_rank_one_eq_scalarBlock, Fin.prod_univ_one]
  congr 1
  show _ = chX v ξ [(((q v) ^ (-z) : ℝ) : ℂ)] 0 (t 0) * _
  rw [character_eq_rankOneLocalFunction hc hl hq θ ξ hξ]
  simp

theorem Lj_Fl_of_Lev_Ph (hc : St_cmp) (θ : (Ad k)ˣ →* ℂ) (z : ℝ) (M : (Ad k)ˣ) (hL : Lev Set.univ M (RankOneTwistedCharacter θ z)) : HasLevelAlong v (MonoidHom.id _) (pv v M.val) (RankOneLocalFunction v θ z) := by
  intro κ hκ g
  show RankOneTwistedCharacter θ z (finitePlaceEmbedding v (g * κ)) = RankOneTwistedCharacter θ z (finitePlaceEmbedding v g)
  rw [map_mul]
  refine hL _ _ ?_
  have h2 : ‖(GeneralLinearGroup.det κ).val - 1‖ ≤ ‖pv v M.val‖ := by
    have := hκ.2 0 0
    rw [Matrix.sub_apply, Matrix.one_apply_eq] at this
    have e : κ.val 0 0 = (GeneralLinearGroup.det κ).val := by
      conv_lhs => rw [← scalar_det_GL1 κ, scalar_GL1_val]
    rwa [e] at this
  have := near_local_scalar_GL1 (hc k 1) Set.univ v (Set.mem_univ _) le_rfl M (norm_det_of_mem_integralGL1 (hc k 1) hκ.1) h2
  rwa [scalar_det_GL1] at this

theorem aJ_Ph_eq_zero_of_act_Fl_eq_zero (hl : AllIdeleLogNormProperties) (θ : (Ad k)ˣ →* ℂ) (z : ℝ) (m : GL (Fin 1) (v.adicCompletion k) →₀ ℂ) (h : act m (RankOneLocalFunction v θ z) = 0) : aJ v m (RankOneTwistedCharacter θ z) = 0 := by
  have s : (m.sum fun y c => c * RankOneLocalFunction v θ z y) = 0 := by
    have := congrFun h 1
    unfold WhittakerRays.act at this
    simpa only [one_mul, Pi.zero_apply] using this
  funext g
  unfold aJ WhittakerRays.act
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  have : ∀ (y : GL (Fin 1) (v.adicCompletion k)) (c : ℂ), c * RankOneTwistedCharacter θ z (g * finitePlaceEmbedding v y) = RankOneTwistedCharacter θ z g * (c * RankOneLocalFunction v θ z y) := fun y c => by
    rw [rankOneCharacter_mul hl]; unfold RankOneLocalFunction; ring
  simp only [this]
  rw [← Finsupp.mul_sum, s, mul_zero]; rfl

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.AllIdeleLogNormProperties → GodementJacquet.St_ht2 → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → RankOneOpenCellModel := by
  intro hb hl ht hc hq _ _ _ _ _ _ _ k _ _ _ v c S θ e ξ z _ hT
  obtain ⟨hθ, hun, hξ⟩ := hT 0
  have A := aa hb hc hl ht hq c S hθ e hun z
  have I := rankOneLocalFunction_mem_induced hc hl hq (θ 0) ξ hξ z
  obtain ⟨M, _, hL⟩ := A.lev
  refine ⟨RankOneTwistedCharacter (θ 0) z, RankOneLocalFunction v (θ 0) z, ⊥, A, ⟨I, ⟨pv v M.val, (M.isUnit.map (pv v)).ne_zero, Lj_Fl_of_Lev_Ph hc _ z M hL⟩, aJ_Ph_eq_zero_of_act_Fl_eq_zero hl _ z⟩, ⟨I, ⟨fun y hy => ?_, ?_, 1, one_ne_zero, fun y hy _ => ?_⟩, fun y hy => ?_, fun g _ => ?_⟩, fun y hy => ?_⟩
  · rw [Subgroup.mem_bot.1 hy]; exact uni_one
  · rw [Subgroup.coe_bot]; exact isCompact_singleton
  · exact Subgroup.mem_bot.2 (unipotent_rank_one_eq_one y hy)
  · rw [Subgroup.mem_bot.1 hy, wl1, mul_one, rankOneLocalFunction_one hl]
  · exact ⟨1, fun _ => GeneralLinearGroup.det g, 1, one_mem _, uni_one, by rw [one_mul, wl1, mul_one, mul_one, diagonal_rank_one_eq_scalarBlock, scalar_det_GL1]⟩
  · rw [Subgroup.mem_bot.1 hy]; exact one_mem _

end GeneralLinearForms.Proofs₂.InducedModelRankOne
