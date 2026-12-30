import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.RankOne
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.LaurentSeriesUniqueness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.GrunwaldWang
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (cu)


namespace TateLocalConstants
open MeasureTheory Polynomial GeneralLinearForms.Main.Top GeneralLinearForms.Link GeneralLinearForms.EpsilonFactors₂ GeneralLinearForms.EpsilonFactors₂.Loc GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.DeepCharacters ArtinMapAndLocalConstantLaws RankOneGammaFactors
open scoped ComplexConjugate
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {χ : (Ad K)ˣ →* ℂ} {ξ ξ' : (kv v)ˣ →ₜ* Circle} {c : (kv v)ˣ} {z : Circle}

def gauss (μ : Measure (kv v)) (ξ : (kv v)ˣ →ₜ* Circle) (ρ : ℝ) : ℂ := ∫ x in {x : kv v | ‖x‖ = ρ}, (if h : x = 0 then 0 else conj (ξ (Units.mk0 x h) : ℂ)) * psi (ev v x) ∂μ
def Unramified (ξ : (kv v)ˣ →ₜ* Circle) : Prop := ∀ x : (kv v)ˣ, ‖x.val‖ = 1 → ξ x = 1

theorem measurable (ρ : ℝ) : MeasurableSet {x : kv v | ‖x‖ = ρ} := (isClosed_eq continuous_norm continuous_const).measurableSet
theorem val_iff {x : kv v} {j : ℤ} : Valued.v x = WithZero.exp (-j) ↔ ‖x‖ = q v ^ (-j) := ((adelic_analysis_basis_statement K).nrm v x).2.1 j
theorem exists_norm (c : (kv v)ˣ) : ∃ j : ℤ, ‖c.val‖ = q v ^ (-j) := (LocalArtinMap₄.exists_zpow c).imp fun _ => LocalArtinMap₄.div_mem_units.1

theorem phase {r r' : ℝ} {a b : ℂ} (h : 0 < r) (h' : 0 < r') (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (e : r * a = r' * b) : a = b := by
  obtain rfl : r = r' := by simpa [ha, hb, abs_of_pos h, abs_of_pos h'] using congrArg norm e
  exact mul_left_cancel₀ (ofReal_ne_zero.2 h.ne') e

theorem gauss_mul (μ : Measure (kv v)) {a : ℂ} (h : ∀ x : (kv v)ˣ, ‖x.val‖ = ‖c.val‖ → (ξ' x : ℂ) = ξ x * a) : gauss μ ξ' ‖c.val‖ = conj a * gauss μ ξ ‖c.val‖ := by
  rw [gauss, gauss, ← integral_const_mul]
  refine setIntegral_congr_fun (measurable _) fun x m => ?_
  have x0 : x ≠ 0 := norm_ne_zero_iff.1 (m.trans_ne (norm_ne_zero_iff.2 c.ne_zero))
  simp only [x0, dite_false, h (Units.mk0 x x0) m, map_mul]
  ring

variable [AdeleTopologyProperties K]
theorem gauss_unramified (μ : Measure (kv v)) [μ.IsAddHaarMeasure] (u : Unramified ξ) {D} (hD : IsDif D) (h : ‖c.val‖ = ‖pv v D.val‖) :
    ∃ r > (0 : ℝ), gauss μ ξ ‖c.val‖ = r * conj (ξ c : ℂ) := by
  have := (s_GodementJacquet_St_lcF K v).1
  have c0 := norm_ne_zero_iff.2 c.ne_zero
  have e : {x : kv v | ‖x‖ = ‖c.val‖} = Metric.sphere 0 ‖c.val‖ := Set.ext fun _ => mem_sphere_zero_iff_norm.symm
  refine ⟨μ.real {x | ‖x‖ = ‖c.val‖}, e ▸ ENNReal.toReal_pos ((IsUltrametricDist.isOpen_sphere _ c0).measure_ne_zero μ ⟨c, by simp⟩) (isCompact_sphere _ _).measure_ne_top, ?_⟩
  rw [← real_smul, ← setIntegral_const]
  refine setIntegral_congr_fun (measurable _) fun x (m : _ = _) => ?_
  have x0 : x ≠ 0 := norm_ne_zero_iff.1 (m.trans_ne c0)
  have := u (Units.mk0 x x0 / c) (by simp [m, c0])
  rw [_root_.map_div, div_eq_one] at this
  simp only [x0, dite_false, this, (chr hD).one x (m.trans h).le, mul_one]

variable (hχ : IsChar χ) (e : ∀ x, cu χ v x = ξ x) (h : IsCuspForm fun g : G K 1 => χ (GeneralLinearGroup.det g))
include hχ e

omit e [AdeleTopologyProperties K] in
theorem sat_ae : ∀ᶠ u in cofinite, ∃ z, Sat u (fun g : G K 1 => χ (GeneralLinearGroup.det g)) {z} ∧ IsUnramifiedWithValueAt χ u z :=
  (eventually_exists_chAt hχ).mono fun u ⟨z, a, _⟩ => ⟨z, (ideleClassCharacterIsCuspForm_holds K χ hχ).2 u z a, a⟩
omit e [AdeleTopologyProperties K] in
theorem eigen : Eigen ⟨1, one_pos, _, h⟩ := (sat_ae hχ).mono fun _ ⟨_, a, _⟩ => ⟨_, a⟩

theorem gauss_ramified [Footing] (μ : Measure (kv v)) [μ.IsAddHaarMeasure] (u : ¬ Unramified ξ) :
    ∃ (j : ℤ) (r : ℝ), 0 < r ∧ ∀ i, gauss μ ξ (q v ^ (-i)) = if i = j then r * (epsilonExponentAndRootNumber v ⟨1, one_pos, _, h⟩).2 else 0 := by
  have hf := eigen hχ h
  have sat := hf.mono fun u ⟨a, s⟩ => (⟨a, s, Proofs₂.ConjugateCuspForms.sat_conj u _ a s⟩ : ∃ a, Sat u _ a ∧ Sat u _ (a.map fun z => conj z))
  obtain ⟨c, P, Q, -, -, -, hG, hR, -⟩ := s_SelbergMembership_St_loc K v μ ⟨1, one_pos, _, Proofs₂.ConjugateCuspForms.cusp_conj _ h⟩ (sat.mono fun _ ⟨_, _, s⟩ => ⟨_, s⟩)
  obtain ⟨d, hd, -⟩ := dif (K := K)
  obtain ⟨r, r0, hr⟩ := gam_bar hf rfl v hd μ c P Q hG hR
  rw [(api K).congr _ (system χ) ((sat_ae hχ).mono fun u ⟨z, s, m⟩ => by rw [FunctorialLifts₂.sat_eq (g := ⟨1, one_pos, _, h⟩) s, system_eq m]), lr_system hχ,
    ite_eq_right fun ⟨z, m⟩ => u fun x n => Circle.ext (by simpa [← e, cu] using m x 0 (val_iff.2 (by simpa using n)))] at hr
  generalize (-_ - _ : ℤ) = j at hr
  generalize (epsilonExponentAndRootNumber v _).2 = w at hr ⊢
  have g i : gauss μ ξ (q v ^ (-i)) = c i := by
    obtain ⟨R, a, b⟩ := ((hG.2 _ (s_IwahoriForms_St_clB K _ _ _ _ h _ _ sat (cl_char hχ (sat_ae hχ)))).and (eventually_ge_atTop (q v ^ (-i)))).exists
    have := (local_integral_rank_one_eq (χ := (starRingEnd ℂ).toMonoidHom.comp χ) μ _ 1).symm.trans (a i 1)
    simp only [map_one, mul_one] at this
    rw [← this, gauss, ← integral_indicator (measurable _)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases m : ‖x‖ = q v ^ (-i)
    · simp [restrictToDetValuation, TruncatedTraceCharacter₂, val_iff, m, trace_fin_one, ← e, cu, b, -_root_.zpow_neg]
    · simp [restrictToDetValuation, val_iff, m, -_root_.zpow_neg]
  obtain ⟨τ, hτ⟩ := Loc.far v hR.1
  obtain ⟨σ, hσ⟩ := hR.2
  have k := SeriesExpansions.unique (v := v) (c := fun i => q v ^ i * c i) (c' := fun i => if i = j then r * w else 0) (max σ τ + 1) fun s hs => ⟨r * w * qs v s ^ j, by
    have m := max_lt_iff.1 ((lt_add_one _).trans_eq hs.symm)
    have := (hσ s m.1).div_const (Q.eval (qs v s))
    have p := hr _ (residueCpow_ne_zero (v := v) s)
    simp only [eulerFactorPolynomial, eul', Multiset.map_zero, Multiset.prod_zero, map_one, mul_one] at p
    simp only [p, mul_div_cancel_left₀ _ (hτ s m.2), mul_div_cancel_right₀ _ (hτ s m.2)] at this
    convert this using 2 with i
    rw [mul_right_comm, residueCpow_eq_exp, qe, ← exp_log (q0 v), ← ofReal_log (one_pos.trans (q1 v)).le, ← exp_int_mul, ← exp_int_mul, ← exp_add]
    congr 2; push_cast; ring, by
    convert hasSum_ite_eq j (r * w * qs v s ^ j) using 2 with i
    split_ifs with a <;> simp [a]⟩
  refine ⟨j, r / q v ^ j, div_pos r0 (zpow_pos (one_pos.trans (q1 v)) j), fun i => ?_⟩
  have := zpow_ne_zero i (q0 v)
  rw [g, ← mul_right_inj' this, congrFun k i]
  split_ifs with a
  · subst a; push_cast; field_simp
  · simp

theorem isTate_iff [Footing] : IsTate ξ z ↔ (z : ℂ) = (epsilonExponentAndRootNumber v ⟨1, one_pos, _, h⟩).2 := by
  have w1 := (solves (eigen hχ h) rfl v).2.1
  obtain ⟨μ, hμ⟩ := (s_GodementJacquet_St_lcF K v).2.1
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one K
  by_cases u : Unramified ξ
  · obtain ⟨d, hd, -⟩ := dif (K := K)
    have m : IsUnramifiedWithValueAt χ v (ξ (LocalArtinMap₄.unif v)) := fun x j n => by
      have := u _ (LocalArtinMap₄.div_mem_units.2 (val_iff.1 n))
      rw [_root_.map_div, div_eq_one, map_zpow] at this
      exact (e x).trans (by rw [this, Circle.coe_zpow])
    have k (c : (kv v)ˣ) D (hD : IsDif D) (n : ‖c.val‖ = ‖pv v D.val‖) : conj (ξ c : ℂ) = (epsilonExponentAndRootNumber v ⟨1, one_pos, _, h⟩).2 := by
      rw [unramified (eigen hχ h) rfl ((ideleClassCharacterIsCuspForm_holds K χ hχ).2 v _ m) hd, ← e, cu, m c (-d v) (val_iff.2 (by simp [n, hd D hD])), ← Circle.coe_zpow, ← Circle.coe_inv_eq_conj]
      simp
    refine ⟨fun ⟨μ, D, c, _, hD, n, r, r0, a⟩ => ?_, fun a => ⟨μ, D, Units.map (pv v : Ad K →* kv v) D, hμ, hD, fun _ => rfl, ?_⟩⟩
    · obtain ⟨r', r1, b⟩ := gauss_unramified μ u hD (n u)
      exact phase r0 r1 z.norm_coe w1 (k c D hD (n u) ▸ a.symm.trans b)
    · exact a ▸ k (Units.map (pv v : Ad K →* kv v) D) D hD rfl ▸ gauss_unramified μ u hD rfl
  · refine ⟨fun ⟨μ, D, c, _, hD, _, r, r0, a⟩ => ?_, fun a => ?_⟩ <;> obtain ⟨j, r', r1, b⟩ := gauss_ramified hχ e h μ u
    · obtain ⟨i, n⟩ := exists_norm c
      replace b := (n ▸ a).symm.trans (b i)
      split_ifs at b
      · exact phase r0 r1 z.norm_coe w1 b
      · simp [r0.ne'] at b
    · exact ⟨μ, D, LocalArtinMap₄.unif v ^ j, hμ, hD, fun n => (u n).elim, r', r1, by rw [LocalArtinMap₄.norm_unif, a]; exact (b j).trans (ite_eq_left rfl)⟩

omit hχ e in
theorem existsUnique [Footing] (ξ : (kv v)ˣ →ₜ* Circle) : ∃! z, IsTate ξ z := by
  obtain ⟨χ, c, e⟩ := ((s_grunwald K).2 v ξ).1
  have h := (ideleClassCharacterIsCuspForm_holds K χ c).1
  exact ⟨⟨_, mem_sphere_zero_iff_norm.2 (solves (eigen c h) rfl v).2.1⟩, (isTate_iff c e h).2 rfl, fun z t => Circle.ext ((isTate_iff c e h).1 t)⟩

end TateLocalConstants
open TateLocalConstants GeneralLinearForms.EpsilonFactors₂.Loc

theorem s_tate [Footing] (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] : St_tate K := fun v ξ => ⟨existsUnique ξ, fun z t => by
  obtain ⟨μ, D, c, hμ, hD, n, r, r0, a⟩ := id t
  obtain ⟨i, hi⟩ := exists_norm c
  refine ⟨fun e => ?_, fun χ h c e => (isTate_iff c e h).1 t, -i, fun y ξ' z' e t' => ?_⟩
  · have u : Unramified ξ := fun _ _ => e ▸ rfl
    obtain ⟨r', r1, b⟩ := gauss_unramified μ u hD (n u)
    exact Circle.ext (by simpa [e] using phase r0 r1 z.norm_coe (by simp) (a.symm.trans b))
  · have k : starRingEnd ℂ ((‖c.val‖ : ℂ) ^ (y * I)) = qs v (y * I) ^ (-i) := by
      rw [hi, ← neg_neg (y * I), cpow_neg_eq_residueCpow_zpow, map_zpow₀, ← residueCpow_conj]; simp
    have n1 : ‖qs v (y * I) ^ (-i) * z‖ = 1 := by simp [residueCpow_eq_exp, norm_exp]
    refine congrArg _ ((existsUnique ξ').unique t' (y₂ := ⟨_, mem_sphere_zero_iff_norm.2 n1⟩) ⟨μ, D, c, hμ, hD, fun u => n fun x m => Circle.ext (by simpa [m, u x m] using (e x).symm), r, r0, ?_⟩)
    exact (gauss_mul μ fun x m => m ▸ e x).trans (by rw [k, gauss, a]; exact mul_left_comm ..)⟩

end GeneralLinearForms.Deligne
