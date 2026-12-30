import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.DeepTwistLocalConstants
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel.Deep
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.EpsilonFactors₂ GeneralLinearForms.EpsilonFactors₂.DeepTwists GeneralLinearForms.EpsilonFactors₂.Loc GeneralLinearForms.Soluble
open GeneralLinearForms.Proofs₂.DeepTwistGaussSums (det_exp det_near psi_ev idele_component_ne_zero_twist)
open GeneralLinearForms.Proofs₂.IwahoriTwistedForm (det_finiteEmbedding_eq_det_finiteEmbedding_det)
open GeneralLinearForms.GammaMultiplicativity (cu)
open GeneralLinearForms.Steinberg.HeckeEigenfunctionLastRow (ps ps_dual)
open GeneralLinearForms.SelbergMembership (ig)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsEntireFiniteOrderInStrips)

theorem dif_one {D : (Ad ℚ)ˣ} (hD : IsDif D) (v : Pl ℚ) : ‖pv v D.val‖ = 1 := by
  have Bs := adelic_analysis_basis_statement ℚ
  have Ps := adelic_analysis_additive_character ℚ
  have le := Proofs₂.AdelicFourierDifferent.key Bs (adelic_analysis_strong_approximation ℚ).1 ⟨Ps.1, Ps.2.2.2⟩ (a := 1) (fun ξ h => by
      obtain ⟨n, hn⟩ := h 1
      exact ⟨n, by simpa [Algebra.trace_self] using hn.symm⟩) v (pv v D.val)
    fun x hx => Proofs₂.RoundPart2.psi_ev Bs hD v _ (by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hx)
  have e : ‖pv v D.val‖ * ‖pv v (D⁻¹).val‖ = 1 := by rw [← norm_mul, ← map_mul, D.mul_inv, map_one, norm_one]
  have := hD.2.1 v
  simp only [map_one, one_mul] at le
  nlinarith [norm_nonneg (pv v D.val), norm_nonneg (pv v (D⁻¹).val)]
theorem chr (v : Pl ℚ) : LocalZetaFunction.Chr (fun x => psi (ev v x)) 1 :=
  ⟨one_pos, (ps v).map_add_eq_mul, psi_ev adelic_analysis_basis_statement adelic_analysis_additive_character v, fun x hx => by
    by_contra! c
    exact hx.not_ge ((ps_dual ⟨one_ne_zero, fun D hD u _ => by simp [dif_one hD]⟩ x).1 fun u hu => by rw [mul_comm]; exact c u hu)⟩

variable [AdeleTopologyProperties ℚ]
theorem member [Footing] {f : Form ℚ} (hf : Eigen f) {v : Pl ℚ} {t : v.adicCompletion ℚ} {b : (v.adicCompletion ℚ)ˣ} {φ} (cl : InCuspidalClass f φ) (h₀ : HasLevelAlong v (finitePlaceEmbedding v) t φ) {θ η : (Ad ℚ)ˣ →* ℂ} (h : IsChar θ)
    (dc : IsLocallyAdditiveCharacter θ v t b) (t1 : ‖t‖ < 1) (e : ‖b.val‖ * ‖t‖ ^ 2 = 1) (hη : Pairs.IsCentre (twistForm f h) η) :
    lr (FunctorialLifts₂.sat (twistForm f h)) v = 0 ∧ q v ^ (epsilonExponentAndRootNumber v (twistForm f h)).1 = ‖b.val‖ ^ f.n ∧ (epsilonExponentAndRootNumber v (twistForm f h)).2 = (cu η v b)⁻¹ * ps v b ^ f.n := by
  have : ProperSpace (v.adicCompletion ℚ) := (s_GodementJacquet_St_lcF ℚ v).1
  obtain ⟨μ, _⟩ := (s_GodementJacquet_St_lcF ℚ v).2.1
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one ℚ
  have t0 : t ≠ 0 := by rintro rfl; simp at e
  have b0 : 0 < ‖b.val‖ ^ f.n := pow_pos (norm_pos_iff.2 b.ne_zero) _
  have cl' := class_twistForm h hf cl
  obtain ⟨t', t'0, h'⟩ := level v cl'
  obtain ⟨C, hC⟩ := cl'.1.bdd
  obtain ⟨j, -, hj⟩ := exists_valuation_exponent_and_norm_eq b.ne_zero
  have a : q v ^ (-j * f.n) = ‖b.val‖ ^ f.n := by rw [hj, _root_.zpow_mul, zpow_natCast]
  have n1 : ‖ps v b‖ = 1 := (adelic_analysis_additive_character ℚ).2.1 _
  have n2 : ‖cu η v b‖ = 1 := hη.1.abs _
  have V := Proofs₂.LocalZetaStability.vol_pos (n := f.n) μ (inv_pos.2 (norm_pos_iff.2 t0))
  obtain ⟨h1, h2⟩ := (localDataRules_and_unramified_rat.1.loc _ v (eigen_twistForm h hf) _ _ _).1 (localDataRules_and_unramified_rat.1.one (twistForm f h) v 0 (-j * f.n) ((cu η v b)⁻¹ * ps v b ^ f.n) μ D _
    (_ * Real.exp (-((f.n + 1) / 2) * Real.log (‖b.val‖ ^ f.n))) (by simp) (by simp [n1, n2]) hD cl' (mul_pos V (Real.exp_pos _))
    ((eventually_ge_atTop ‖b.val‖).mono fun R hR => ⟨(f.n + 1) / 2, fun s hs (g : G ℚ f.n) => by
      have := zt (n := f.n) μ (chr v) t1 e hC t'0 h' hR (fun z κ hκ ez (g : G ℚ f.n) => by
        obtain ⟨y, y1, ey⟩ := det_exp (adelic_analysis_basis_statement ℚ) v t t0 t1.le κ.val hκ.2
        have := dc (GeneralLinearGroup.det κ) (det_near (adelic_analysis_basis_statement ℚ) v t t0 t1.le κ.val hκ.2)
        rw [show b * ((GeneralLinearGroup.det κ).val - 1) = b * (of z).trace + b * t ^ 2 * y by rw [show (GeneralLinearGroup.det κ).val = _ from ey, ez]; simp [trace]; ring, (chr v).add,
          psi_ev adelic_analysis_basis_statement adelic_analysis_additive_character v (_ * y) (by rw [norm_mul, norm_mul, norm_pow, e, one_mul]; exact y1), mul_one] at this
        rw [h₀ κ hκ, map_mul, map_mul, det_finiteEmbedding_eq_det_finiteEmbedding_det (adelic_analysis_basis_statement ℚ) (adelicAnalysis_aux_three_holds ℚ), ← this, mul_assoc]; rfl) (Pairs.Twists.centre hη cl' b) g s hs
      refine (congrArg _ this).trans ?_
      have p : ps v b ^ f.n * psi (ev v (-(f.n * b))) = 1 := by
        rw [← AddChar.map_nsmul_eq_pow, show psi _ = ps v _ from rfl, ← AddChar.map_add_eq_mul]; simp
      have c := inv_mul_cancel₀ (Pairs.Twists.cu_ne_zero₂ hη.1 b)
      have x : ((‖b.val‖ ^ f.n : ℝ) : ℂ) ^ (-s) * exp ((s - (f.n + 1) / 2) * Real.log (‖b.val‖ ^ f.n)) = Real.exp (-((f.n + 1) / 2) * Real.log (‖b.val‖ ^ f.n)) := by
        rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 b0.ne'), ← ofReal_log b0.le, ← exp_add, ofReal_exp]
        congr 1
        generalize Real.log _ = l
        push_cast; ring
      rw [dif_one hD, one_pow, mul_one, a, ofReal_mul, ← x]
      simp only [eulerFactorPolynomial, Multiset.map_zero, Multiset.prod_zero, map_one]
      generalize (((muM μ f.n f.n).real _ : ℝ) : ℂ) = W
      generalize ((_ : ℝ) : ℂ) ^ (-s) = X
      generalize exp _ = Z
      linear_combination W * X * Z * (φ g * θ (GeneralLinearGroup.det g)) * (ps v b ^ f.n * psi (ev v (-(f.n * b))) * c + p)⟩))
  exact ⟨h1.symm, by rw [← h2]; exact a, by rw [← h2]⟩

omit [AdeleTopologyProperties ℚ] in
theorem entire [Footing] {Y : RealIsobaricSum ℚ} {γ μ N ε} (hY : Has Y γ) (two : ∀ i, 2 ≤ (Y.f i).n) (h : HasFunctionalEquation q (lr γ) μ N ε) : ∃ Λ, IsEntireFiniteOrderInStrips Λ ∧ (∀ s, Λ s = ε * (N : ℂ) ^ (1 / 2 - s) * conj (Λ (1 - conj s))) ∧
    ∀ s : ℂ, 2 < s.re → HasProd (fun v => (eulerFactorPolynomial (lr γ v) (qs v s))⁻¹) (Λ s * ig μ s) := by
  have more := (Footing.fields.1.2.2.2.2 ℚ GoodFieldModel.goodField_rat).2
  have wa := ((api ℚ).sat Y γ hY).1
  obtain ⟨L, hL, -⟩ := (exact_transfers_aux_one ℚ).2.2.1 Y _ hY.2
  obtain ⟨T, W⟩ := wholeQ γ L wa hL
  have := (numberFieldPlaces_residueCard_holds ℚ).2.1
  obtain rfl : T = 0 := Multiset.ext.2 fun u => by
    rw [more.poles Y γ _ T hY W u, Multiset.count_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ c
    obtain ⟨v, hv⟩ := c.exists
    have := hv.1
    have := two i
    simp at *; omega
  obtain ⟨b, μ', N', ε', Λ, -, h3, h4, h5, h6, h7, -, h9⟩ := W
  obtain ⟨π, -, hπ⟩ := EpsQ.primes
  obtain ⟨-, rfl, rfl, rfl⟩ := eqnApi.uniq ((hπ ..).1 h) ((hπ ..).1 ⟨h.roots, h3, h4, h5, 0, Λ, h6, h7, fun s hs => h9 s (by linarith)⟩) .rfl
  have N0 := ofReal_ne_zero.2 h4.ne'
  have p0 (s : ℂ) : (N : ℂ) ^ s ≠ 0 := by simp [h4.ne']
  simp only [Multiset.map_zero, Multiset.prod_zero, mul_one] at h9
  have o := (more.completions.2 γ wa ∅ 0 μ N ε 0 Λ ⟨h4, h6, h7, fun s => Λ s * ig μ s / N ^ (s / 2), fun s hs =>
    (hasProd_subtype_iff_of_mulSupport_subset (s := {v | v ∉ (∅ : Finset (Pl ℚ))}) (by simp)).2 (h9 s (by linarith)), fun s _ => by
      simp [SatakeSystemBackground.loc, ig, mul_div_cancel₀ _ (p0 _)]⟩ (by simp) h3).2
  have r (s : ℂ) : ((√N : ℝ) : ℂ) ^ (-s) = ((N : ℂ) ^ (s / 2))⁻¹ := by
    have := Real.sqrt_pos.2 h4
    rw [← cpow_neg, cpow_def_of_ne_zero N0, cpow_def_of_ne_zero (ofReal_ne_zero.2 this.ne'), ← ofReal_log this.le, ← ofReal_log h4.le, Real.log_sqrt h4.le]
    congr 1; push_cast; ring
  refine ⟨Λ * fun s => ((√N : ℝ) : ℂ) ^ (-s), converseParameterLists_fo_holds.1 _ _ ⟨h6, fun A => ?_⟩ (B.growthK.finiteOrder_cpow_neg (Real.sqrt_pos.2 h4)), fun s => ?_, fun s hs => ?_⟩
  · obtain ⟨C, hC⟩ := o A
    refine ⟨|C|, 0, fun s hs => (hC s hs).trans ?_⟩
    simp only [Multiset.card_zero, mul_zero, pow_zero]
    exact mul_le_mul (le_abs_self C) (Real.one_le_exp (by positivity)) one_pos.le (abs_nonneg C)
  · have cN : conj ((N : ℂ) ^ ((1 - conj s) / 2)) = N ^ (1 / 2 - s) * N ^ (s / 2) := by
      rw [← cpow_add _ _ N0, cpow_def_of_ne_zero N0, cpow_def_of_ne_zero N0, ← ofReal_log h4.le, ← Complex.exp_conj]
      congr 1; simp [map_ofNat, -mul_eq_mul_left_iff]; ring
    simp only [Pi.mul_apply, r, map_mul, map_inv₀, cN]
    rw [h7 s]
    linear_combination -(ε * conj (Λ (1 - conj s)) * ((N : ℂ) ^ (s / 2))⁻¹) * mul_inv_cancel₀ (p0 (1 / 2 - s))
  · convert h9 s (by linarith) using 1
    simp only [Pi.mul_apply, r, ig]; ring

omit [AdeleTopologyProperties ℚ] in
theorem prod_norm {M : ℕ} {T : Finset (Pl ℚ)} (h : DeepCharacters.IsPlacesOverModulus M T) : ∏ p ∈ T, ‖(M : p.adicCompletion ℚ)‖⁻¹ = M := by
  obtain ⟨m, h1, h2, h3, h4⟩ := GodementJacquetTwist.exists_idele_inv_on_places_one_elsewhere M T h
  rw [ln, h1, map_one, one_mul, finprod_eq_prod_of_mulSupport_subset (s := T) _ fun v => not_imp_comm.1 fun hv => by simp [h3 v hv], Module.finrank_self, Nat.cast_one, one_mul] at h4
  rw [← Real.log_injOn_pos (Finset.prod_pos fun v _ => norm_pos_iff.2 (idele_component_ne_zero_twist v m)) (Set.mem_Ioi.2 (Nat.cast_pos.2 (two_pos.trans_le h.1))) h4]
  exact Finset.prod_congr rfl fun v hv => by rw [eq_inv_of_mul_eq_one_left (h2 v hv), norm_inv]

end GeneralLinearForms.OneLevel.Deep
