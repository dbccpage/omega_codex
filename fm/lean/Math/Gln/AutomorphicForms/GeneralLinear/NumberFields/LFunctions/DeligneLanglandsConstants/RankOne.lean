import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.RankOneLocalEquation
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


namespace RankOneGammaFactors
open MeasureTheory Polynomial GeneralLinearForms.Main.Top GeneralLinearForms.Link GeneralLinearForms.EpsilonFactors₂ GeneralLinearForms.EpsilonFactors₂.Loc GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.DeepCharacters ArtinMapAndLocalConstantLaws
open scoped ComplexConjugate
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {f : Form K} {v : Pl K} {χ : (Ad K)ˣ →* ℂ}

omit [AdeleTopologyProperties K] in
theorem local_integral_rank_one_eq (μ : Measure (kv v)) (Ψ : Mx 1 (kv v) → ℂ) (g : G K 1) : LocalMatrixIntegral μ (finitePlaceEmbedding v) Ψ (fun g => χ (GeneralLinearGroup.det g)) g =
    (∫ x, (if h : x = 0 then 0 else cu χ v (Units.mk0 x h)) * Ψ (fun _ _ => x) ∂μ) * χ (GeneralLinearGroup.det g) := by
  rw [LocalMatrixIntegral, ← integral_mul_const, ← ((measurePreserving_funUnique _ (Fin 1)).trans (measurePreserving_funUnique μ (Fin 1))).integral_comp']
  refine integral_congr_ae (.of_forall fun x => ?_)
  obtain ⟨y, rfl⟩ : ∃ y, x = fun _ _ => y := ⟨x 0 0, by ext a b; rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]⟩
  have u : IsUnit (of fun _ _ : Fin 1 => y) ↔ y ≠ 0 := by simp [isUnit_iff_isUnit_det]
  show ex0 _ _ * _ = (if h : y = 0 then 0 else cu χ v (Units.mk0 y h)) * Ψ (fun _ _ => y) * _
  by_cases h : y = 0
  · rw [ex0, dite_eq_right (u.not.2 (not_not.2 h)), dite_eq_left h]; ring
  · rw [ex0, dite_eq_left (u.2 h), dite_eq_right h, show (u.2 h).unit = blockScalarDiagonal 1 (Units.mk0 y h) from Units.ext (by ext a b; simp [blockScalarDiagonal, Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]), map_mul, map_mul, cu]
    ring

omit [AdeleTopologyProperties K] in
theorem cl_char (c : IsChar χ) {φ : G K 1 → ℂ} {h} (s : ∀ᶠ v in cofinite, ∃ z, Sat v φ {z} ∧ IsUnramifiedWithValueAt χ v z) : InCuspidalClass ⟨1, one_pos, φ, h⟩ fun g => χ (GeneralLinearGroup.det g) :=
  have ⟨k, t⟩ := ideleClassCharacterIsCuspForm_holds K χ c
  ⟨k, s.mono fun v ⟨z, a, b⟩ => ⟨_, a, t v z b⟩, (s_IwahoriForms_St_chU K χ c).2 1⟩

theorem unramified [Footing] (hf : Eigen f) (f1 : f.n = 1) {a d} (h : Sat v f.φ a) (hd : Dif d) : epsilonExponentAndRootNumber v f = (0, a.prod ^ d v) := by
  obtain ⟨χ, c, s⟩ := exists_char f1
  obtain ⟨z, rfl, hz⟩ := s v a h
  have z1 : ‖z‖ = 1 := Descent.unr K f v _ h z (Multiset.mem_singleton_self z)
  have z0 := n0 z1
  obtain ⟨n, pos, φ, cusp⟩ := f
  obtain rfl : n = 1 := f1
  have cl := cl_char (h := cusp) c (hf.mono fun u ⟨a, h⟩ => have ⟨z, e, m⟩ := s u a h; ⟨z, e ▸ h, m⟩)
  obtain ⟨μ, _⟩ := (s_GodementJacquet_St_lcF K v).2.1
  obtain ⟨c', P, Q, -, -, -, hG, hR, -⟩ := s_SelbergMembership_St_loc K v μ _ hf
  obtain ⟨e, -, he⟩ := sgn v hf
  obtain rfl : e = 1 := by
    have := he _ cl 1
    rw [show (-1 : GL (Fin 1) (kv v)) = blockScalarDiagonal 1 (-1) from Units.ext (by simp [JacquetLanglandsSteinberg.scalarUnit_val_eq_smul_one]), one_mul, hz (-1) 0 (by simp)] at this
    simpa using this.symm
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one K
  have ψ := chr (v := v) hD
  rw [hd D hD, ← zpow_natCast, ← neg_neg (d v : ℤ)] at ψ
  obtain ⟨r, R₀, r0, t⟩ := pD μ ψ
  have w0 := pow_ne_zero (d v) z0
  refine ((loc hf rfl v {z} _ _).1 (isEps (by simp [z0, z1]) (by simp [z1]) hd hG hR he r0 ?_)).2.symm
  rw [mul_one_div, Multiset.prod_singleton, ← localEquation_iff_rel hG hR cl w0]
  refine (eventually_ge_atTop R₀).mono fun R hR => ⟨0, fun s hs g => ?_⟩
  have X0 := residueCpow_ne_zero (v := v) s
  have X1 : ‖z * qs v s‖ < 1 := by
    simpa [z1, residueCpow_eq_exp, norm_exp] using mul_pos (Real.log_pos (q1 v)) hs
  have e1 : 1 - z * qs v s ≠ 0 := sub_ne_zero.2 fun e => by simp [← e] at X1
  have : LocalGodementJacquetZeta μ (finitePlaceEmbedding v) (TruncatedTraceCharacter₂ v 1 R) (fun g => χ (GeneralLinearGroup.det g)) s g = (∫ x, Proofs₂.TateDiagonalIntegral.fR (fun x => psi (ev v x)) z s R 1 x ∂μ) * χ (GeneralLinearGroup.det g) := by
    simp only [LocalGodementJacquetZeta, mul_assoc]
    refine (local_integral_rank_one_eq μ _ g).trans (congrArg (· * _) (integral_congr_ae (.of_forall fun x => ?_)))
    by_cases x0 : x = 0
    · simp [x0, Proofs₂.TateDiagonalIntegral.fR, IwahoriForms.dE]
    have n := (((adelic_analysis_basis_statement K).nrm v x).2.1 (-WithZero.log (Valued.v x))).1 (by rw [neg_neg, WithZero.exp_log (by simpa using x0)])
    have l := (Real.log_pos (q1 v)).ne'
    simp only [x0, dite_eq_right, not_false_eq_true, cu, hz (Units.mk0 x x0) _ ((((adelic_analysis_basis_statement K).nrm v x).2.1 _).2 n), Proofs₂.TateDiagonalIntegral.fR, IwahoriForms.dE, TruncatedTraceCharacter₂, pi_norm_const, ite_false]
    rw [show -Real.log ‖x‖ / Real.log (q v) = (-WithZero.log (Valued.v x) : ℤ) by rw [n, Real.log_zpow]; push_cast; field_simp, ofReal_intCast, cpow_intCast]
    simp [mul_left_comm, trace_fin_one]
  rw [this, (t z s R 1 z0 X1 hR).2 norm_one]
  have := q0 v
  simp only [eul'_eq, eulerFactorPolynomial, Multiset.map_singleton, Multiset.prod_singleton, ← inv_eq_conj z1, _root_.zpow_neg, zpow_natCast, mul_pow, zero_add, Nat.cast_one, one_mul]
  field_simp

end RankOneGammaFactors
open RankOneGammaFactors GeneralLinearForms.Main.Top GeneralLinearForms.EpsilonFactors₂ GeneralLinearForms.EpsilonFactors₂.ind GeneralLinearForms.DeepCharacters

theorem s_rankOne [Footing] (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] [RankinSelbergDefinitions.AdeleTopologyProperties ℚ] : St_rankOne K := fun f hf f1 => ⟨loc hf f1, fun _ _ _ => unramified hf f1, fun F F₀ w hF h₀ => by
  obtain ⟨R, -, A, H⟩ := s_laws
  obtain ⟨Q, t', -⟩ := ((H ℚ).1 GoodFieldModel.goodField_rat).2
  obtain ⟨g, t⟩ := twist K
  obtain ⟨g', t'⟩ := sums t'
  obtain ⟨U, hU⟩ := twists_and_conjugates_one_statement K
  have := (numberFieldPlaces_residueCard_holds K).2.1
  have U1 : U.n = 1 := (hU (Classical.arbitrary _)).1.symm
  obtain ⟨d, D, d0⟩ := Loc.dif (K := K)
  obtain ⟨d', D', d0'⟩ := Loc.dif (K := ℚ)
  obtain ⟨M₀, M₁, S₀, T, e1, e0, dv, hw, x⟩ := places (((hF.2.and d0').and (h₀.2.and d0')).and ((s_deg (dirichletMeanRulesImplication_holds s_chr) K).down _ (hf.and d0))) w
  obtain ⟨S, o⟩ := (numberFieldPlaces_aux_holds ℚ K).1 S₀
  have e : IsPlacesOverModulus M₁ S := ⟨e1.1, fun v => by rw [o, e1.2, mem_under]⟩
  have y v (hv : v ∉ S) := (x _ (mt (o v).2 hv)).2 v rfl
  have pf : Par f S (FunctorialLifts₂.sat f) := fun v hv => FunctorialLifts₂.HasSatakeParameterAt.sat (y v hv).1
  have pU : Par U S (ch 1) := fun v _ => hU v
  have l := ((t _ _ f _ d f1 e pf D fun v hv => (y v hv).2).down e1 e).mul (t' e1 h₀ D' fun v hv => (x v hv).1.2)
  have r := (t' e1 hF D' fun v hv => (x v hv).1.1).mul ((t _ _ U _ d U1 e pU D fun v hv => (y v hv).2).down e1 e)
  have rk : F.rank = F₀.rank := by simpa [RealIsobaricSum.rank, f1] using rank_ind (Descent.unr K) (Descent.unr ℚ) (ArtinMapAndLocalConstantLaws.has_sat hf) hF h₀
  rw [GoodFieldModel.s_lrInd ℚ K f S _ pf (LocalInverseRoots.wa Q.1.1 hF), show FunctorialLifts₂.sat U = ch 1 from funext fun v => FunctorialLifts₂.sat_eq (hU v), rk, mul_comm (g' ^ _), add_comm (_ * _)] at r
  rw [GoodFieldModel.s_lrInd ℚ K U S _ pU (LocalInverseRoots.wa Q.1.1 h₀)] at l
  obtain ⟨P, hP⟩ := LocalRootsTwistInduction.fib (K := K) w
  have n₀ := norm_root Q.2.1.loc h₀ w
  have u v : (epsilonExponentAndRootNumber v U).2 = 1 := by simp [unramified (.of_forall fun v => ⟨_, hU v⟩) U1 (hU v) D]
  have b := (cmp s_lift l r e1 e0 dv hw (by simp [hP, n₀, fun v => (solves hf f1 v).2.1, finprod_mem_finset_eq_prod, -Set.mem_ofPred_eq]) (by simp [u, norm_root Q.2.1.loc hF])).2
  exact eq_div_of_mul_eq (Loc.n0 n₀) (by simpa [u] using b)⟩

end GeneralLinearForms.Deligne
