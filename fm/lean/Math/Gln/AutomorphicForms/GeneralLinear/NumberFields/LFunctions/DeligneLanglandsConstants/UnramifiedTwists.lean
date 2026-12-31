import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.TwistsAndDuals
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.LocalCharacters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.DecompositionGroups

open NumberField Filter Complex RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.GoodFieldModel (GoodField IsGoodFieldOrRankOne)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (cu)

namespace NormTwistShift
open MeasureTheory GeneralLinearForms.Main.Top GeneralLinearForms.EpsilonFactors₂ GeneralLinearForms.EpsilonFactors₂.DeepTwists GeneralLinearForms.EpsilonFactors₂.Loc GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays ArtinMapAndLocalConstantLaws
open GeneralLinearForms.Proofs₂.DeepTwistGaussSums (idele_component_ne_zero_twist)
open GeneralLinearForms.Proofs₂.IwahoriTwistedForm (det_finiteEmbedding_eq_det_finiteEmbedding_det)
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {θ : (Ad K)ˣ →* ℂ} {v : Pl K} {f : Form K}

variable (K) in
theorem exists_norm (y : ℝ) : ∃ χ, IsChar χ ∧ ∀ u : Pl K, IsUnramifiedWithValueAt χ u (qs u (y * I)) := by
  refine ⟨_, WeilForms.Hecke.isChar (LocalArtinMap₄.nrm K y), fun u z j h => (LocalArtinMap₄.cu_eta_eq_loc _ z).trans ?_⟩
  rw [LocalArtinMap₄.loc_nrm, Circle.coe_exp, (((adelic_analysis_basis_statement K).nrm u z.val).2.1 j).1 h, Real.log_zpow, residueCpow_eq_exp, ← exp_int_mul]
  congr 1; push_cast; ring

theorem par_norm {R : Family} {t : K →+* PadicAlgCl p} (r : GoodFieldModel.IsRecOnAdmissible R) (l : LawsAt R t) (hv : PlaceOf t v) (h : IsChar θ) {y : ℝ} (he : IsUnramifiedWithValueAt θ v (qs v (y * I))) (g : CompletionLanglandsSubgroup t) :
    R t (system θ) g = exp (-(y * WeilGroup.deg g.1.1 * Real.log (p : ℕ) : ℝ) * I) := by
  obtain ⟨Y, hY, -, s⟩ := has_system h
  have pos (g : CompletionLanglandsSubgroup t) (j : ℕ) (d : WeilGroup.deg g.1.1 = primeDegreeK v * j) : R t (system θ) g = exp (-(y * WeilGroup.deg g.1.1 * Real.log (p : ℕ) : ℝ) * I) := by
    refine (l.good Y _ v _ hY (.ch _) hv (s v _ he) g g.2 j d).trans ?_
    rw [FunctorialLifts₂.ps, Multiset.map_singleton, Multiset.sum_singleton, residueCpow_eq_exp, ← exp_nat_mul, d, q, show Ideal.absNorm v.asIdeal = _ from Twisted.DecompositionGroups₂.norm_eq hv, Nat.cast_pow, Real.log_pow]
    congr 1; push_cast; ring
  obtain ⟨j, d⟩ := (l.deg v hv).1 g g.2
  obtain ⟨j, rfl | rfl⟩ := j.eq_nat_or_neg
  · exact pos g j d
  · have e : WeilGroup.deg (g⁻¹).1.1 = -WeilGroup.deg g.1.1 := rfl
    have := ((r K p t Y _ hY (.ch _)).1.map_inv g⁻¹).trans (congrArg conj (pos g⁻¹ j (by rw [e, d]; ring)))
    rw [inv_inv, ← exp_conj, e, map_mul, map_neg, conj_ofReal] at this
    simpa using this

theorem twist [AdeleTopologyProperties K] (L : LocalDataRules K) (hf : Eigen f) (h : IsChar θ) {τ : ℝ} (he : IsUnramifiedWithValueAt θ v (qs v (τ * I))) {D} (hD : IsDif D) :
    (lr (FunctorialLifts₂.sat f) v).map (· * qs v (τ * I)) = lr (FunctorialLifts₂.sat (twistForm f h)) v ∧
    ((epsilonExponentAndRootNumber v f).1, (epsilonExponentAndRootNumber v f).2 * ((q v ^ (epsilonExponentAndRootNumber v f).1 * ‖pv v D.val‖ ^ f.n : ℝ) : ℂ) ^ (-(τ * I))) = epsilonExponentAndRootNumber v (twistForm f h) := by
  obtain ⟨hβ, hw, H⟩ := (L.loc f v hf _ (epsilonExponentAndRootNumber v f).1 (epsilonExponentAndRootNumber v f).2).2 ⟨rfl, rfl⟩
  obtain ⟨μ, _⟩ := (s_GodementJacquet_St_lcF K v).2.1
  obtain ⟨φ, c⟩ := s_LocalZetaFunction_eigenformClassNonempty K f hf
  obtain ⟨r, r0, H⟩ := H μ D hD
  have e1 : ‖qs v (τ * I)‖ = 1 := by simp [residueCpow_eq_exp, norm_exp]
  have eu : ∀ (β : Multiset ℂ) s, eulerFactorPolynomial (β.map (· * qs v (τ * I))) (qs v s) = eulerFactorPolynomial β (qs v (s + τ * I)) := fun β s => by
    simp [eulerFactorPolynomial, qs, cpow_add _ _ (q0 v), mul_assoc]
  have N0 : 0 < q v ^ (epsilonExponentAndRootNumber v f).1 * ‖pv v D.val‖ ^ f.n := by have := q1 v; have := norm_pos_iff.2 (idele_component_ne_zero_twist v D); positivity
  refine (L.loc _ v (eigen_twistForm h hf) _ _ _).1 (L.one (twistForm f h) v _ _ _ μ D _ r
    (fun z m => by obtain ⟨y, m', rfl⟩ := Multiset.mem_map.1 m; simpa [e1, residueCpow_ne_zero] using hβ y m') (by rw [norm_mul, hw, norm_cpow_eq_rpow_re_of_pos N0]; simp) hD (class_twistForm h hf c) r0
    ((H φ c).mono fun R ⟨σ, H⟩ => ⟨σ, fun s hs (g : G K f.n) => ?_⟩))
  have := H (s + τ * I) (by simpa) g
  have z : LocalGodementJacquetZeta μ (finitePlaceEmbedding v) (fun x => TruncatedTraceCharacter₂ v f.n R (-x)) (fun g => φ g * θ (GeneralLinearGroup.det g)) s g = LocalGodementJacquetZeta μ (finitePlaceEmbedding v) (fun x => TruncatedTraceCharacter₂ v f.n R (-x)) φ (s + τ * I) g * θ (GeneralLinearGroup.det g) := by
    rw [LocalGodementJacquetZeta, LocalGodementJacquetZeta, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    split_ifs with u
    swap; · simp
    obtain ⟨j, j1, j2⟩ := exists_valuation_exponent_and_norm_eq (GeneralLinearGroup.det u.unit).ne_zero
    rw [map_mul, map_mul, det_finiteEmbedding_eq_det_finiteEmbedding_det (adelic_analysis_basis_statement K) (adelicAnalysis_aux_three_holds K), he _ j j1, show ‖(of x).det‖ = _ from j2, residueCpow_eq_exp, ← exp_int_mul, Real.log_zpow, add_sub_right_comm, add_mul _ (τ * I), exp_add]
    push_cast; ring_nf
  rw [neg_add, cpow_add _ _ (ofReal_ne_zero.2 N0.ne'), show 1 - conj (s + τ * I) = 1 - conj s + τ * I by simp; ring] at this
  rw [eu, eu]
  exact (congrArg _ z).trans (by dsimp only; linear_combination θ (GeneralLinearGroup.det g) * this)

theorem cpow_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (j : ℤ) (n : ℕ) (s : ℂ) : ((a ^ j * b ^ n : ℝ) : ℂ) ^ s = exp ((j * Real.log a + n * Real.log b) * s) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 (by positivity)), ← ofReal_log (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_zpow, Real.log_pow]
  push_cast; rfl

end NormTwistShift
open NormTwistShift ArtinMapAndLocalConstantLaws

theorem s_shift (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] : St_shift K := by
  intro k R p t v ⟨r, A, H⟩ hv Y γ D y hY hD
  obtain ⟨H, -, l⟩ := H K
  replace l : LawsAt R t := l p t
  obtain ⟨χ, h, e⟩ := exists_norm K y
  have m := (members hY).1
  let Y' : RealIsobaricSum K := ⟨Y.r, fun i => EpsilonFactors₂.DeepTwists.twistForm (Y.f i) h, 0⟩
  have hY' : Has Y' (∑ i, FunctorialLifts₂.sat (Y'.f i)) := ⟨fun _ => rfl, (eventually_all.2 fun i => EpsilonFactors₂.DeepTwists.eigen_twistForm h (m i)).mono fun u a => ⟨_, fun i => FunctorialLifts₂.HasSatakeParameterAt.sat (a i), by simp [Y']⟩⟩
  have := Main.Top.s_Ra_adelesLocallyCompact ℚ
  have tw i := twist (H k).2.1.2.1 (m i) h (e v) hD
  refine ⟨Y', _, hY', funext fun w => ?_, ?_, ?_⟩
  · beta_reduce
    rw [l.sum _ _ k hY', l.sum _ _ k hY]
    simp only [Y', fun i => TwistAndDualComponents.par_twist l k (m i) h, ← Finset.sum_mul]
    exact congrArg (onWeil t _ w * ·) (par_norm r l hv h (e v) ⟨(w.1, 1), w.2⟩)
  · rw [(GodementJacquetLocalFactors.free K).2.sum _ _ v hY', (GodementJacquetLocalFactors.free K).2.sum _ _ v hY]
    exact (Finset.sum_congr rfl fun i _ => (tw i).1.symm).trans (map_sum (Multiset.mapAddMonoidHom _) _ _).symm
  · have c := cpow_eq (one_pos.trans (EpsilonFactors₂.Loc.q1 v)) (norm_pos_iff.2 (Proofs₂.DeepTwistGaussSums.idele_component_ne_zero_twist v D))
    simp only [Pairs.epsilon, EpsilonFactors₂.root, EpsilonFactors₂.cond, RealIsobaricSum.rank, Y', fun i => (tw i).2.symm, c, Finset.prod_mul_distrib, ← exp_sum, ← Finset.sum_mul, Finset.sum_add_distrib]
    simp

end GeneralLinearForms.Deligne
