import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.GaussianFunctionalEquation02
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.TateZetaIntegrals
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.SegmentsOfCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.DualQuotients
import Gln.Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.AdditiveCharacter
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.RelationTheorem
section
open NumberField Filter Complex MeasureTheory
open scoped Classical Pointwise Topology
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.RankOneConverseTate
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SolubleTowers.Cv SymmetricPowerDeduction.Loc RankinSelbergTheory
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Loc (cp)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR)
open BaseChangeAndInduction.GL2ConverseAnalysis (fA en sc lg fI cg)
variable {k : Fld} [NumberField k]
structure FiniteSchwartzBruhatData (k : Fld) [NumberField k] where
  A : ∀ v : AutomorphicTensorProduct.Pl k, (Fin 1 → (ptV k v).K) → ℂ
  c : ∀ v : AutomorphicTensorProduct.Pl k, Chr (ptV k v)
  sb : ∀ v, A v ∈ SymplecticTransfer.SchwartzBruhatSpace 1 v
  cc : ∀ v, Continuous (c v)
  cu : ∀ v, IsUnitaryLocalCharacter (c v)
  gd : ∀ᶠ v in cofinite, A v = SymplecticTransfer.integralVectorIndicator 1 v ∧ ∀ y : (ptV k v).Kˣ, ‖(y : (ptV k v).K)‖ = 1 → c v y = 1
def FiniteSchwartzBruhatData.H (D : FiniteSchwartzBruhatData k) (v : AutomorphicTensorProduct.Pl k) (g : GLv (Fin 1) v) : ℂ := (D.c v (LocalCoefficients.Loc.dt (x := ptV k v) g) : ℂ) * D.A v fun _ => (LocalCoefficients.Loc.dt (x := ptV k v) g : (ptV k v).Kˣ)
def FiniteSchwartzBruhatData.w (D : FiniteSchwartzBruhatData k) (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k) : Chr (ptV k v) := D.c v * lch χ v
def FiniteSchwartzBruhatData.IsDual (D D' : FiniteSchwartzBruhatData k) : Prop := ∀ v, D'.A v = hat (ψv v) (D.A v) ∧ D'.c v = (D.c v)⁻¹
def wI (ω : Hecke k) (w : CP k) (x : ℂ) : ℂ := if h : x = 0 then 0 else ω.co w (Units.mk0 x h)
def IdelicSchwartzBruhatFunction (D : FiniteSchwartzBruhatData k) (F : CP k → ℂ → ℂ) : _root_.RankinSelbergTheory.G k 1 → ℂ := pW (fA (fun _ _ => 1) F) D.H
def ad2 (x : _root_.RankinSelbergTheory.G k 1) : ℂ := ((ad x : ℝ) : ℂ) ^ (1 / 2 : ℂ)
def Eul : Prop := ∀ (k : Fld) [NumberField k] (D : FiniteSchwartzBruhatData k) (χ : Hecke k) (E : ℂ → ℂ) (f : _root_.RankinSelbergTheory.ArchimedeanGL₃ k 1 → ℂ) (η : Measure (_root_.RankinSelbergTheory.G k 1)) (ν : Measure (_root_.RankinSelbergTheory.ArchimedeanGL₃ k 1)) (c : ℝ),
  UH χ → (∀ s : ℂ, 2 ≤ s.re → HasProd (fun v => (ParameterLFactorInv (l := locOf _) (parameterOfQuasicharacter _ (D.w χ v)) s)⁻¹) (E s)) → _root_.RankinSelbergTheory.LocalIntegrandEulerProduct.IsEulerConstant η Set.univ ν c → Continuous f →
  ∃ T : Finset (AutomorphicTensorProduct.Pl k), ∀ e : AutomorphicTensorProduct.Pl k → ℂ → ℂ, (∀ v, AutomorphicRepresentationsGL.Quot v (LocalCoefficients.Loc.P0 (D.w χ v)) (LocalCoefficients.Loc.TateZetaIntegral (D.w χ v) (D.A v)) (e v)) →
    (∀ v ∉ T, e v = 1) ∧ ∀ᶠ s in lR, Integrable (fI f χ (s + 1 / 2)) ν →
      Integrable (fun g => pW f D.H g * χ.χ (adelicDet g) * (ad g : ℂ) ^ s) η ∧
      ∫ g, pW f D.H g * χ.χ (adelicDet g) * (ad g : ℂ) ^ s ∂η = c * (∫ x, fI f χ (s + 1 / 2) x ∂ν) * (E s * ∏ v ∈ T, e v s)
def T0 (Φ : ℂ → ℂ) : Prop := ContDiff ℝ (⊤ : ℕ∞) Φ ∧ HasCompactSupport Φ ∧ 0 ∉ tsupport Φ
def FourierTransformRapidDecay : Prop := ∀ Φ : ℂ → ℂ, T0 Φ → Continuous (ComplexFourierTransform Φ) ∧ ∀ N : ℕ, ∃ C : ℝ, ∀ y, ‖ComplexFourierTransform Φ y‖ * (1 + ‖y‖) ^ N ≤ C
def Sums : Prop := ∀ (k : Fld) [NumberField k] (D : FiniteSchwartzBruhatData k) (F : CP k → ℂ → ℂ),
  (∀ w, Continuous (fun g : GL (Fin 1) ℂ => F w (en g)) ∧ ∀ N : ℕ, ∃ C : ℝ, ∀ y, ‖F w y‖ * (1 + ‖y‖) ^ N ≤ C) →
  (∀ x, Summable fun a : kˣ => IdelicSchwartzBruhatFunction D F (sc a * x)) ∧ Continuous (fun y : _root_.RankinSelbergTheory.ArchimedeanGL₃ k 1 => ∑' a : kˣ, IdelicSchwartzBruhatFunction D F (sc a * (y, 1))) ∧
  ∀ᶠ z in 𝓝 (1 : GL (Fin 1) (FiniteAdeles₄ k)), ∀ g : _root_.RankinSelbergTheory.G k 1, IdelicSchwartzBruhatFunction D F (g.1, g.2 * z) = IdelicSchwartzBruhatFunction D F g
def FEn : Prop := ∀ (k : Fld) [NumberField k] (η : Measure (_root_.RankinSelbergTheory.G k 1)) [η.IsHaarMeasure] [η.IsInvInvariant] [SFinite η] (D D' : FiniteSchwartzBruhatData k) (ω χ : Hecke k) (Φ : CP k → ℂ → ℂ)
  (c₀ : ℂ) e t l r e' t' l' r', IsTotallyComplex k → UH ω → UH χ → (∀ w, T0 (Φ w)) → D.IsDual D' → AtInf ω e t l r → AtInf χ e' t' l' r' →
  IsEntireWithFunctionalEquation₂ (fun v => parameterOfQuasicharacter _ (D.w χ v)) c₀ (fun s => ∏ w, gC (l w + l' w) (((r w + r' w : ℝ) : ℂ) * I) s) →
  Integrable (fun x => IdelicSchwartzBruhatFunction D (fun w x => Φ w x * wI ω w x) x * χ.χ (adelicDet x) * (ad2 x) * cexp (-(lg x : ℂ) ^ 2)) η ∧
  Integrable (fun x => IdelicSchwartzBruhatFunction D' (fun w x => ComplexFourierTransform (Φ w) x * (wI ω w x)⁻¹) x⁻¹ * χ.χ (adelicDet x) * (ad2 x)⁻¹ * cexp (-(lg x : ℂ) ^ 2)) η ∧
  ∫ x, IdelicSchwartzBruhatFunction D (fun w x => Φ w x * wI ω w x) x * χ.χ (adelicDet x) * (ad2 x) * cexp (-(lg x : ℂ) ^ 2) ∂η =
    ∫ x, (c₀ * 2 ^ Fintype.card (CP k)) * (IdelicSchwartzBruhatFunction D' (fun w x => ComplexFourierTransform (Φ w) x * (wI ω w x)⁻¹) x⁻¹ * χ.χ (adelicDet x) * (ad2 x)⁻¹) * cexp (-(lg x : ℂ) ^ 2) ∂η
def TM : Prop := ∀ (k : Fld) [NumberField k] (D : SolubleTowers.Cv.D1 k), ∃ c : ℂ, ∀ (X X' : FiniteSchwartzBruhatData k) (Φ : CP k → ℂ → ℂ), D.Test Φ → X.IsDual X' → (∀ v, X.c v = D.χ v) →
  (∀ u ∈ D.U, ∀ y : (ptV k u).Kˣ, ‖(y : (ptV k u).K)‖ = 1 → ∀ z, X.A u (fun i => y * z i) * (lch D.lam u y : ℂ) = X.A u z) →
  ∑' a : kˣ, IdelicSchwartzBruhatFunction X (fun w x => Φ w x * wI D.ω w x) (sc a) = c * ∑' a : kˣ, IdelicSchwartzBruhatFunction X' (fun w x => ComplexFourierTransform (Φ w) x * (wI D.ω w x)⁻¹) (sc a)
end SolubleTowers.RankOneConverseTate
end
end
section
open scoped Classical
open MeasureTheory Filter
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.RankOneConverseTate
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Ld LocalCoefficients.Loc WeilDeligneTheory SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
variable {x : Pt} {ψ : AddChar x.K Circle} {ω : x.Kˣ →* ℂˣ} {Φ : (Fin 1 → x.K) → ℂ}
theorem tate_local_functionalEquation (h : Continuous ω) (g : GoodPsi x ψ) (hΦ : Φ ∈ SymplecticTransfer.SchwartzBruhatSpace 1 x.v) {e e' : ℂ → ℂ} (q : Quot x.v (P0 ω) (TateZetaIntegral ω Φ) e)
    (q' : Quot x.v (P0 ω⁻¹) (TateZetaIntegral ω⁻¹ (hat ψ Φ)) e') (s : ℂ) : e' (1 - s) = epsPsi x ψ (parameterOfQuasicharacter x ω) s * e s := by
  have c1 : Continuous (1 : x.Kˣ →* ℂˣ) := continuous_const
  obtain ⟨a, t, p⟩ := ZelevinskyClassification.exists_parQ_eq_singleton LocalCoefficients.PrincipalSeriesSegments.fact_weilGroupTheorems.out c1
  obtain ⟨a', t', p'⟩ := ZelevinskyClassification.exists_parQ_eq_singleton LocalCoefficients.PrincipalSeriesSegments.fact_weilGroupTheorems.out h
  have := LocalCoefficients.PrincipalSeriesSegments.fact_weilGroupTheorems
  obtain ⟨P, Pd, ε, L⟩ := LocalCoefficients.PrincipalSeriesSegments.ex1 g (LocalCoefficients.PrincipalSeriesSegments.segment_character_of_parameter_eq c1 p) (LocalCoefficients.PrincipalSeriesSegments.segment_character_of_parameter_eq h p')
  have T := (tate11 ClassFieldsTheory.deligne41 x 1 ω _ _ ψ c1 h Lc.RIso.refl Lc.RIso.refl g).2 P Pd ε L s
  have m1 : (1 : x.Kˣ →* ℂˣ) * ω = ω := MonoidHom.ext fun _ => _root_.one_mul _
  have m2 : (1 : x.Kˣ →* ℂˣ)⁻¹ * ω⁻¹ = ω⁻¹ := MonoidHom.ext fun _ => by simp
  simp only [m1] at T
  rcases L with ⟨l, -⟩ | ⟨l, -⟩ | ⟨_, G, Gd, F⟩
  · exact absurd l (lt_irrefl _)
  · exact absurd l (lt_irrefl _)
  have i1 : AutomorphicRepresentationsGL.IsIsomorphicRep (LocalCoefficients.chr x 1) (LocalCoefficients.chr x 1) := Lc.RIso.refl
  have i2 : AutomorphicRepresentationsGL.IsIsomorphicRep (LocalCoefficients.chr x ω) (LocalCoefficients.chr x ω) := Lc.RIso.refl
  obtain rfl : P = P0 ω := by
    refine genL_eq_P0 h G ?_ ?_
    · rintro _ ⟨W, a, W', b, Φ, c, rfl⟩
      obtain ⟨c1, rfl⟩ := (mem_whittaker_iff_eq_wf i1).1 a
      obtain ⟨c2, rfl⟩ := (mem_whittaker_iff_eq_wf i2).1 b
      exact ⟨_, (SymplecticTransfer.SchwartzBruhatSpace 1 x.v).smul_mem _ c, by rw [psiE_eq_tateZetaIntegral, m1]⟩
    · exact ⟨_, (mem_whittaker_iff_eq_wf i1).2 ⟨1, rfl⟩, _, (mem_whittaker_iff_eq_wf i2).2 ⟨1, rfl⟩, _, phi_mem_schwartzBruhat h, by rw [psiE_eq_tateZetaIntegral, m1]; simp⟩
  have hi : Continuous ⇑ω⁻¹ := h.inv
  obtain rfl : Pd = P0 ω⁻¹ := by
    refine genL_eq_P0 hi Gd ?_ ?_
    · rintro _ ⟨W, a, W', b, Φ, c, rfl⟩
      obtain ⟨c1, rfl⟩ := (mem_whittaker_iff_eq_wf i1).1 a
      obtain ⟨c2, rfl⟩ := (mem_whittaker_iff_eq_wf i2).1 b
      exact ⟨_, (SymplecticTransfer.SchwartzBruhatSpace 1 x.v).smul_mem _ c, by rw [tilde_whittaker_eq_inv, tilde_whittaker_eq_inv, psiE_eq_tateZetaIntegral, m2]⟩
    · exact ⟨_, (mem_whittaker_iff_eq_wf i1).2 ⟨1, rfl⟩, _, (mem_whittaker_iff_eq_wf i2).2 ⟨1, rfl⟩, _, phi_mem_schwartzBruhat hi, by rw [tilde_whittaker_eq_inv, tilde_whittaker_eq_inv, psiE_eq_tateZetaIntegral, m2]; simp⟩
  have := F _ ((mem_whittaker_iff_eq_wf i1).2 ⟨1, rfl⟩) _ ((mem_whittaker_iff_eq_wf i2).2 ⟨1, rfl⟩) _ hΦ e e' (by rw [psiE_eq_tateZetaIntegral, m1]; simpa using q)
    (by rw [tilde_whittaker_eq_inv, tilde_whittaker_eq_inv, psiE_eq_tateZetaIntegral, m2]; simpa using q') s
  simp only [Nat.sub_self, pow_zero, one_mul] at this
  rw [this, T.2.2]
end SolubleTowers.RankOneConverseTate
end
end
section
open scoped NumberField Classical Topology
open WeilDeligneTheory IsDedekindDomain NumberField Filter MeasureTheory SymmetricPowerDeduction.Loc Matrix Polynomial
open AutomorphicRepresentationsGL SymplecticTransfer RankinSelbergTheory
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (Xs Cv mN lR)
open SymplecticTransfer.E2 (nd)
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.RankOneConverseTate.RankOneDeterminant
open LocalCoefficients.Loc (dt al P0)
open ClassFieldsTheory.H hiding ind
variable {x : Pt} {ω : x.Kˣ →* ℂˣ} {Φ : (Fin 1 → x.K) → ℂ}
def tf (ω : x.Kˣ →* ℂˣ) (Φ : (Fin 1 → x.K) → ℂ) (g : GLv (Fin 1) x.v) : ℂ := ω (dt g) * Φ (fun _ => dt g)
theorem local_gl1_det_mul (g h : GLv (Fin 1) x.v) : dt (g * h) = dt g * dt h := map_mul _ _ _
theorem dt_torus_eq_unif_zpow (μ : Fin 1 → ℤ) : dt (tμ 1 x.v μ) = (unif x.v : x.Kˣ) ^ μ 0 := by
  exact Units.ext ((tμ_det _).trans (by simp))
theorem norm_dt_eq_one_of_mem_integral {k} (hk : k ∈ IntegralGLSubgroup x.v (Fin 1)) : ‖(dt k : x.K)‖ = 1 := norm_det_K hk
theorem continuous_rankOne_det : Continuous (dt : GLv (Fin 1) x.v → x.Kˣ) := GeneralLinearGroup.continuous_det
theorem eA_vecMul_eq_dt (g : GLv (Fin 1) x.v) : eA 1 _ ᵥ* g.val = fun _ => (dt g : x.K) := by
  funext j
  simp [eA, vecMul, dotProduct, dt, Subsingleton.elim j 0]
theorem cs_w (h : ∀ u : x.Kˣ, ‖(u : x.K)‖ = 1 → ω u = 1) (ψ) :
    IsCasselmanShalika ψ (fun _ : Fin 1 => (ω (unif x.v) : ℂ)) (fun g : GLv (Fin 1) x.v => (ω (dt g) : ℂ)) :=
  cs_of (fun k hk g => by rw [local_gl1_det_mul, map_mul, h _ (norm_dt_eq_one_of_mem_integral hk), mul_one])
    (fun u hu g => by rw [BaseChangeAndInduction.GL2ConverseAnalysis.unitriangular_gl_one_eq_one hu, superdiagSum_one₂]; simp) fun μ => by
    rw [dt_torus_eq_unif_zpow, map_zpow, Units.val_zpow_eq_zpow_val]
    simp [δnh, LocalHarmonicAnalysis.Sph.dominantSchur, Subsingleton.antitone, schur, lastZ, hc, show eA 1 ℤ ⬝ᵥ μ = μ 0 by simp [eA, dotProduct]]
theorem continuous_tateIntegrand (hc : Continuous ω) (hΦ : Continuous Φ) : Continuous (tf ω Φ) := by
  refine (Units.continuous_val.comp (hc.comp continuous_rankOne_det)).mul (hΦ.comp (continuous_pi fun _ => Units.continuous_val.comp continuous_rankOne_det))
theorem good (hc : Continuous ω) (hu : ∀ a, ‖(ω a : ℂ)‖ = 1) (hr : ∀ u : x.Kˣ, ‖(u : x.K)‖ = 1 → ω u = 1) {s : ℂ} (hs : 2 ≤ s.re) :
    Integrable (fun g => tf ω (integralVectorIndicator 1 x.v) g * nd s g) (mN 1 x.v) ∧
    |(∫ g, ‖tf ω (integralVectorIndicator 1 x.v) g * nd s g‖ ∂mN 1 x.v) - 1| ≤ 2 * qv x.v ^ (-2 : ℝ) ∧
    LocalCoefficients.Loc.TateZetaIntegral ω (integralVectorIndicator 1 x.v) s = (1 - al ω * Xs x.v s)⁻¹ ∧ 1 - al ω * Xs x.v s ≠ 0 := by
  have q1 := LocalCoefficients.Loc.q1 x
  have q0 := residueCard_pos₃ x.v
  have F0 := isUnramifiedIntegrand_of_eq (cs_w hr (1 : AddChar _ Circle)) (cs_w (ω := 1) (fun _ _ => rfl) (1 : AddChar _ Circle))
  have e : (fun g : GLv (Fin 1) x.v => (ω (dt g) : ℂ) * ((1 : x.Kˣ →* ℂˣ) (dt g) : ℂ) * integralVectorIndicator 1 x.v (eA 1 _ ᵥ* g.val)) = tf ω (integralVectorIndicator 1 x.v) := by
    funext g; rw [eA_vecMul_eq_dt]; simp [tf]
  rw [e] at F0
  have n1 : ‖(ω (unif x.v) : ℂ)‖ = 1 := hu _
  have X : qv x.v ^ (-s.re) ≤ qv x.v ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le q1.le (by linarith)
  have Y : qv x.v ^ (-2 : ℝ) ≤ 1 / 2 := by
    rw [Real.rpow_neg q0.le, one_div]; exact inv_anti₀ two_pos (by norm_num; nlinarith [two_le_residueCard₃ x.v])
  have p0 : 0 < qv x.v ^ (-s.re) := Real.rpow_pos_of_pos q0 _
  have l : (1 : ℝ) ^ 2 * qv x.v ^ (-s.re) < 1 := by linarith
  have a1 : ∀ _ : Fin 1, ‖(ω (unif x.v) : ℂ)‖ ≤ 1 := fun _ => n1.le
  have b1 : ∀ _ : Fin 1, ‖(((1 : x.Kˣ →* ℂˣ) (unif x.v) : ℂˣ) : ℂ)‖ ≤ 1 := fun _ => by simp
  have hα : ∀ _ : Fin 1, (ω (unif x.v) : ℂ) ≠ 0 := fun _ => Units.ne_zero _
  have hβ : ∀ _ : Fin 1, (((1 : x.Kˣ →* ℂˣ) (unif x.v) : ℂˣ) : ℂ) ≠ 0 := fun _ => Units.ne_zero _
  have I := F0.int le_rfl hα hβ a1 b1 l
  have Rr := F0.real le_rfl hα hβ a1 b1 l
  have sp : 1 < qv x.v ^ s.re := Real.one_lt_rpow q1 (by linarith)
  have Z := F0.zt (s := s) le_rfl hα hβ fun i j => by simpa [n1] using sp
  simp only [sub_zero] at I Rr
  have A : al ω = ω (unif x.v) := by
    simp only [LocalCoefficients.Loc.al]
    rw [if_pos ((cond_zero hc).2 fun u hu => hr u ((LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od u).trans (by rw [WeilDeligneTheory.F.mem_completionUnits_iff_ord.1 hu]; simp)))]
  have nX : ‖al ω * Xs x.v s‖ = qv x.v ^ (-s.re) := by rw [norm_mul, A, n1, one_mul, RankinSelbergTheory.norm_residueCard_cpow_neg₂]
  refine ⟨I, ?_, ?_, fun z => ?_⟩
  · have a : (1 - qv x.v ^ (-s.re))⁻¹ ≤ 1 + 2 * qv x.v ^ (-s.re) := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    have := Rr.2
    simp only [one_pow, one_mul, mul_one, pow_one] at this
    rw [abs_of_nonneg (by linarith [Rr.1])]
    linarith
  · have : LocalCoefficients.Loc.TateZetaIntegral ω (integralVectorIndicator 1 x.v) s = LocalHarmonicAnalysis.MirabolicRankinSelberg.QuotientZetaIntegral 0 (tf ω (integralVectorIndicator 1 x.v)) s := by
      simp only [LocalCoefficients.Loc.TateZetaIntegral, LocalHarmonicAnalysis.MirabolicRankinSelberg.QuotientZetaIntegral, tf, SymplecticTransfer.E2.nd, sub_zero]
    rw [this, Z, A]
    simp [eul, Xs]
  · have := nX
    rw [show al ω * Xs x.v s = 1 from (sub_eq_zero.1 z).symm, norm_one] at this
    linarith
theorem tateIntegrand_mul_integral (hr : ∀ u : x.Kˣ, ‖(u : x.K)‖ = 1 → ω u = 1) {κ} (hk : κ ∈ IntegralGLSubgroup x.v (Fin 1)) (g) :
    tf ω (integralVectorIndicator 1 x.v) (g * κ) = tf ω (integralVectorIndicator 1 x.v) g := by
  simp only [tf, integralVectorIndicator, local_gl1_det_mul, map_mul, hr _ (norm_dt_eq_one_of_mem_integral hk), mul_one, pi_norm_const, Units.val_mul, norm_mul, norm_dt_eq_one_of_mem_integral hk]
theorem tateIntegrand_one : tf ω (integralVectorIndicator 1 x.v) 1 = 1 := by
  simp [tf, integralVectorIndicator, dt, pi_norm_const]
theorem tateIntegrand_converges_of_unitary (hc : Continuous ω) (hu : ∀ a, ‖(ω a : ℂ)‖ = 1) (hΦ : Φ ∈ SchwartzBruhatSpace 1 x.v) : Cv (tf ω Φ) := by
  obtain ⟨R, hR⟩ := (hΦ.2.isCompact.isBounded).subset_closedBall 0
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt R (LocalCoefficients.Loc.q1 x)
  obtain ⟨C, hC⟩ := hΦ.2.exists_bound_of_continuous hΦ.1.continuous
  refine ⟨continuous_tateIntegrand hc hΦ.1.continuous, fun u hu g => by rw [BaseChangeAndInduction.GL2ConverseAnalysis.unitriangular_gl_one_eq_one hu, one_mul], M, C, 1, le_rfl, fun μ k hk => ⟨fun n i => ?_, ?_⟩⟩
  · have m : Φ (fun _ => dt (tμ 1 x.v μ * k)) ≠ 0 := fun z => n (by rw [tf, z, mul_zero])
    have := mem_closedBall_zero_iff.1 (hR (subset_tsupport _ m))
    have o := LocalCoefficients.Loc.od_eq_of_norm_eq₂ (x := x) (a := dt (tμ 1 x.v μ * k)) (k := μ 0) (by
        rw [local_gl1_det_mul, Units.val_mul, norm_mul, norm_dt_eq_one_of_mem_integral hk, mul_one, dt_torus_eq_unif_zpow, Units.val_zpow_eq_zpow_val, norm_zpow, SymplecticTransfer.norm_unif]
        simp [_root_.zpow_neg])
    rw [LocalCoefficients.Loc.nrm_c, o] at this
    rw [Subsingleton.elim i 0]
    by_contra l
    exact (hM.trans_le ((zpow_natCast _ M).symm.trans_le (zpow_le_zpow_right₀ (LocalCoefficients.Loc.q1 x).le (by omega)))).not_ge this
  · simp only [tf, norm_mul, hu, one_mul, one_pow, mul_one]
    simpa using hC _
end RankOneDeterminant
end RankOneConverseTate
end SolubleTowers
end
end
section
open NumberField Filter Complex MeasureTheory
open scoped Classical Pointwise Topology
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.RankOneConverseTate
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SolubleTowers.Cv SymmetricPowerDeduction.Loc RankinSelbergTheory
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Loc (cp)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR Xs mN quot_iff poly_ev)
open BaseChangeAndInduction.GL2ConverseAnalysis (fI)
namespace RankOneDeterminant
variable {k : Fld} [NumberField k]
theorem w_cont (D : FiniteSchwartzBruhatData k) (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k) : Continuous (D.w χ v) := (D.cc v).mul (χ.loc_cont v)
theorem norm_local_character_eq_one (D : FiniteSchwartzBruhatData k) {χ : Hecke k} (u : UH χ) (v : AutomorphicTensorProduct.Pl k) (a) : ‖(D.w χ v a : ℂ)‖ = 1 := by
  show ‖((D.c v a * χ.loc v a : ℂˣ) : ℂ)‖ = 1
  rw [Units.val_mul, norm_mul, D.cu v a, χ.loc_apply, u, one_mul]
theorem local_integrand_eq_tateIntegrand (D : FiniteSchwartzBruhatData k) (χ : Hecke k) (s : ℂ) (v : AutomorphicTensorProduct.Pl k) :
    BaseChangeAndInduction.GL2ConverseAnalysis.LocalMellinIntegrand D.H χ (s + 1 / 2) v = fun g => tf (x := ptV k v) (D.w χ v) (D.A v) g * SymplecticTransfer.E2.nd s g := by
  funext g
  simp only [BaseChangeAndInduction.GL2ConverseAnalysis.LocalMellinIntegrand, add_sub_cancel_right]
  exact (by intros; ring : ∀ a b c d : ℂ, a * b * c * d = a * c * b * d) _ _ _ _
theorem H_cont (D : FiniteSchwartzBruhatData k) (v : AutomorphicTensorProduct.Pl k) : Continuous (D.H v) := continuous_tateIntegrand (x := ptV k v) (D.cc v) (D.sb v).1.continuous
theorem aestronglyMeasurable_H (D : FiniteSchwartzBruhatData k) : AeS D.H := D.gd.mono fun v a => by
  have e : D.H v = tf (x := ptV k v) (D.c v) (SymplecticTransfer.integralVectorIndicator 1 v) := by
    funext g; simp only [FiniteSchwartzBruhatData.H, a.1, tf]
  exact ⟨by rw [e]; exact tateIntegrand_one (x := ptV k v), fun κ hκ g => by rw [e]; exact tateIntegrand_mul_integral (x := ptV k v) a.2 hκ g⟩
theorem L_eq (D : FiniteSchwartzBruhatData k) (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k) (z : ℂ) :
    ParameterLFactorInv (l := locOf _) (parameterOfQuasicharacter _ (D.w χ v)) z = (LocalCoefficients.Loc.P0 (D.w χ v)).eval (Xs v z) := by
  rw [LocalCoefficients.Loc.linv (w_cont D χ v), LocalCoefficients.Loc.P0_ev]; rfl
end RankOneDeterminant
open RankOneDeterminant in
theorem eul : Eul := by
  intro k _ D χ E f η ν c u hE C cf
  have G := D.gd.and (LocalCoefficients.BaseChangeRankOne.unr_ae χ)
  have fin := eventually_cofinite.1 G
  refine ⟨fin.toFinset, fun e he => ?_⟩
  set T := fin.toFinset
  have gd : ∀ v ∉ T, ∀ z : ℂ, 2 ≤ z.re →
      Integrable (fun g => tf (x := ptV k v) (D.w χ v) (D.A v) g * SymplecticTransfer.E2.nd z g) (mN 1 v) ∧
      |(∫ g, ‖tf (x := ptV k v) (D.w χ v) (D.A v) g * SymplecticTransfer.E2.nd z g‖ ∂mN 1 v) - 1| ≤ 2 * SymplecticTransfer.qv v ^ (-2 : ℝ) ∧
      LocalCoefficients.Loc.TateZetaIntegral (D.w χ v) (D.A v) z = ((LocalCoefficients.Loc.P0 (D.w χ v)).eval (Xs v z))⁻¹ ∧ (LocalCoefficients.Loc.P0 (D.w χ v)).eval (Xs v z) ≠ 0 := fun v h z hz => by
    obtain ⟨⟨a, b⟩, r⟩ : _ ∧ _ := by_contra fun n => h (fin.mem_toFinset.2 n)
    have hr : ∀ y : (ptV k v).Kˣ, ‖(y : (ptV k v).K)‖ = 1 → D.w χ v y = 1 := fun y hy => by
      show D.c v y * χ.loc v y = 1
      rw [b y hy, r y hy, one_mul]
    rw [a, LocalCoefficients.Loc.P0_ev]
    exact good (x := ptV k v) (w_cont D χ v) (norm_local_character_eq_one D u v) hr hz
  have big : ∀ᶠ s in lR, (2 : ℝ) ≤ s.re := tendsto_comap.eventually_ge_atTop _
  have e1 : ∀ v ∉ T, e v = 1 := fun v h => C4.ext_lR (quot_ent (he v)).1 (differentiable_const 1) (by
    filter_upwards [big, (quot_iff.1 (he v)).2] with s a b
    rw [b, (gd v h s a).2.2.1]; exact inv_mul_cancel₀ (gd v h s a).2.2.2)
  have P1 : ∀ v, LocalCoefficients.Loc.P0 (D.w χ v) ≠ 0 := fun v z => by
    have := congrArg (Polynomial.eval 0) z
    simp [LocalCoefficients.Loc.P0] at this
  refine ⟨e1, ?_⟩
  filter_upwards [big, (eventually_all_finset T).2 fun v _ =>
    (((tateIntegrand_converges_of_unitary (x := ptV k v) (w_cont D χ v) (norm_local_character_eq_one D u v) (D.sb v)).int 0).and (quot_iff.1 (he v)).2).and
      (poly_ev (v := v) (P1 v))] with s a b i
  have FI : ∀ v, intN (BaseChangeAndInduction.GL2ConverseAnalysis.LocalMellinIntegrand D.H χ (s + 1 / 2) v) = LocalCoefficients.Loc.TateZetaIntegral (D.w χ v) (D.A v) s := fun v => by rw [local_integrand_eq_tateIntegrand]; rfl
  have iF : ∀ v, Integrable (BaseChangeAndInduction.GL2ConverseAnalysis.LocalMellinIntegrand D.H χ (s + 1 / 2) v) (mN 1 v) := fun v => by
    rw [local_integrand_eq_tateIntegrand]
    by_cases h : v ∈ T
    · have := (b v h).1.1
      simp only [sub_zero] at this
      exact this
    · exact (gd v h s a).1
  have sm : Summable fun v => (∫ g, ‖BaseChangeAndInduction.GL2ConverseAnalysis.LocalMellinIntegrand D.H χ (s + 1 / 2) v g‖ ∂mN 1 v) - 1 := by
    refine .of_norm_bounded_eventually ((UnitaryConverseTheorem.EulerProductLogSums.sum_q (K := k) (s := 2) one_lt_two).mul_left 2) ?_
    filter_upwards [T.eventually_cofinite_notMem] with v h
    rw [local_integrand_eq_tateIntegrand]; exact (gd v h s a).2.1
  have p : HasProd (fun v => intN (BaseChangeAndInduction.GL2ConverseAnalysis.LocalMellinIntegrand D.H χ (s + 1 / 2) v)) (E s * ∏ v ∈ T, e v s) := by
    have p2 := hasProd_prod_of_ne_finset_one (L := .unconditional _) (s := T) (f := fun v => if v ∈ T then e v s else 1)
      fun v h => if_neg h
    rw [Finset.prod_ite_mem, Finset.inter_self] at p2
    refine ((hE s a).mul p2).congr_fun fun v => ?_
    rw [FI, L_eq]
    by_cases h : v ∈ T
    · have n := (b v h).2
      rw [if_pos h, (b v h).1.2]
      field_simp
    · rw [if_neg h, mul_one, (gd v h s a).2.2.1]
  have Z := BaseChangeAndInduction.GL2ConverseAnalysis.zeta C cf (H_cont D) (aestronglyMeasurable_H D) χ (s + 1 / 2) i iF sm p
  simpa only [add_sub_cancel_right] using Z
end SolubleTowers.RankOneConverseTate
end
end
section
open Complex MeasureTheory FourierTransform
open scoped Real SchwartzMap ComplexConjugate
noncomputable section
namespace SolubleTowers.RankOneConverseTate
namespace SchwartzBruhatLocalData
theorem complex_fourier_eq_fourier_neg_two_mul_conj (Φ : ℂ → ℂ) (y : ℂ) : SolubleTowers.Cv.ComplexFourierTransform Φ y = 𝓕 Φ (-2 * (starRingEnd ℂ) y) := by
  rw [Real.fourier_eq', SolubleTowers.Cv.ComplexFourierTransform]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have e : inner ℝ x (-2 * (starRingEnd ℂ) y) = -(2 * (x * y).re) := by
    simp [Complex.inner, mul_re]; ring
  simp only [e, smul_eq_mul]
  rw [mul_comm]; congr 2; push_cast; ring
theorem fourierTransformRapidDecay_holds : FourierTransformRapidDecay := fun Φ hΦ => by
  obtain ⟨c, s, _⟩ := hΦ
  let f : 𝓢(ℂ, ℂ) := s.toSchwartzMap c
  let g : 𝓢(ℂ, ℂ) := 𝓕 f
  have e : ∀ y, SolubleTowers.Cv.ComplexFourierTransform Φ y = g (-2 * (starRingEnd ℂ) y) := fun y => by
    rw [complex_fourier_eq_fourier_neg_two_mul_conj]; rfl
  refine ⟨?_, fun N => ?_⟩
  · have : SolubleTowers.Cv.ComplexFourierTransform Φ = fun y => g (-2 * (starRingEnd ℂ) y) := funext e
    rw [this]; exact g.continuous.comp (by fun_prop)
  · have e2 : ∀ y : ℂ, ‖-2 * conj y‖ = 2 * ‖y‖ := fun y => by simp
    refine ⟨2 ^ N * ((Finset.Iic (N, 0)).sup (schwartzSeminormFamily ℂ ℂ ℂ)) g, fun y => ?_⟩
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N, 0)) le_rfl le_rfl g (-2 * conj y)
    rw [norm_iteratedFDeriv_zero, ← e, e2] at h
    refine le_trans ?_ h
    show _ ≤ (1 + 2 * ‖y‖) ^ N * ‖SolubleTowers.Cv.ComplexFourierTransform Φ y‖
    rw [mul_comm]
    gcongr
    linarith [norm_nonneg y]
end SchwartzBruhatLocalData
end SolubleTowers.RankOneConverseTate
end
end
section
open NumberField Filter Complex MeasureTheory
open scoped Classical Pointwise Topology
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.RankOneConverseTate
namespace SchwartzBruhatLocalData
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SolubleTowers.Cv SymmetricPowerDeduction.Loc RankinSelbergTheory
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂ continuous_localComponent₂ mem_Kf)
open BaseChangeAndInduction.GL2ConverseAnalysis (sc norm_det_scalar_mul)
open LocalCoefficients.Loc (dt)
theorem A_nhds {K : Type} [NormedField K] {A : (Fin 1 → K) → ℂ} (h1 : IsLocallyConstant A) (h2 : HasCompactSupport A) :
    ∀ᶠ u : Kˣ in 𝓝 1, ∀ t : Fin 1 → K, A (fun i => t i * (u : K)) = A t := by
  have c : Continuous fun p : Kˣ × (Fin 1 → K) => (fun i => p.2 i * (p.1 : K) : Fin 1 → K) :=
    continuous_pi fun i => ((continuous_apply i).comp continuous_snd).mul (Units.continuous_val.comp continuous_fst)
  have lc : IsLocallyConstant fun p : Kˣ × (Fin 1 → K) => (A fun i => p.2 i * (p.1 : K), A p.2) :=
    (h1.comp_continuous c).prodMk (h1.comp_continuous continuous_snd)
  have o : IsOpen {p : Kˣ × (Fin 1 → K) | A (fun i => p.2 i * (p.1 : K)) = A p.2} := lc {q | q.1 = q.2}
  obtain ⟨U, V, hU, hV, sU, sV, hUV⟩ := generalized_tube_lemma isCompact_singleton h2 o (by
    rintro ⟨u, t⟩ ⟨hu, -⟩
    obtain rfl : u = 1 := hu
    show A (fun i => t i * ((1 : Kˣ) : K)) = A t
    simp)
  have m : (1 : Kˣ) ∈ U := sU rfl
  filter_upwards [hU.mem_nhds m, (hU.preimage continuous_inv).mem_nhds (show (1 : Kˣ) ∈ (fun x => x⁻¹) ⁻¹' U by simpa using m)] with u a b t
  by_cases ht : t ∈ tsupport A
  · exact hUV (Set.mk_mem_prod a (sV ht))
  by_cases hs : (fun i => t i * (u : K)) ∈ tsupport A
  · have := @hUV (u⁻¹, fun i => t i * (u : K)) (Set.mk_mem_prod b (sV hs))
    simp only [Set.mem_ofPred_eq, mul_assoc, Units.mul_inv, mul_one] at this
    exact this.symm
  · rw [image_eq_zero_of_notMem_tsupport ht, image_eq_zero_of_notMem_tsupport hs]
variable {k : Fld} [NumberField k] (D : FiniteSchwartzBruhatData k)
theorem one_c (v : AutomorphicTensorProduct.Pl k) (t : (ptV k v).K) : SymplecticTransfer.integralVectorIndicator 1 v (fun _ => t) = if ‖t‖ ≤ 1 then 1 else 0 := by
  show (if ‖(fun _ => t : Fin 1 → AdelicSymplecticBasics.Fv k v)‖ ≤ 1 then (1 : ℂ) else 0) = _
  rw [pi_norm_const]
theorem H_norm (v : AutomorphicTensorProduct.Pl k) (g : GLv (Fin 1) v) : ‖D.H v g‖ = ‖D.A v fun _ => (dt (x := ptV k v) g : (ptV k v).K)‖ := by
  rw [FiniteSchwartzBruhatData.H, norm_mul, D.cu v, one_mul]
theorem H_mul (v : AutomorphicTensorProduct.Pl k) (g h : GLv (Fin 1) v) (c : D.c v (dt (x := ptV k v) h) = 1)
    (e : ∀ t : Fin 1 → (ptV k v).K, D.A v (fun i => t i * (dt (x := ptV k v) h : (ptV k v).K)) = D.A v t) :
    D.H v (g * h) = D.H v g := by
  have hm : dt (x := ptV k v) (g * h) = dt (x := ptV k v) g * dt (x := ptV k v) h :=
    map_mul (Matrix.GeneralLinearGroup.det (n := Fin 1) (R := (ptV k v).K)) g h
  have := e fun _ => (dt (x := ptV k v) g : (ptV k v).K)
  rw [FiniteSchwartzBruhatData.H, FiniteSchwartzBruhatData.H, hm, map_mul, c, mul_one, Units.val_mul]
  exact congrArg _ this
theorem H_nhds (v : AutomorphicTensorProduct.Pl k) : ∀ᶠ h in 𝓝 (1 : GLv (Fin 1) v), ∀ g, D.H v (g * h) = D.H v g := by
  have a : Tendsto (fun h : GLv (Fin 1) v => dt (x := ptV k v) h) (𝓝 1) (𝓝 1) := by
    have := (AutomorphicRepresentationsGL.det_cont (ι := Fin 1) (A := (ptV k v).K)).tendsto (1 : GLv (Fin 1) v)
    have e : Matrix.GeneralLinearGroup.det (1 : GL (Fin 1) (ptV k v).K) = 1 := map_one _
    rw [← e]; exact this
  filter_upwards [AutomorphicRepresentationsGL.ZelevinskyClassification.chi_nhds (x := ptV k v) (ι := Fin 1) (D.cc v), a.eventually (A_nhds (D.sb v).1 (D.sb v).2)] with h c e g
  exact H_mul D v g h c e
theorem H_good : ∀ᶠ v in cofinite, ∀ (g h : GLv (Fin 1) v), ‖((dt (x := ptV k v) h : (ptV k v).Kˣ) : (ptV k v).K)‖ = 1 →
    D.H v (g * h) = D.H v g := by
  filter_upwards [D.gd] with v a g h n
  refine H_mul D v g h (a.2 _ n) fun t => ?_
  have e : (fun i => t i * (dt (x := ptV k v) h : (ptV k v).K) : Fin 1 → (ptV k v).K) = fun _ => t 0 * (dt (x := ptV k v) h : (ptV k v).K) := by
    funext i; rw [Subsingleton.elim i 0]
  have e' : t = fun _ => t 0 := by
    funext i; rw [Subsingleton.elim i 0]
  have n2 : ‖t 0 * (dt (x := ptV k v) h : (ptV k v).K)‖ = ‖t 0‖ := (norm_mul _ _).trans (by rw [n, mul_one])
  rw [a.1, e, one_c, n2, ← one_c, ← e']
theorem H_one : ∀ᶠ v in cofinite, ∀ g : GLv (Fin 1) v, ‖((dt (x := ptV k v) g : (ptV k v).Kˣ) : (ptV k v).K)‖ = 1 → D.H v g = 1 := by
  filter_upwards [D.gd] with v a g n
  rw [FiniteSchwartzBruhatData.H, a.2 _ n, a.1, one_c, n]
  simp
theorem H_bd : ∃ B : AutomorphicTensorProduct.Pl k → ℝ, (∀ v, 1 ≤ B v) ∧ (∀ᶠ v in cofinite, B v = 1) ∧ ∀ v g, ‖D.H v g‖ ≤ B v := by
  choose C hC using fun v => (D.sb v).2.exists_bound_of_continuous (D.sb v).1.continuous
  refine ⟨fun v => if D.A v = SymplecticTransfer.integralVectorIndicator 1 v then 1 else max 1 (C v), fun v => ?_, D.gd.mono fun v a => if_pos a.1, fun v g => ?_⟩
  · beta_reduce; split_ifs
    · exact le_rfl
    · exact le_max_left _ _
  · rw [H_norm]
    beta_reduce; split_ifs with e
    · rw [e]; simp only [SymplecticTransfer.integralVectorIndicator]; split_ifs <;> simp
    · exact (hC v _).trans (le_max_right _ _)
theorem H_sup : ∃ R : AutomorphicTensorProduct.Pl k → ℝ, (∀ v, 0 ≤ R v) ∧ (∀ᶠ v in cofinite, R v ≤ 1) ∧
    ∀ v g, D.H v g ≠ 0 → ‖((dt (x := ptV k v) g : (ptV k v).Kˣ) : (ptV k v).K)‖ ≤ R v := by
  choose C hC using fun v => (D.sb v).2.isCompact.isBounded.exists_norm_le
  refine ⟨fun v => if D.A v = SymplecticTransfer.integralVectorIndicator 1 v then 1 else max 0 (C v), fun v => ?_, D.gd.mono fun v a => (if_pos a.1).le, fun v g h => ?_⟩
  · beta_reduce; split_ifs
    · exact zero_le_one
    · exact le_max_left _ _
  · have h' : D.A v (fun _ => (dt (x := ptV k v) g : (ptV k v).K)) ≠ 0 := fun e => h (by rw [FiniteSchwartzBruhatData.H, e, mul_zero])
    beta_reduce; split_ifs with e
    · rw [e] at h'
      by_contra c
      rw [one_c] at h'
      exact h' (if_neg c)
    · exact ((pi_norm_const (_ : AdelicSymplecticBasics.Fv k v)).symm.trans_le (hC v _ (subset_tsupport _ h'))).trans (le_max_right _ _)
theorem eventually_norm_det_component (x : _root_.RankinSelbergTheory.G k 1) : ∀ᶠ v in cofinite, ‖((dt (x := ptV k v) (cp v x.2) : (ptV k v).Kˣ) : (ptV k v).K)‖ = 1 := by
  filter_upwards [eventually_localComponent_mem_integral₂ x.2] with v h
  exact (SymplecticTransfer.mem_integralGL_iff_norm_det.1 h).2
end SchwartzBruhatLocalData
end SolubleTowers.RankOneConverseTate
end
end
section
open NumberField Filter Complex MeasureTheory
open scoped Classical Pointwise Topology
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.RankOneConverseTate
namespace SchwartzBruhatLocalData
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SolubleTowers.Cv SymmetricPowerDeduction.Loc RankinSelbergTheory
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂ continuous_localComponent₂ mem_Kf)
open BaseChangeAndInduction.GL2ConverseAnalysis (sc norm_det_scalar_mul)
open LocalCoefficients.Loc (dt)
variable {k : Fld} [NumberField k] (D : FiniteSchwartzBruhatData k)
def P (x : _root_.RankinSelbergTheory.G k 1) : ℂ := ∏ᶠ v, D.H v (cp v x.2)
theorem fin_norm {ι : Type} (f : ι → ℂ) (B : ι → ℝ) (h1 : ∀ i, 1 ≤ B i) (hf : (Function.mulSupport f).Finite)
    (hB : (Function.mulSupport B).Finite) (hle : ∀ i, ‖f i‖ ≤ B i) : ‖∏ᶠ i, f i‖ ≤ ∏ᶠ i, B i := by
  rw [finprod_eq_prod_of_mulSupport_subset (s := hf.toFinset ∪ hB.toFinset) f (by simp),
    finprod_eq_prod_of_mulSupport_subset (s := hf.toFinset ∪ hB.toFinset) B (by simp), norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hle i
theorem P_fin (x : _root_.RankinSelbergTheory.G k 1) : (Function.mulSupport fun v => D.H v (cp v x.2)).Finite :=
  eventually_cofinite.1 (((H_one D).and (eventually_norm_det_component x)).mono fun v a => a.1 _ a.2)
theorem P_bd : ∃ M : ℝ, ∀ x, ‖P D x‖ ≤ M := by
  obtain ⟨B, h1, h2, h3⟩ := H_bd D
  exact ⟨_, fun x => fin_norm _ B h1 (P_fin D x) (eventually_cofinite.1 h2) fun v => h3 v _⟩
theorem nat_small (v : AutomorphicTensorProduct.Pl k) (r : ℝ) : ∃ n : ℕ, 0 < n ∧ ‖AdelicSymplecticBasics.toV v (n : k)‖ * r ≤ 1 := by
  have p0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  set p := Ideal.absNorm v.asIdeal with hp
  have hm : ((p : 𝓞 k)) ∈ v.asIdeal := Ideal.absNorm_mem _
  have lt : ‖AdelicSymplecticBasics.toV v (p : k)‖ < 1 := by
    have hv : v.valuation k (p : k) < 1 := by
      have := (v.valuation_lt_one_iff_mem (K := k) (p : 𝓞 k)).2 hm
      simpa using this
    have p1 : (p : k) ≠ 0 := Nat.cast_ne_zero.2 p0
    by_contra c
    have c1 : ‖AdelicSymplecticBasics.toV v ((p : k)⁻¹)‖ ≤ 1 := by
      rw [map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ (not_lt.1 c)
    have c2 := (LocalHarmonicAnalysis.WeilRepresentationPresentation.norm_toV_le_one_iff v _).1 c1
    rw [map_inv₀] at c2
    have v0 : v.valuation k (p : k) ≠ 0 := by simpa using p1
    have := (inv_le_one₀ (zero_lt_iff.2 v0)).1 c2
    exact absurd hv (not_lt.2 this)
  obtain ⟨m, hm'⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (|r| + 1)⁻¹ by positivity) lt
  refine ⟨p ^ m, Nat.pow_pos (Nat.pos_of_ne_zero p0), ?_⟩
  have a0 : (0 : ℝ) < |r| + 1 := by positivity
  rw [Nat.cast_pow, map_pow, norm_pow]
  have : ‖AdelicSymplecticBasics.toV v (p : k)‖ ^ m * (|r| + 1) ≤ 1 := by
    rw [← le_div_iff₀ a0, one_div]; exact hm'.le
  refine le_trans ?_ this
  gcongr
  exact (le_abs_self r).trans (by linarith)
theorem nat_le (v : AutomorphicTensorProduct.Pl k) (n : ℕ) : ‖AdelicSymplecticBasics.toV v (n : k)‖ ≤ 1 := by
  rw [map_natCast]; exact IsUltrametricDist.norm_natCast_le_one _ n
theorem exD (R : AutomorphicTensorProduct.Pl k → ℝ) (R0 : ∀ v, 0 ≤ R v) (h : ∀ᶠ v in cofinite, R v ≤ 1) :
    ∃ N : ℕ, 0 < N ∧ ∀ v, ‖AdelicSymplecticBasics.toV v (N : k)‖ * R v ≤ 1 := by
  choose n n0 hn using fun v => nat_small v (R v)
  have hT : {v | ¬ R v ≤ 1}.Finite := eventually_cofinite.1 h
  refine ⟨∏ v ∈ hT.toFinset, n v, Finset.prod_pos fun v _ => n0 v, fun v => ?_⟩
  have ne : ∀ s : Finset (AutomorphicTensorProduct.Pl k), ‖AdelicSymplecticBasics.toV v ((∏ u ∈ s, n u : ℕ) : k)‖ ≤ 1 := fun s => nat_le v _
  by_cases m : v ∈ hT.toFinset
  · rw [← Finset.mul_prod_erase _ _ m, Nat.cast_mul, map_mul, norm_mul, mul_right_comm]
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (R0 v)) (ne _)).trans (hn v)
  · have : R v ≤ 1 := by simpa using m
    exact mul_le_one₀ (ne _) (R0 v) this
theorem P_sup (x : _root_.RankinSelbergTheory.G k 1) : ∃ N : ℕ, 0 < N ∧ ∀ a : kˣ, P D (sc a * x) ≠ 0 → ∃ o : 𝓞 k, (o : k) = N * a := by
  obtain ⟨R, R0, R1, hR⟩ := H_sup D
  let n : AutomorphicTensorProduct.Pl k → ℝ := fun v => ‖((dt (x := ptV k v) (cp v x.2) : (ptV k v).Kˣ) : (ptV k v).K)‖
  have n0 : ∀ v, 0 < n v := fun v => norm_pos_iff.2 (Units.ne_zero _)
  obtain ⟨N, N0, hN⟩ := exD (fun v => R v * (n v)⁻¹) (fun v => mul_nonneg (R0 v) (inv_nonneg.2 (n0 v).le))
    ((R1.and (eventually_norm_det_component x)).mono fun v a => by
      show R v * (n v)⁻¹ ≤ 1
      rw [show n v = 1 from a.2, inv_one, mul_one]; exact a.1)
  refine ⟨N, N0, fun a ha => ?_⟩
  have key : ∀ v : AutomorphicTensorProduct.Pl k, ‖AdelicSymplecticBasics.toV v ((N : k) * a)‖ ≤ 1 := fun v => by
    have f : D.H v (cp v (sc a * x).2) ≠ 0 := fun e => ha (finprod_eq_zero _ v e (P_fin D _))
    have b := hR v _ f
    have e : ‖((dt (x := ptV k v) (cp v (sc a * x).2) : (ptV k v).Kˣ) : (ptV k v).K)‖ = ‖AdelicSymplecticBasics.toV v (a : k)‖ * n v := norm_det_scalar_mul v a x
    rw [e, ← le_div_iff₀ (n0 v), div_eq_mul_inv] at b
    rw [map_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans (hN v)
  obtain ⟨y, hy⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 k) k ((N : k) * a) fun v => (LocalHarmonicAnalysis.WeilRepresentationPresentation.norm_toV_le_one_iff v _).1 (key v)
  exact ⟨y, hy⟩
theorem P_inv : ∀ᶠ z in 𝓝 (1 : GL (Fin 1) (FiniteAdeles₄ k)), ∀ g : _root_.RankinSelbergTheory.G k 1, P D (g.1, g.2 * z) = P D g := by
  have hT : {v : AutomorphicTensorProduct.Pl k | ¬ ∀ (g h : GLv (Fin 1) v), ‖((dt (x := ptV k v) h : (ptV k v).Kˣ) : (ptV k v).K)‖ = 1 →
    D.H v (g * h) = D.H v g}.Finite := eventually_cofinite.1 (H_good D)
  have a : ∀ᶠ z in 𝓝 (1 : GL (Fin 1) (FiniteAdeles₄ k)), ∀ v ∈ hT.toFinset, ∀ g, D.H v (g * cp v z) = D.H v g :=
    (eventually_all_finset _).2 fun v _ => (continuous_localComponent₂ v).tendsto' _ _ (map_one _) |>.eventually (H_nhds D v)
  filter_upwards [a, LocalHarmonicAnalysis.NumberFieldFlath.Kf_open.mem_nhds (one_mem _)] with z hz hK g
  refine finprod_congr fun v => ?_
  show D.H v (cp v (g.2 * z)) = _
  rw [map_mul]
  by_cases m : v ∈ hT.toFinset
  · exact hz v m _
  · have := (mem_Kf.1 hK) v
    have m' : ∀ (g h : GLv (Fin 1) v), ‖((dt (x := ptV k v) h : (ptV k v).Kˣ) : (ptV k v).K)‖ = 1 → D.H v (g * h) = D.H v g :=
      not_not.1 fun c => m (hT.mem_toFinset.2 c)
    exact m' _ _ (SymplecticTransfer.mem_integralGL_iff_norm_det.1 this).2
end SchwartzBruhatLocalData
end SolubleTowers.RankOneConverseTate
end
end
section
open scoped NumberField Classical Topology WithZeroTopology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter MeasureTheory WithZero
open ClassFieldsTheory.H
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.RankOneConverseTate.Ff
variable {x : Pt} {ψ : AddChar x.K Circle} {f : x.K → ℂ} {a b : ℤ}
def lf (f : x.K → ℂ) : (Fin 1 → x.K) → ℂ := fun z => f (z 0)
structure PS (f : x.K → ℂ) (a b : ℤ) : Prop where
  per : ∀ y h, Valued.v h ≤ exp a → f (y + h) = f y
  sup : ∀ y, f y ≠ 0 → Valued.v y ≤ exp b
  bd : ∀ y, ‖f y‖ ≤ 1
def ft (ψ : AddChar x.K Circle) (f : x.K → ℂ) (y : x.K) : ℂ := ∫ z, f z * ψ (z * y) ∂sd x ψ
theorem translate_mem_schwartzBruhat (h : PS f a b) (t : x.K) : lf (fun z => f (z - t)) ∈ SymplecticTransfer.SchwartzBruhatSpace 1 x.v := by
  constructor
  · refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
    filter_upwards [((open_le x.v a).preimage (((continuous_apply 0).sub continuous_const :
      Continuous fun z : Fin 1 → x.K => z 0 - y 0))).mem_nhds (x := y) (by simp)] with z hz
    have := h.per (y 0 - t) (z 0 - y 0) hz
    simp only [lf]; rw [← this]; congr 1; ring
  · have c : HasCompactSupport (fun z => f (z - t)) := by
      have K := (cpt_le x b).image (continuous_add_const t)
      refine .intro' K K.isClosed fun y hy => by_contra fun e => hy ⟨y - t, h.sup _ e, by ring⟩
    exact c.comp_homeomorph (Homeomorph.funUnique (Fin 1) x.K)
theorem hat_lf_translate_eq_mul_ft (g : GoodPsi x ψ) (f : x.K → ℂ) (t y : x.K) :
    AutomorphicRepresentationsGL.hat ψ (lf fun z => f (z - t)) (fun _ => y) = ψ (t * y) * ft ψ f y := by
  have := (psi'.sd x ψ g).1
  have e : ∀ z, f (z - t) * ψ (z * y) = (ψ (t * y) : ℂ) * (fun w => f w * ψ (w * y)) (z - t) := fun z => by
    simp only
    rw [show z * y = t * y + (z - t) * y by ring, AddChar.map_add_eq_mul, Circle.coe_mul]
    ring
  have := LocalCoefficients.Loc.hat_eq g (fun z => f (z - t)) (fun _ => y)
  refine this.trans ?_
  simp_rw [e]
  rw [integral_const_mul, integral_sub_right_eq_self (fun w => f w * (ψ (w * y) : ℂ)) t]; rfl
theorem valuation_le_of_fourier_ne_zero (g : GoodPsi x ψ) (h : PS f a b) {y : x.K} (hy : ft ψ f y ≠ 0) : Valued.v y ≤ exp (nPsi x ψ - a) := by
  by_contra e
  have := (psi'.sd x ψ g).1
  obtain ⟨z, z1, z2⟩ := psi_ne g
  have y0 : y ≠ 0 := by rintro rfl; simp at e
  have v0 : Valued.v y ≠ 0 := by simpa using y0
  have e1 : exp (nPsi x ψ - a) < exp (log (Valued.v y)) := by rw [exp_log v0]; exact not_le.1 e
  have e2 := exp_lt_exp.1 e1
  refine hy (int_tr (z := z / y) (c := ψ z) (fun w => ?_) z2)
  rw [h.per _ _ ((val_div (exp_log v0).symm z1).trans (exp_le_exp.2 (by omega))), add_mul, div_mul_cancel₀ _ y0,
    AddChar.map_add_eq_mul, Circle.coe_mul]; ring
theorem norm_local_fourier_le (g : GoodPsi x ψ) (h : PS f a b) (y : x.K) : ‖ft ψ f y‖ ≤ (x.q : ℝ) ^ b * (sd x ψ).real x.O := by
  have := (psi'.sd x ψ g).1
  have ib : Integrable (ClassFieldsTheory.H.ind b) (sd x ψ) := (hasLevel_indicator₂ b).int
  have le : ∀ z, ‖f z * ψ (z * y)‖ ≤ ‖(ClassFieldsTheory.H.ind b z : ℂ)‖ := fun z => by
    rw [norm_mul, Circle.norm_coe, mul_one]
    by_cases hz : f z = 0
    · simp [hz]
    · simpa [ClassFieldsTheory.H.ind, h.sup z hz] using h.bd z
  refine (norm_integral_le_of_norm_le ib.norm (ae_of_all _ le)).trans (le_of_eq ?_)
  have e : ((∫ z, ‖(ClassFieldsTheory.H.ind b z : ℂ)‖ ∂sd x ψ : ℝ) : ℂ) = ∫ z, ClassFieldsTheory.H.ind b z ∂sd x ψ := by
    rw [← integral_complex_ofReal]
    congr 1; funext z; unfold ClassFieldsTheory.H.ind; split_ifs <;> simp
  rw [int_ind] at e
  exact Complex.ofReal_injective (by push_cast; exact e)
theorem ps_ind (m : ℤ) : PS (ClassFieldsTheory.H.ind (x := x) m) m m :=
  ⟨fun y h hh => by simp only [ClassFieldsTheory.H.ind, add_le_iff hh], fun y hy => by_contra fun e => hy (if_neg e),
    fun y => by unfold ClassFieldsTheory.H.ind; split_ifs <;> simp⟩
theorem ps_sh {χ : x.Kˣ →* ℂˣ} (hχ : Continuous χ) (hu : ∀ a, ‖(χ a : ℂ)‖ = 1) :
    PS (fun z => sh χ 0 (z + 1)) (-(cond x χ + 1)) 0 := by
  refine ⟨fun y h hh => ?_, fun y hy => ?_, fun y => ?_⟩
  · show sh χ 0 (y + h + 1) = sh χ 0 (y + 1)
    rw [add_right_comm]
    exact sh_add ((tr_cond hχ).mono (n := cond x χ + 1) (by omega)) (by omega) _ (by simpa using hh)
  · have : Valued.v (y + 1) = exp 0 := by_contra fun e => hy (if_neg e)
    have := Valuation.map_sub_le (v := Valued.v) (x := y + 1) (y := 1) (g := exp 0) this.le (by simp)
    simpa using this
  · simp only [sh]; split_ifs
    · unfold cz; split_ifs <;> simp [hu]
    · simp
theorem lf_indicator_eq : lf (ClassFieldsTheory.H.ind (x := x) 0) = SymplecticTransfer.integralVectorIndicator 1 x.v := by
  funext z
  have : ‖z‖ ≤ 1 ↔ Valued.v (z 0) ≤ exp 0 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_one, ← LocalCoefficients.Loc.k, zpow_zero]
  simp only [lf, ClassFieldsTheory.H.ind, SymplecticTransfer.integralVectorIndicator, this]
theorem unr (h : nPsi x (psi x) = 0) : SymplecticTransfer.Unram x.v (psi x) := by
  obtain ⟨z, z1, z2⟩ := psi_ne (psi_good x)
  refine ⟨fun y hy => psi_one (psi_good x) ?_, z, ?_, fun e => z2 (by simp [e])⟩
  · rw [h]; exact (LocalCoefficients.Loc.k y 0).1 (by simpa using hy)
  · rw [h] at z1; simpa using (LocalCoefficients.Loc.k z 1).2 (by simpa using z1)
end SolubleTowers.RankOneConverseTate.Ff
end
end
section
open NumberField Filter Complex MeasureTheory
open scoped Classical Pointwise Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.RankOneConverseTate.Ff
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SolubleTowers.Cv SymmetricPowerDeduction.Loc RankinSelbergTheory
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Loc (cp)
open BaseChangeAndInduction.GL2ConverseAnalysis (fA en sc cg)
variable {K : Fld} [NumberField K]
theorem det_scalar_finite_place (v : AutomorphicTensorProduct.Pl K) (a : Kˣ) : LocalCoefficients.Loc.dt (x := ptV K v) (cp v (sc a).2) = un v a :=
  Units.ext (by simp [LocalCoefficients.Loc.dt, sc, un, rationalToAdelicGL₄, Matrix.det_fin_one]; rfl)
theorem entry_scalar_eq_complexPlaceEmbedding (w : CP K) (a : Kˣ) : en ((sc a).1.2 w) = complexPlaceEmbedding w (a : K) := by
  simp [en, sc, rationalToAdelicGL₄, complexPlaceEmbedding]
theorem adelic_integrand_scalar_eq_prod (X : FiniteSchwartzBruhatData K) (F : CP K → ℂ → ℂ) (a : Kˣ) : IdelicSchwartzBruhatFunction X F (sc a) =
    (∏ w, F w (complexPlaceEmbedding w (a : K))) * ∏ᶠ v, (X.c v (un v a) : ℂ) * X.A v fun _ => (un v a : (ptV K v).K) := by
  simp only [IdelicSchwartzBruhatFunction, pW, fA, FiniteSchwartzBruhatData.H, det_scalar_finite_place, entry_scalar_eq_complexPlaceEmbedding]
  simp
theorem chi_inf (ω : Hecke K) (f : CP K → ℂˣ) : ω.χ ((1, f), 1) = ∏ w, ω.co w (f w) := by
  simp only [Hecke.co, MonoidHom.comp_apply]
  rw [← map_prod, ← map_prod, ← map_prod]
  refine congrArg ω.χ (Prod.ext (Prod.ext rfl ?_) rfl)
  exact (Finset.univ_prod_mulSingle f).symm
theorem hecke (tc : IsTotallyComplex K) (ω : Hecke K) (a : Kˣ) :
    (∏ w, (ω.co w (Units.map (coE w).toMonoidHom a) : ℂ)) * ∏ᶠ v, (lch ω v (un v a) : ℂ) = 1 := by
  have h := BaseChangeAndInduction.GL2ConverseAnalysis.chi_fac ω (sc a)
  have e0 : adelicDet (sc a) = principalIdele₂ K a := by
    rw [sc, adelicDet_rational]; congr 1; ext; simp
  rw [e0, ω.triv] at h
  have e1 : (ω.χ (adelicDet (((sc a).1, 1) : _root_.RankinSelbergTheory.G K 1)) : ℂ) = ∏ w, (ω.co w (Units.map (coE w).toMonoidHom a) : ℂ) := by
    have : IsEmpty (RP K) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
    have e : adelicDet (((sc a).1, 1) : _root_.RankinSelbergTheory.G K 1) = ((1, fun w => Units.map (coE w).toMonoidHom a), 1) :=
      Prod.ext (Prod.ext (funext fun w => isEmptyElim w) (funext fun w => Units.ext (by simp [adelicDet, sc, rationalToAdelicGL₄]))) (by simp [adelicDet])
    rw [e, chi_inf, Units.coe_prod]
  have e2 : ∀ v, cg ω v (cp v (sc a).2) = (lch ω v (un v a) : ℂ) := fun v => by
    show ((ω.loc v (LocalCoefficients.Loc.dt (x := ptV K v) (cp v (sc a).2)) : ℂˣ) : ℂ) = _
    rw [det_scalar_finite_place]; rfl
  simp only [e2, e1] at h
  simpa using h.symm
theorem wI_complexEmbedding_eq_co (ω : Hecke K) (w : CP K) (a : Kˣ) : wI ω w (complexPlaceEmbedding w (a : K)) = ω.co w (Units.map (coE w).toMonoidHom a) := by
  have h : complexPlaceEmbedding w (a : K) ≠ 0 := by simp [complexPlaceEmbedding]
  rw [wI, dif_neg h]; congr 2; exact Units.ext rfl
theorem norm_eq_one {x : Pt} {y : x.K} : ‖y‖ = 1 ↔ Valued.v y = 1 := by
  by_cases z : y = 0
  · simp [z]
  · have v0 : Valued.v y ≠ 0 := by simpa using z
    have a := SymplecticTransfer.norm_of_val x.v (WithZero.exp_log v0).symm
    rw [a]
    constructor
    · intro h
      have := zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ x.v) (LocalCoefficients.Loc.q1 x).ne' (h.trans (zpow_zero _).symm)
      rw [← WithZero.exp_log v0, this]; rfl
    · intro h; rw [h, WithZero.log_one, zpow_zero]
open ClassFieldsTheory.H (al sh)
def lgN (N : K) (v : AutomorphicTensorProduct.Pl K) : ℤ := WithZero.log (Valued.v (al v N))
theorem exp_logValuation_eq_valuation {N : K} (h : N ≠ 0) (v : AutomorphicTensorProduct.Pl K) : WithZero.exp (lgN N v) = Valued.v (al v N) :=
  WithZero.exp_log (by simpa using h)
def LocalTestFunction (D : SolubleTowers.Cv.D1 K) (N : K) (v : AutomorphicTensorProduct.Pl K) : (ptV K v).K → ℂ :=
  if v ∈ D.U then fun z => sh (lch D.lam v) 0 (z + 1) else ClassFieldsTheory.H.ind (lgN N v)
def aa (D : SolubleTowers.Cv.D1 K) (N : K) (v : AutomorphicTensorProduct.Pl K) : ℤ := if v ∈ D.U then -(WeilDeligneTheory.cond (ptV K v) (lch D.lam v) + 1) else lgN N v
def tv (D : SolubleTowers.Cv.D1 K) (r : K) (v : AutomorphicTensorProduct.Pl K) : (ptV K v).K := if v ∈ D.U then 1 else al v r
def AA (D : SolubleTowers.Cv.D1 K) (N r : K) (v : AutomorphicTensorProduct.Pl K) : (Fin 1 → (ptV K v).K) → ℂ := lf fun z => LocalTestFunction D N v (z - tv D r v)
theorem lam_n (D : SolubleTowers.Cv.D1 K) (v : AutomorphicTensorProduct.Pl K) (a) : ‖(lch D.lam v a : ℂ)‖ = 1 := by
  show ‖((D.lam.loc v a : ℂˣ) : ℂ)‖ = 1
  rw [Hecke.loc_apply]; exact D.fin.2 _
variable (D : SolubleTowers.Cv.D1 K) {N r : K}
theorem ps_Fz (hU : ∀ u ∈ D.U, Valued.v (al u N) = 1) (v : AutomorphicTensorProduct.Pl K) : PS (LocalTestFunction D N v) (aa D N v) (lgN N v) := by
  by_cases h : v ∈ D.U
  · have := ps_sh (x := ptV K v) (D.lam.loc_cont v) (lam_n D v)
    simp only [LocalTestFunction, aa, lgN, if_pos h, hU v h, WithZero.log_one]; exact this
  · simpa only [LocalTestFunction, aa, if_neg h] using ps_ind (lgN N v)
theorem local_function_eq_indicator_integers (hN : N ≠ 0) {v : AutomorphicTensorProduct.Pl K} (h : v ∉ D.U) (h1 : Valued.v (al v N) = 1) (h2 : Valued.v (al v r) ≤ 1) :
    AA D N r v = SymplecticTransfer.integralVectorIndicator 1 v := by
  have e : lgN N v = 0 := by rw [lgN, h1, WithZero.log_one]
  refine Eq.trans ?_ (lf_indicator_eq (x := ptV K v))
  funext z
  show LocalTestFunction D N v (z 0 - tv D r v) = ClassFieldsTheory.H.ind 0 (z 0)
  simp only [LocalTestFunction, tv, if_neg h, e, ClassFieldsTheory.H.ind, sub_eq_add_neg]
  exact if_congr (ClassFieldsTheory.H.add_le_iff (h := -al v r) (by simpa using h2)) rfl rfl
theorem ev_good (hN : N ≠ 0) (r : K) : ∀ᶠ v in cofinite, v ∉ D.U ∧ Valued.v (al v N) = 1 ∧ Valued.v (al v r) ≤ 1 ∧
    nPsi (ptV K v) (psi (ptV K v)) = 0 ∧ ∀ y : (ptV K v).Kˣ, ‖(y : (ptV K v).K)‖ = 1 → D.χ v y = 1 := by
  filter_upwards [D.U.eventually_cofinite_notMem, WeilDeligneTheory.F.val_one_ae hN, ClassFieldsTheory.H.valuation_toCompletion_eventually_le_one r, psi'.ae K, D.unr] with v a b c d e
  exact ⟨a, (ClassFieldsTheory.H.valuation_toCompletion v N).trans b, c, d, e⟩
def FinitePlacesSchwartzBruhatData (hN : N ≠ 0) (hU : ∀ u ∈ D.U, Valued.v (al u N) = 1) (r : K) : FiniteSchwartzBruhatData K where
  A := AA D N r
  c := D.χ
  sb v := translate_mem_schwartzBruhat (ps_Fz D hU v) _
  cc v := (D.loc v).1
  cu v := (D.loc v).2.1
  gd := (ev_good D hN r).mono fun v h => ⟨local_function_eq_indicator_integers D hN h.1 h.2.1 h.2.2.1, h.2.2.2.2⟩
theorem inv_u {x : Pt} {c : Chr x} (h : IsUnitaryLocalCharacter c) : IsUnitaryLocalCharacter (c⁻¹) := fun z => by simp [h z]
def XD' (hN : N ≠ 0) (hU : ∀ u ∈ D.U, Valued.v (al u N) = 1) (r : K) : FiniteSchwartzBruhatData K where
  A v := hat (ψv v) (AA D N r v)
  c v := (D.χ v)⁻¹
  sb v := RankinSelbergTheory.fourier_mem_schwartzBruhat (WeilDeligneTheory.F.psi_good _).1 (WeilDeligneTheory.F.psi_good _).2 (translate_mem_schwartzBruhat (ps_Fz D hU v) _)
  cc v := by
    have := (D.loc v).1
    exact this.inv
  cu v := inv_u (D.loc v).2.1
  gd := (ev_good D hN r).mono fun v h => ⟨by
    rw [local_function_eq_indicator_integers D hN h.1 h.2.1 h.2.2.1]; exact RankinSelbergTheory.hat_one (unr h.2.2.2.1), fun y hy => by simp [h.2.2.2.2 y hy]⟩
end SolubleTowers.RankOneConverseTate.Ff
end
end
section
open NumberField Filter Complex MeasureTheory
open scoped Classical Pointwise Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.RankOneConverseTate.Ff
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SolubleTowers.Cv SymmetricPowerDeduction.Loc RankinSelbergTheory
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Loc (cp)
open BaseChangeAndInduction.GL2ConverseAnalysis (fA en sc cg)
open ClassFieldsTheory.H (al sh)
variable {K : Fld} [NumberField K] (D : SolubleTowers.Cv.D1 K) {N r : K}
theorem coe_local_unit_eq (v : AutomorphicTensorProduct.Pl K) (a : Kˣ) : (un v a : (ptV K v).K) = al v a := rfl
theorem norm_local_unit_eq_one {v : AutomorphicTensorProduct.Pl K} {a : Kˣ} (h : Valued.v (al v (a : K)) = 1) : ‖(un v a : (ptV K v).K)‖ = 1 := norm_eq_one.2 h
theorem indicator_integers_eq_one {x : Pt} {y : x.K} (h : Valued.v y ≤ 1) : SymplecticTransfer.integralVectorIndicator 1 x.v (fun _ => y) = 1 := by
  rw [← lf_indicator_eq]; exact if_pos (by simpa using h)
theorem A_out (hN : N ≠ 0) {v : AutomorphicTensorProduct.Pl K} (h : v ∉ D.U) (a : Kˣ) : AA D N r v (fun _ => un v a) =
    if Valued.v (al v ((a : K) - r)) ≤ Valued.v (al v N) then 1 else 0 := by
  show LocalTestFunction D N v ((un v a : (ptV K v).K) - tv D r v) = _
  simp only [LocalTestFunction, tv, if_neg h, ClassFieldsTheory.H.ind, exp_logValuation_eq_valuation hN, coe_local_unit_eq, map_sub]
theorem A_in {v : AutomorphicTensorProduct.Pl K} (h : v ∈ D.U) (a : Kˣ) : AA D N r v (fun _ => un v a) =
    if Valued.v (al v (a : K)) = 1 then (((lch D.lam v (un v a))⁻¹ : ℂˣ) : ℂ) else 0 := by
  show LocalTestFunction D N v ((un v a : (ptV K v).K) - tv D r v) = _
  simp only [LocalTestFunction, tv, if_pos h, sub_add_cancel, ClassFieldsTheory.H.sh, WithZero.exp_zero, Units.val_inv_eq_inv_val]
  exact if_congr Iff.rfl (ClassFieldsTheory.H.invCharacterExtendZero_coe (χ := lch D.lam v) (un v a)) rfl
theorem ae_unit (a : Kˣ) : ∀ᶠ v in cofinite, Valued.v (al v (a : K)) = 1 :=
  (WeilDeligneTheory.F.val_one_ae a.ne_zero).mono fun v h => (ClassFieldsTheory.H.valuation_toCompletion v _).trans h
theorem fin_X (hN : N ≠ 0) (a : Kˣ) : (Function.mulSupport fun v => (D.χ v (un v a) : ℂ) * AA D N r v (fun _ => un v a)).Finite := by
  refine eventually_cofinite.1 (((ev_good D hN r).and (ae_unit a)).mono fun v h => ?_)
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := h
  show (D.χ v (un v a) : ℂ) * AA D N r v (fun _ => un v a) = 1
  rw [local_function_eq_indicator_integers D hN h1 h2 h3, h5 _ (norm_local_unit_eq_one h6)]
  exact (congrArg (· * _) Units.val_one).trans ((one_mul _).trans (indicator_integers_eq_one (x := ptV K v) h6.le))
theorem fin_c (a : Kˣ) : (Function.mulSupport fun v => (D.χ v (un v a) : ℂ)).Finite := by
  refine eventually_cofinite.1 ((D.unr.and (ae_unit a)).mono fun v h => ?_)
  show (D.χ v (un v a) : ℂ) = 1
  rw [h.1 _ (norm_local_unit_eq_one h.2)]; rfl
theorem fin_o (ω : Hecke K) (a : Kˣ) : (Function.mulSupport fun v => (lch ω v (un v a) : ℂ)).Finite := by
  refine eventually_cofinite.1 (((LocalCoefficients.BaseChangeRankOne.unr_ae ω).and (ae_unit a)).mono fun v h => ?_)
  show (lch ω v (un v a) : ℂ) = 1
  exact congrArg Units.val (h.1 _ (norm_local_unit_eq_one h.2))
def InSummationSet (D : SolubleTowers.Cv.D1 K) (N r : K) (a : Kˣ) : Prop := (∀ u ∈ D.U, nr u (a : K) = 1) ∧ ∀ v ∉ D.U, nr v ((a : K) - r) ≤ nr v N
theorem nr_one {v : AutomorphicTensorProduct.Pl K} {b : K} : nr v b = 1 ↔ Valued.v (al v b) = 1 := norm_eq_one (x := ptV K v)
theorem nr_le (hN : N ≠ 0) {v : AutomorphicTensorProduct.Pl K} {b : K} : nr v b ≤ nr v N ↔ Valued.v (al v b) ≤ Valued.v (al v N) := by
  have e : nr v N = SymplecticTransfer.qv v ^ lgN N v := SymplecticTransfer.norm_of_val v (exp_logValuation_eq_valuation hN v).symm
  rw [e, ← exp_logValuation_eq_valuation hN]
  exact LocalCoefficients.Loc.k (x := ptV K v) _ _
theorem integrand_eq_zero_of_not_inSummationSet (hN : N ≠ 0) (hU : ∀ u ∈ D.U, Valued.v (al u N) = 1) (F : CP K → ℂ → ℂ) {a : Kˣ} (ha : ¬ InSummationSet D N r a) :
    IdelicSchwartzBruhatFunction (FinitePlacesSchwartzBruhatData D hN hU r) F (sc a) = 0 := by
  rw [adelic_integrand_scalar_eq_prod]
  have key : ∃ v, AA D N r v (fun _ => un v a) = 0 := by
    by_contra! H
    refine ha ⟨fun u hu => nr_one.2 (by_contra fun e => H u ?_), fun v hv => (nr_le hN).2 (by_contra fun e => H v ?_)⟩
    · rw [A_in D hu, if_neg e]
    · rw [A_out D hN hv, if_neg e]
  obtain ⟨v, hv⟩ := key
  refine mul_eq_zero_of_right _ (finprod_eq_zero _ v ?_ (fin_X D hN a))
  show (D.χ v (un v a) : ℂ) * AA D N r v (fun _ => un v a) = 0
  rw [hv, mul_zero]
theorem prod_X (hN : N ≠ 0) {a : Kˣ} (ha : InSummationSet D N r a) : ∏ᶠ v, (D.χ v (un v a) : ℂ) * AA D N r v (fun _ => un v a) =
    (∏ᶠ v, (D.χ v (un v a) : ℂ)) * ∏ u ∈ D.U, (((lch D.lam u (un u a))⁻¹ : ℂˣ) : ℂ) := by
  have e : ∀ v, AA D N r v (fun _ => un v a) = if v ∈ D.U then (((lch D.lam v (un v a))⁻¹ : ℂˣ) : ℂ) else 1 := fun v => by
    by_cases h : v ∈ D.U
    · rw [A_in D h, if_pos (nr_one.1 (ha.1 v h)), if_pos h]
    · rw [A_out D hN h, if_pos ((nr_le hN).1 (ha.2 v h)), if_neg h]
  have sub : Function.mulSupport (fun v => if v ∈ D.U then (((lch D.lam v (un v a))⁻¹ : ℂˣ) : ℂ) else 1) ⊆ D.U := fun v hv =>
    by_contra fun n => hv (if_neg n)
  simp only [e]
  rw [finprod_mul_distrib (fin_c D a) (D.U.finite_toSet.subset sub), finprod_eq_prod_of_mulSupport_subset _ sub]
  exact congrArg _ (Finset.prod_congr rfl fun u hu => if_pos hu)
theorem val_eq' (a : Kˣ) : D.val a = (∏ w, wI D.ω w (complexPlaceEmbedding w (a : K))) * ∏ᶠ v, (D.χ v (un v a) : ℂ) := by
  have h := hecke D.tc D.ω a
  have e : ∀ v, (((D.χ v / lch D.ω v) (un v a) : ℂˣ) : ℂ) = (D.χ v (un v a) : ℂ) * (lch D.ω v (un v a) : ℂ)⁻¹ := fun v => by
    simp [div_eq_mul_inv]
  have f2 : (Function.mulSupport fun v => (lch D.ω v (un v a) : ℂ)⁻¹).Finite := (fin_o D.ω a).subset fun v hv n => hv (by simp [n])
  simp only [wI_complexEmbedding_eq_co]
  rw [SolubleTowers.Cv.D1.val]
  simp only [e]
  rw [finprod_mul_distrib (fin_c D a) f2, finprod_inv_distrib, inv_eq_of_mul_eq_one_left h, mul_comm]
theorem integrand_scalar_term_eq_prod (hN : N ≠ 0) (hU : ∀ u ∈ D.U, Valued.v (al u N) = 1) (Φ : CP K → ℂ → ℂ) {a : Kˣ} (ha : InSummationSet D N r a) :
    IdelicSchwartzBruhatFunction (FinitePlacesSchwartzBruhatData D hN hU r) (fun w x => Φ w x * wI D.ω w x) (sc a) =
      (∏ w, Φ w (complexPlaceEmbedding w (a : K))) * D.val a * ∏ u ∈ D.U, ((lch D.lam u (un u a))⁻¹ : ℂˣ) := by
  rw [adelic_integrand_scalar_eq_prod]
  have := prod_X D (r := r) hN ha
  refine (congrArg _ this).trans ?_
  rw [val_eq', Finset.prod_mul_distrib, Units.coe_prod]; ring
end SolubleTowers.RankOneConverseTate.Ff
end
end
section
open NumberField Filter Complex MeasureTheory
open scoped Classical Pointwise Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.RankOneConverseTate.Ff
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SolubleTowers.Cv SymmetricPowerDeduction.Loc RankinSelbergTheory
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Loc (cp)
open BaseChangeAndInduction.GL2ConverseAnalysis (fA en sc cg)
open ClassFieldsTheory.H (al sh ps)
variable {K : Fld} [NumberField K] (D : SolubleTowers.Cv.D1 K) {N r : K}
def GG (D : SolubleTowers.Cv.D1 K) (N : K) (v : AutomorphicTensorProduct.Pl K) (y : (ptV K v).K) : ℂ := ft (ψv v) (LocalTestFunction D N v) y
theorem A'_eq (r : K) (v : AutomorphicTensorProduct.Pl K) (y : (ptV K v).K) :
    hat (ψv v) (AA D N r v) (fun _ => y) = (ψv v (tv D r v * y) : ℂ) * GG D N v y :=
  hat_lf_translate_eq_mul_ft (WeilDeligneTheory.F.psi_good _) _ _ y
theorem G_ne (hU : ∀ u ∈ D.U, Valued.v (al u N) = 1) {v : AutomorphicTensorProduct.Pl K} {y : (ptV K v).K} (h : GG D N v y ≠ 0) :
    Valued.v y ≤ WithZero.exp (nPsi _ (ψv v) - aa D N v) := valuation_le_of_fourier_ne_zero (WeilDeligneTheory.F.psi_good _) (ps_Fz D hU v) h
theorem G_bd (hN : N ≠ 0) (hU : ∀ u ∈ D.U, Valued.v (al u N) = 1) (v : AutomorphicTensorProduct.Pl K) (y : (ptV K v).K) :
    ‖GG D N v y‖ ≤ nr v N * ClassFieldsTheory.H.vol v := by
  have e : nr v N = SymplecticTransfer.qv v ^ lgN N v := SymplecticTransfer.norm_of_val v (exp_logValuation_eq_valuation hN v).symm
  have q : SymplecticTransfer.qv v = ((ptV K v).q : ℝ) := (ClassFieldsTheory.H.residueCard_cast_eq (ptV K v)).symm
  rw [e, q]
  exact norm_local_fourier_le (WeilDeligneTheory.F.psi_good _) (ps_Fz D hU v) y
theorem G_one {v : AutomorphicTensorProduct.Pl K} {y : (ptV K v).K} (h : v ∉ D.U) (h1 : Valued.v (al v N) = 1) (h2 : nPsi (ptV K v) (psi (ptV K v)) = 0)
    (h3 : Valued.v y ≤ 1) : GG D N v y = 1 := by
  have e : lgN N v = 0 := by rw [lgN, h1, WithZero.log_one]
  have a := LocalCoefficients.Loc.hat_eq (WeilDeligneTheory.F.psi_good (ptV K v)) (ClassFieldsTheory.H.ind 0) (fun _ => y)
  have b : hat (ψv v) (SymplecticTransfer.integralVectorIndicator 1 v) = SymplecticTransfer.integralVectorIndicator 1 v := RankinSelbergTheory.hat_one (unr h2)
  have c := congrFun b (fun _ => y)
  have d : LocalTestFunction D N v = ClassFieldsTheory.H.ind 0 := by simp only [LocalTestFunction, if_neg h, e]
  rw [GG, d]
  refine a.symm.trans ?_
  have l := lf_indicator_eq (x := ptV K v)
  refine (congrArg (fun f => hat (ψv v) f fun _ => y) l).trans (c.trans (indicator_integers_eq_one (x := ptV K v) h3))
theorem psi_r (hU : ∀ u ∈ D.U, Valued.v (al u N) = 1) {k : ℕ} (hk : ∀ u ∈ D.U, WeilDeligneTheory.cond (ptV K u) (lch D.lam u) + 1 ≤ k) (r : Kˣ)
    (hr : ∀ u ∈ D.U, nr u ((r : K) - 1) ≤ (SymplecticTransfer.qv u)⁻¹ ^ k) (v : AutomorphicTensorProduct.Pl K) (y : (ptV K v).K) :
    (ψv v (tv D r v * y) : ℂ) * GG D N v y = (ψv v (al v r * y) : ℂ) * GG D N v y := by
  by_cases h : v ∈ D.U
  · by_cases g : GG D N v y = 0
    · simp [g]
    have a := G_ne D hU g
    have c : Valued.v (al v ((r : K) - 1)) ≤ WithZero.exp (-(k : ℤ)) := (LocalCoefficients.Loc.k (x := ptV K v) _ _).1 (by
      refine (hr v h).trans (le_of_eq ?_)
      rw [zpow_neg, zpow_natCast, inv_pow]; rfl)
    have t : Valued.v (al v ((r : K) - 1) * y) ≤ WithZero.exp (nPsi _ (ψv v)) := ClassFieldsTheory.H.mul_le_exp c a (by
      have := hk v h
      simp only [aa, if_pos h]
      omega)
    have b : ψv v (al v ((r : K) - 1) * y) = 1 := ClassFieldsTheory.H.psi_one (WeilDeligneTheory.F.psi_good _) t
    have e : al v (r : K) * y = tv D r v * y + al v ((r : K) - 1) * y := by
      simp only [tv, if_pos h, map_sub, map_one]; ring
    rw [e, AddChar.map_add_eq_mul, b, mul_one]
  · simp only [tv, if_neg h]
end SolubleTowers.RankOneConverseTate.Ff
end
end
section
open NumberField Filter Complex MeasureTheory
open scoped Classical Pointwise Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.RankOneConverseTate.Ff
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SolubleTowers.Cv SymmetricPowerDeduction.Loc RankinSelbergTheory
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Loc (cp)
open BaseChangeAndInduction.GL2ConverseAnalysis (fA en sc cg)
open ClassFieldsTheory.H (al sh ps)
variable {K : Fld} [NumberField K] (D : SolubleTowers.Cv.D1 K) {N r : K}
theorem tr_eq (tc : IsTotallyComplex K) (q : K) : ((Algebra.trace ℚ K q : ℚ) : ℝ) = ∑ w : CP K, (2 * (complexPlaceEmbedding w q).re : ℝ) := by
  have : IsEmpty (RP K) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  rw [← ClassFieldsTheory.Th.tr_emb]
  unfold ClassFieldsTheory.Th.tr
  rw [Finset.sum_of_isEmpty, zero_add]
  exact Finset.sum_congr (by ext; simp) fun w _ => rfl
theorem eT_eq (tc : IsTotallyComplex K) (q : K) : ((WeilDeligneTheory.F.eT q : Circle) : ℂ) =
    cexp (2 * Real.pi * I * ((-1 : ℤˣ) : ℤ) * ∑ w, (2 * (complexPlaceEmbedding w q).re : ℝ)) := by
  show ((Circle.exp (-(2 * Real.pi * (Algebra.trace ℚ K q : ℚ))) : Circle) : ℂ) = _
  rw [Circle.coe_exp, tr_eq tc]
  congr 1; push_cast; ring
theorem fin_psi (q : K) : (Function.mulSupport fun v : AutomorphicTensorProduct.Pl K => (ψv v (al v q) : ℂ)).Finite := by
  refine eventually_cofinite.1 ((ClassFieldsTheory.H.valuation_toCompletion_eventually_le_one q).mono fun v h => ?_)
  show (ψv v (al v q) : ℂ) = 1
  rw [show ψv v (al v q) = 1 from ClassFieldsTheory.H.ps_int h]; rfl
theorem prod_psi (q : K) : ∏ᶠ v : AutomorphicTensorProduct.Pl K, (ψv v (al v q) : ℂ) = (WeilDeligneTheory.F.eT q : Circle) := by
  obtain ⟨T, hT⟩ := ClassFieldsTheory.H.ex_fin (ClassFieldsTheory.H.valuation_toCompletion_eventually_le_one (k := K) q)
  rw [finprod_eq_prod_of_mulSupport_subset (s := T) _ fun v hv => by_contra fun n => hv (by
    show (ψv v (al v q) : ℂ) = 1
    rw [show ψv v (al v q) = 1 from ClassFieldsTheory.H.ps_int (hT v n)]; rfl), ClassFieldsTheory.H.eT_prod T q hT]
  exact (map_prod Circle.coeHom _ _).symm
def LocalTransformProduct (D : SolubleTowers.Cv.D1 K) (N : K) (a : Kˣ) : ℂ := ∏ᶠ v, ((((D.χ v)⁻¹ (un v a) : ℂˣ)) : ℂ) * GG D N v (un v a)
theorem fin_G (hN : N ≠ 0) (a : Kˣ) :
    (Function.mulSupport fun v => ((((D.χ v)⁻¹ (un v a) : ℂˣ)) : ℂ) * GG D N v (un v a)).Finite := by
  refine eventually_cofinite.1 (((ev_good D hN 0).and (ae_unit a)).mono fun v h => ?_)
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := h
  show ((((D.χ v)⁻¹ (un v a) : ℂˣ)) : ℂ) * GG D N v (un v a) = 1
  rw [G_one D (y := (un v a : (ptV K v).K)) h1 h2 h4 h6.le, MonoidHom.inv_apply, h5 _ (norm_local_unit_eq_one h6)]; simp
theorem fourier_integrand_scalar_term_eq_prod (hN : N ≠ 0) (hU : ∀ u ∈ D.U, Valued.v (al u N) = 1) {k : ℕ}
    (hk : ∀ u ∈ D.U, WeilDeligneTheory.cond (ptV K u) (lch D.lam u) + 1 ≤ k) (r : Kˣ)
    (hr : ∀ u ∈ D.U, nr u ((r : K) - 1) ≤ (SymplecticTransfer.qv u)⁻¹ ^ k) (Φ : CP K → ℂ → ℂ) (a : Kˣ) :
    IdelicSchwartzBruhatFunction (XD' D hN hU r) (fun w x => ComplexFourierTransform (Φ w) x * (wI D.ω w x)⁻¹) (sc a) =
      (∏ w, ComplexFourierTransform (Φ w) (complexPlaceEmbedding w (a : K))) * (∏ w, (wI D.ω w (complexPlaceEmbedding w (a : K)))⁻¹) * ((WeilDeligneTheory.F.eT ((r : K) * a) : Circle) * LocalTransformProduct D N a) := by
  rw [adelic_integrand_scalar_eq_prod, Finset.prod_mul_distrib]
  congr 1
  have e : ∀ v, (((XD' D hN hU r).c v (un v a) : ℂˣ) : ℂ) * (XD' D hN hU r).A v (fun _ => (un v a : (ptV K v).K)) =
      (ψv v (al v ((r : K) * a)) : ℂ) * (((((D.χ v)⁻¹ (un v a) : ℂˣ)) : ℂ) * GG D N v (un v a)) := fun v => by
    show ((((D.χ v)⁻¹ (un v a) : ℂˣ)) : ℂ) * hat (ψv v) (AA D N r v) (fun _ => (un v a : (ptV K v).K)) = _
    have m : al v ((r : K) * a) = al v r * (un v a : (ptV K v).K) := map_mul _ _ _
    rw [A'_eq, psi_r D hU hk r hr, m]; ring
  simp only [e]
  rw [finprod_mul_distrib (fin_psi _) (fin_G D hN a), prod_psi]; rfl
theorem prod_nr {n : ℕ} (h : 0 < n) : ∏ᶠ v, nr v (n : K) = ((n : ℝ) ^ Module.finrank ℚ K)⁻¹ := by
  have n0 : (n : K) ≠ 0 := by exact_mod_cast h.ne'
  let u : Kˣ := Units.mk0 (n : K) n0
  have b : Algebra.norm ℚ (n : K) = (n : ℚ) ^ Module.finrank ℚ K := by
    have := Algebra.norm_algebraMap (R := ℚ) (S := K) (n : ℚ)
    simpa using this
  have e : ∀ v, nr v (n : K) = (((ptV K v).q : ℝ) ^ WeilDeligneTheory.F.od (ClassFieldsTheory.H.lu v u))⁻¹ := fun v => by
    rw [← zpow_neg, ClassFieldsTheory.H.residueCard_cast_eq]; exact SymplecticTransfer.norm_of_val _ (WeilDeligneTheory.F.completion_valued_eq_exp_neg_ord₂ (ClassFieldsTheory.H.lu v u))
  obtain ⟨T, hT⟩ := ClassFieldsTheory.H.ex_fin (ae_unit u)
  have o : ∀ v ∉ T, WeilDeligneTheory.F.od (ClassFieldsTheory.H.lu v u) = 0 := fun v hv => WeilDeligneTheory.F.mem_completionUnits_iff_ord.1 (WeilDeligneTheory.F.mem_completionUnits_iff_valued.2 (hT v hv))
  have P := ClassFieldsTheory.H.prod_formula u T o
  simp only [e]
  rw [finprod_eq_prod_of_mulSupport_subset (s := T) _ fun v hv => by_contra fun m => hv (by simp [o v m]),
    Finset.prod_inv_distrib, P]
  congr 1
  rw [Units.val_mk0, b]
  push_cast
  rw [abs_of_nonneg (by positivity)]
end SolubleTowers.RankOneConverseTate.Ff
end
end
section
open NumberField Filter Complex MeasureTheory
open scoped Classical Pointwise Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.RankOneConverseTate.Ff
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SolubleTowers.Cv SymmetricPowerDeduction.Loc RankinSelbergTheory
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Loc (cp)
open BaseChangeAndInduction.GL2ConverseAnalysis (fA en sc cg)
open ClassFieldsTheory.H (al sh ps)
variable {K : Fld} [NumberField K] (D : SolubleTowers.Cv.D1 K) {N : K}
def BB (D : SolubleTowers.Cv.D1 K) (N : K) (c : ℂ) (b : K) : ℂ :=
  if h : b = 0 then 0 else c * (∏ w, (wI D.ω w (complexPlaceEmbedding w b))⁻¹) * LocalTransformProduct D N (Units.mk0 b h)
theorem norm_wI_complexEmbedding_eq_one (w : CP K) (a : Kˣ) : ‖wI D.ω w (complexPlaceEmbedding w (a : K))‖ = 1 := by
  rw [wI_complexEmbedding_eq_co]; exact D.uh _
theorem fin_vol : (Function.mulSupport fun v : AutomorphicTensorProduct.Pl K => ClassFieldsTheory.H.vol v).Finite :=
  eventually_cofinite.1 ((psi'.ae K).mono fun v h => ClassFieldsTheory.H.vol_one h)
theorem fin_nr (hN : N ≠ 0) : (Function.mulSupport fun v : AutomorphicTensorProduct.Pl K => nr v N).Finite :=
  eventually_cofinite.1 ((WeilDeligneTheory.F.val_one_ae hN).mono fun v h => nr_one.2 ((ClassFieldsTheory.H.valuation_toCompletion v N).trans h))
theorem vol_nn (v : AutomorphicTensorProduct.Pl K) : 0 ≤ ClassFieldsTheory.H.vol v := measureReal_nonneg
theorem norm_Gp_le_finprod_mul_finprod_vol (hN : N ≠ 0) (hU : ∀ u ∈ D.U, Valued.v (al u N) = 1) (a : Kˣ) :
    ‖LocalTransformProduct D N a‖ ≤ (∏ᶠ v, nr v N) * ∏ᶠ v : AutomorphicTensorProduct.Pl K, ClassFieldsTheory.H.vol v := by
  rw [← finprod_mul_distrib (fin_nr hN) fin_vol]
  have f2 : (Function.mulSupport fun v : AutomorphicTensorProduct.Pl K => nr v N * ClassFieldsTheory.H.vol v).Finite :=
    ((fin_nr hN).union fin_vol).subset (Function.mulSupport_mul _ _)
  rw [LocalTransformProduct, finprod_eq_prod_of_mulSupport_subset (s := (fin_G D hN a).toFinset ∪ f2.toFinset) _ (by simp [Set.subset_def]; tauto),
    finprod_eq_prod_of_mulSupport_subset (s := (fin_G D hN a).toFinset ∪ f2.toFinset) (f := fun v : AutomorphicTensorProduct.Pl K => nr v N * ClassFieldsTheory.H.vol v) (by simp [Set.subset_def]; tauto), norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
  rw [norm_mul, inv_u (D.loc v).2.1, one_mul]
  exact G_bd D hN hU v _
theorem B_bd (hN : N ≠ 0) (hU : ∀ u ∈ D.U, Valued.v (al u N) = 1) (c : ℂ) (b : K) :
    ‖BB D N c b‖ ≤ ‖c‖ * ((∏ᶠ v, nr v N) * ∏ᶠ v : AutomorphicTensorProduct.Pl K, ClassFieldsTheory.H.vol v) := by
  have p : 0 ≤ (∏ᶠ v, nr v N) * ∏ᶠ v : AutomorphicTensorProduct.Pl K, ClassFieldsTheory.H.vol v :=
    mul_nonneg (finprod_nonneg fun v => norm_nonneg _) (finprod_nonneg vol_nn)
  unfold BB
  split_ifs with h
  · simpa using mul_nonneg (norm_nonneg c) p
  · have e := fun w => norm_wI_complexEmbedding_eq_one D w (Units.mk0 b h)
    simp only [Units.val_mk0] at e
    rw [norm_mul, norm_mul, norm_prod]
    simp only [norm_inv, e, inv_one, Finset.prod_const_one, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_Gp_le_finprod_mul_finprod_vol D hN hU _) (norm_nonneg c)
def dd (D : SolubleTowers.Cv.D1 K) (v : AutomorphicTensorProduct.Pl K) : ℤ := nPsi _ (ψv v) + if v ∈ D.U then (WeilDeligneTheory.cond (ptV K v) (lch D.lam v) + 1 : ℤ) else 0
theorem ex_M : ∃ M : ℕ, 0 < M ∧ ∀ v, Valued.v (al v (M : K)) ≤ WithZero.exp (-dd D v) := by
  obtain ⟨M, M0, hM⟩ := ClassFieldsTheory.H.exists_level (D.U ∪ (eventually_cofinite.1 (psi'.ae K)).toFinset) (dd D)
  refine ⟨M, M0, fun v => ?_⟩
  by_cases h : v ∈ D.U ∪ (eventually_cofinite.1 (psi'.ae K)).toFinset
  · exact hM v h
  · simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or, not_not] at h
    have : dd D v = 0 := by
      rw [dd, if_neg h.1]; simpa using h.2
    rw [this, neg_zero, WithZero.exp_zero]
    exact ClassFieldsTheory.H.valuation_toCompletion_natCast_le_one v M
theorem ex_k : ∃ k : ℕ, ∀ u ∈ D.U, WeilDeligneTheory.cond (ptV K u) (lch D.lam u) + 1 ≤ k :=
  ⟨D.U.sup fun u => WeilDeligneTheory.cond (ptV K u) (lch D.lam u) + 1, fun u hu => Finset.le_sup (f := fun u => WeilDeligneTheory.cond (ptV K u) (lch D.lam u) + 1) hu⟩
theorem B_int {n M : ℕ} (hN : (n : K) ≠ 0) (hU : ∀ u ∈ D.U, Valued.v (al u (n : K)) = 1)
    (hM : ∀ v, Valued.v (al v (M : K)) ≤ WithZero.exp (-dd D v)) {c : ℂ} {b : K} (hb : BB D n c b ≠ 0) :
    IsIntegral ℤ (((n * M : ℕ) : K) * b) := by
  have b0 : b ≠ 0 := fun e => hb (by simp [BB, e])
  rw [BB, dif_neg b0] at hb
  have g : ∀ v, GG D n v (al v b) ≠ 0 := fun v e => hb (mul_eq_zero_of_right _ (finprod_eq_zero _ v (by
    show _ * GG D n v (un v (Units.mk0 b b0)) = 0
    exact mul_eq_zero_of_right _ e) (fin_G D hN _)))
  have key : ∀ v, Valued.v (al v (((n * M : ℕ) : K) * b)) ≤ 1 := fun v => by
    have a := G_ne D hU (g v)
    have t : Valued.v (al v (n : K) * al v b) ≤ WithZero.exp (dd D v) := by
      by_cases h : v ∈ D.U
      · refine ClassFieldsTheory.H.mul_le_exp (m := 0) (hU v h).le a ?_
        simp only [aa, dd, if_pos h]; omega
      · refine ClassFieldsTheory.H.mul_le_exp (exp_logValuation_eq_valuation hN v).symm.le a ?_
        simp only [aa, dd, if_neg h]; omega
    have := ClassFieldsTheory.H.mul_le_exp (hM v) t (k := 0) (by omega)
    rw [WithZero.exp_zero] at this
    convert this using 2
    push_cast; simp only [map_mul]; ring
  obtain ⟨a, ha⟩ := ClassFieldsTheory.H.int_of key
  rw [← ha]; exact a.isIntegral_coe
end SolubleTowers.RankOneConverseTate.Ff
end
end
section
open NumberField Filter Complex MeasureTheory
open scoped Classical Pointwise Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.RankOneConverseTate
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SolubleTowers.Cv SymmetricPowerDeduction.Loc RankinSelbergTheory
open BaseChangeAndInduction.GL2ConverseAnalysis (sc)
open ClassFieldsTheory.H (al sh)
open Ff
theorem trans (h : TM) : G1A := by
  intro K _ D Φ hΦ
  obtain ⟨c, hc⟩ := h K D
  obtain ⟨M, M0, hM⟩ := ex_M D
  obtain ⟨k, hk⟩ := ex_k D
  refine ⟨M, k, ‖c‖ * ∏ᶠ v : AutomorphicTensorProduct.Pl K, ClassFieldsTheory.H.vol v, 1, -1, M0, fun N N0 hN => ?_⟩
  have n0 : (N : K) ≠ 0 := by exact_mod_cast N0.ne'
  have hU : ∀ u ∈ D.U, Valued.v (al u (N : K)) = 1 := fun u hu => nr_one.1 (hN u hu)
  refine ⟨BB D N c, fun b => ⟨?_, fun hb => B_int D n0 hU hM hb⟩, fun r hr => ?_⟩
  · refine (B_bd D n0 hU c b).trans (le_of_eq ?_)
    rw [prod_nr N0]; field_simp
  · have hr' : ∀ u ∈ D.U, nr u ((r : K) - 1) ≤ (SymplecticTransfer.qv u)⁻¹ ^ k := hr
    have X := hc (FinitePlacesSchwartzBruhatData D n0 hU r) (XD' D n0 hU r) Φ hΦ (fun v => ⟨rfl, rfl⟩) (fun v => rfl) (fun u hu y hy z => by
      show LocalTestFunction D N u (y * z 0 - tv D r u) * (lch D.lam u y : ℂ) = LocalTestFunction D N u (z 0 - tv D r u)
      simp only [LocalTestFunction, tv, if_pos hu, sub_add_cancel]
      have o : WeilDeligneTheory.F.od y = 0 := WeilDeligneTheory.F.mem_completionUnits_iff_ord.1 (WeilDeligneTheory.F.mem_completionUnits_iff_valued.2 (norm_eq_one.1 hy))
      rw [ClassFieldsTheory.H.sh_mul, o, add_zero, mul_right_comm, inv_mul_cancel₀ (Units.ne_zero _), one_mul])
    have L : (∑' a : {a : Kˣ // (∀ u ∈ D.U, nr u (a : K) = 1) ∧ ∀ v ∉ D.U, nr v ((a : K) - (r : K)) ≤ nr v (N : K)},
        (∏ w, Φ w (complexPlaceEmbedding w (a.1 : K))) * D.val a.1 * ∏ u ∈ D.U, ((lch D.lam u (un u a.1))⁻¹ : ℂˣ)) =
        ∑' a : Kˣ, IdelicSchwartzBruhatFunction (FinitePlacesSchwartzBruhatData D n0 hU r) (fun w x => Φ w x * wI D.ω w x) (sc a) := by
      refine (tsum_congr fun a => (integrand_scalar_term_eq_prod D n0 hU Φ (r := r) a.2).symm).trans ?_
      exact tsum_subtype_eq_of_support_subset (f := fun a => IdelicSchwartzBruhatFunction (FinitePlacesSchwartzBruhatData D n0 hU r) (fun w x => Φ w x * wI D.ω w x) (sc a))
        (s := {a | InSummationSet D N r a}) fun a ha => by_contra fun n => ha (integrand_eq_zero_of_not_inSummationSet D n0 hU _ n)
    have R : c * ∑' a : Kˣ, IdelicSchwartzBruhatFunction (XD' D n0 hU r) (fun w x => ComplexFourierTransform (Φ w) x * (wI D.ω w x)⁻¹) (sc a) =
        ∑' b : K, BB D N c b * (∏ w, ComplexFourierTransform (Φ w) ((((1 : ℤˣ) : ℤ) : ℂ) * complexPlaceEmbedding w b)) *
          cexp (2 * Real.pi * I * ((-1 : ℤˣ) : ℤ) * ∑ w, (2 * (complexPlaceEmbedding w ((r : K) * b)).re : ℝ)) := by
      rw [← tsum_mul_left]
      refine Eq.trans (tsum_congr fun a => ?_) (Function.Injective.tsum_eq Units.val_injective fun b hb => ?_)
      · show _ = BB D N c (a : K) * _ * _
        rw [fourier_integrand_scalar_term_eq_prod D n0 hU hk r hr' Φ a, ← eT_eq D.tc, BB, dif_neg a.ne_zero, Units.mk0_val]
        simp only [Units.val_one, Int.cast_one, one_mul]
        ring
      · have b0 : b ≠ 0 := fun e => hb (by simp [BB, e])
        exact ⟨Units.mk0 b b0, rfl⟩
    exact L.trans (X.trans R)
end SolubleTowers.RankOneConverseTate
end
end
