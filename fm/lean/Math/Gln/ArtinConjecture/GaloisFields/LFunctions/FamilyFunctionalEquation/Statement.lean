import Gln.ArtinConjecture.GaloisFields.Statements.GammaFactors.FunctionalEquationHypotheses
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Main
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.TensorFunctionalEquation
open ArtinGalois.AsaiFamilyMasses DworkFamily.St ArtinGalois.FieldTowers

abbrev FamilyFunctionalEquationHypotheses : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Tf.FunctionalEquationPremises

def Cont : Prop := FamilyFunctionalEquationHypotheses → ForallTwistData fun _ _ _ _ _ _ _ _ _ T gc => ∀ (Tw : Tower2 _) n π, Tw.N = 2 * n + 1 →
  (ArtinGalois.PW.base T).rank π < Tw.N → ∀ i τ, ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ArtinGalois.AutomorphicAnalyticInputs.FinOrd g ∧
    ∀ u : ℂ, 1 / 2 < u.re → g u = PartialRankinSelbergEulerProduct T Tw n gc i τ π u

def TensorFamilyFunctionalEquation : Prop := FamilyFunctionalEquationHypotheses → ForallTwistData fun _ _ _ _ _ _ _ _ _ T gc => ∀ (Tw : Tower2 _) n π, Tw.N = 2 * n + 1 →
  (ArtinGalois.PW.base T).rank π < Tw.N → ∀ i τ (g g' : ℂ → ℂ), Differentiable ℂ g → Differentiable ℂ g' →
    (∀ u : ℂ, 1 / 2 < u.re → g u = PartialRankinSelbergEulerProduct T Tw n gc i τ π u ∧ g' u = PartialRankinSelbergEulerProduct T Tw n gc i τ (ArtinGalois.PW.conjugateDualForm π) u) →
    ∀ u : ℂ, u.re ≤ 0 → g u = eps Tw i π u * gam Tw π u * g' (-u)

def EpsSz : Prop := FamilyFunctionalEquationHypotheses → ForallTwistData fun _ _ _ _ _ _ _ _ _ T gc => ∀ (Tw : Tower2 _) n π, Tw.N = 2 * n + 1 →
  (ArtinGalois.PW.base T).rank π < Tw.N → ∃ K : ℝ, 1 ≤ K ∧ ∀ i, ∃ (M : ℝ) (b : ℂ), 0 < M ∧
    K⁻¹ * Tw.X i.1 ^ (ArtinGalois.PW.base T).rank π ≤ M ∧ M ≤ K * Tw.X i.1 ^ (ArtinGalois.PW.base T).rank π ∧ ‖b‖ = 1 ∧
    ∀ u : ℂ, eps Tw i π u = b * (M : ℂ) ^ (-u)
end ArtinGaloisProofs.TensorFunctionalEquation


namespace ArtinGaloisProofs.TensorFunctionalEquation
open ArtinGalois.AsaiFamilyMasses DworkFamily.St ArtinGalois.FieldTowers
def FamNe : Prop := FamilyFunctionalEquationHypotheses → ∀ (k : Fld) [NumberField k] [IsCMField k] (Tw : Tower2 k) (i : ArtinGalois.PW.Fam Tw),
  ∃ t ∈ i.2.1, ∃ f, Tw.Member i.1 t f

def EpsPair : Prop := FamilyFunctionalEquationHypotheses → ∀ (k : Fld) [NumberField k] [IsCMField k] (f g : RamanujanSelberg.Form k), ArtinGalois.Aut.Sph f.φ →
  ArtinGalois.Aut.Sph g.φ → ∃ (M : ℝ) (b : ℂ), 0 < M ∧ ‖b‖ = 1 ∧ (∀ u : ℂ, epsF f g (1 / 2 + u) = b * (M : ℂ) ^ (-u)) ∧
    ∃ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (φ ψ η : ArtinGalois.Par.Fam k), LocalCorrespondence.IsLocalLanglandsData a ε r ∧ ArtinGalois.Par.OfForm r f φ ∧
      ArtinGalois.Par.OfForm r g ψ ∧ ArtinGalois.Par.IsTensorFamily₃ φ ψ η ∧
      M = ((|discr k| : ℤ) : ℝ) ^ η.n * ∏ᶠ v, RamanujanSelberg.q v ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (η.fin v)

def CondCmp : Prop := FamilyFunctionalEquationHypotheses → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (Tw : Tower2 k) n π, Tw.N = 2 * n + 1 →
  (ArtinGalois.PW.base T).rank π < Tw.N → ∃ K : ℝ, 1 ≤ K ∧ ∀ (i : ArtinGalois.PW.Fam Tw) t (f : RamanujanSelberg.Form k), t ∈ i.2.1 → Tw.Member i.1 t f →
    ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (φ ψ η : ArtinGalois.Par.Fam k), LocalCorrespondence.IsLocalLanglandsData a ε r → ArtinGalois.Par.OfForm r f φ →
      ArtinGalois.Par.OfForm r π.out.1 ψ → ArtinGalois.Par.IsTensorFamily₃ φ ψ η →
      K⁻¹ * Tw.X i.1 ^ (ArtinGalois.PW.base T).rank π ≤ ((|discr k| : ℤ) : ℝ) ^ η.n * ∏ᶠ v, RamanujanSelberg.q v ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (η.fin v) ∧
      ((|discr k| : ℤ) : ℝ) ^ η.n * ∏ᶠ v, RamanujanSelberg.q v ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (η.fin v) ≤ K * Tw.X i.1 ^ (ArtinGalois.PW.base T).rank π
end ArtinGaloisProofs.TensorFunctionalEquation

namespace ArtinGaloisProofs.TensorFunctionalEquation
open ArtinGalois.AsaiFamilyMasses DworkFamily.St ArtinGalois.FieldTowers
def CondLoc : Prop := FamilyFunctionalEquationHypotheses → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (Tw : Tower2 k) n π, Tw.N = 2 * n + 1 →
  (ArtinGalois.PW.base T).rank π < Tw.N → ∃ A : RamanujanSelberg.Pl k → ℕ, {v | A v ≠ 0}.Finite ∧
    ∀ (i : ArtinGalois.PW.Fam Tw) t (f : RamanujanSelberg.Form k), t ∈ i.2.1 → Tw.Member i.1 t f →
    ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (φ ψ η : ArtinGalois.Par.Fam k), LocalCorrespondence.IsLocalLanglandsData a ε r → ArtinGalois.Par.OfForm r f φ →
      ArtinGalois.Par.OfForm r π.out.1 ψ → ArtinGalois.Par.IsTensorFamily₃ φ ψ η → η.n = Tw.N * (ArtinGalois.PW.base T).rank π ∧
      ∀ v, (v ∈ Tw.Sd → Tw.N * (ArtinGalois.PW.base T).rank π * i.1 ≤ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (η.fin v)) ∧
        ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (η.fin v) ≤ (if v ∈ Tw.Sd then Tw.N * (ArtinGalois.PW.base T).rank π * i.1 else 0) + A v
end ArtinGaloisProofs.TensorFunctionalEquation

namespace ArtinGaloisProofs.TensorFunctionalEquation
open ArtinGalois.AsaiFamilyMasses DworkFamily.St ArtinGalois.FieldTowers
def EpsIndep : Prop := FamilyFunctionalEquationHypotheses → ∀ (k : Fld) [NumberField k] [IsCMField k] (f g : RamanujanSelberg.Form k), ArtinGalois.Aut.Sph f.φ →
  ArtinGalois.Aut.Sph g.φ → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (φ ψ η : ArtinGalois.Par.Fam k) (D : ∀ v : RamanujanSelberg.Pl k, LocalCorrespondence.Ms (LocalCorrespondence.lf v))
    (Φ : ∀ v : RamanujanSelberg.Pl k, (LocalCorrespondence.lf v).W) (a' : LocalCorrespondence.ArtinMapFamily) (ε' : LocalCorrespondence.EpsilonFactorFunction) (r' : LocalCorrespondence.Rec) (φ' ψ' η' : ArtinGalois.Par.Fam k)
    (D' : ∀ v : RamanujanSelberg.Pl k, LocalCorrespondence.Ms (LocalCorrespondence.lf v)) (Φ' : ∀ v : RamanujanSelberg.Pl k, (LocalCorrespondence.lf v).W),
    LocalCorrespondence.IsLocalLanglandsData a ε r → ArtinGalois.Par.OfForm r f φ → ArtinGalois.Par.OfForm r g ψ → ArtinGalois.Par.IsTensorFamily₃ φ ψ η → ArtinGalois.Par.StdPsi D → ArtinGalois.Par.IsGeometricFrobeniusFamily Φ →
    LocalCorrespondence.IsLocalLanglandsData a' ε' r' → ArtinGalois.Par.OfForm r' f φ' → ArtinGalois.Par.OfForm r' g ψ' → ArtinGalois.Par.IsTensorFamily₃ φ' ψ' η' → ArtinGalois.Par.StdPsi D' →
    ArtinGalois.Par.IsGeometricFrobeniusFamily Φ' → ∀ s, ∏ᶠ v, (η.fin v).eps ε (Φ v) (D v).ψ s = ∏ᶠ v, (η'.fin v).eps ε' (Φ' v) (D' v).ψ s

def EpsShape : Prop := FamilyFunctionalEquationHypotheses → ∀ (k : Fld) [NumberField k] [IsCMField k] (f g : RamanujanSelberg.Form k), ArtinGalois.Aut.Sph f.φ →
  ArtinGalois.Aut.Sph g.φ → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (φ ψ η : ArtinGalois.Par.Fam k) (D : ∀ v : RamanujanSelberg.Pl k, LocalCorrespondence.Ms (LocalCorrespondence.lf v))
    (Φ : ∀ v : RamanujanSelberg.Pl k, (LocalCorrespondence.lf v).W), LocalCorrespondence.IsLocalLanglandsData a ε r → ArtinGalois.Par.OfForm r f φ → ArtinGalois.Par.OfForm r g ψ → ArtinGalois.Par.IsTensorFamily₃ φ ψ η →
    ArtinGalois.Par.StdPsi D → ArtinGalois.Par.IsGeometricFrobeniusFamily Φ →
    0 < ((|discr k| : ℤ) : ℝ) ^ η.n * ∏ᶠ v, RamanujanSelberg.q v ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (η.fin v) ∧ ∃ b : ℂ, ‖b‖ = 1 ∧ ∀ u : ℂ,
      ∏ᶠ v, (η.fin v).eps ε (Φ v) (D v).ψ (1 / 2 + u) =
        b * ((((|discr k| : ℤ) : ℝ) ^ η.n * ∏ᶠ v, RamanujanSelberg.q v ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (η.fin v) : ℝ) : ℂ) ^ (-u)
end ArtinGaloisProofs.TensorFunctionalEquation

namespace ArtinGaloisProofs.TensorFunctionalEquation
open ArtinGalois.AsaiFamilyMasses DworkFamily.St ArtinGalois.FieldTowers

theorem inv_rpow_le_rpow_and_rpow_le {K ρ t a : ℝ} (hK : 1 ≤ K) (h1 : K⁻¹ ≤ ρ) (h2 : ρ ≤ K) (ht : |t| ≤ a) :
    (K ^ a)⁻¹ ≤ ρ ^ t ∧ ρ ^ t ≤ K ^ a := by
  have hK0 : 0 < K := by linarith
  have hρ : 0 < ρ := lt_of_lt_of_le (inv_pos.mpr hK0) h1
  have hl : |Real.log ρ| ≤ Real.log K := by
    rw [abs_le]; constructor
    · have := Real.log_le_log (inv_pos.mpr hK0) h1
      rw [Real.log_inv] at this; linarith
    · exact Real.log_le_log hρ h2
  have hm : |t * Real.log ρ| ≤ a * Real.log K := by
    rw [abs_mul]; exact mul_le_mul ht hl (abs_nonneg _) ((abs_nonneg t).trans ht)
  rw [abs_le] at hm
  rw [Real.rpow_def_of_pos hρ, Real.rpow_def_of_pos hK0, ← Real.exp_neg]
  constructor
  · apply Real.exp_le_exp.mpr; nlinarith [hm.1]
  · apply Real.exp_le_exp.mpr; nlinarith [hm.2]

theorem familyFunctionalEquation_of_continuation_of_epsilon (hC : ArtinGaloisProofs.TensorFunctionalEquation.Cont) (hF : ArtinGaloisProofs.TensorFunctionalEquation.TensorFamilyFunctionalEquation) (hE : ArtinGaloisProofs.TensorFunctionalEquation.EpsSz) : ArtinGalois.BaseChangeLemmaOfInputs.TowerFunEqOfEllipticParameter := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.TowerFunEqOfEllipticParameter ArtinGalois.BaseChangeLemmaOfInputs.FunEqOfLocalSpan ArtinGalois.BaseChangeLemmaOfInputs.FunEqOfFamilyCount ArtinGalois.BaseChangeLemmaOfInputs.FunEqOfNearParameter ArtinGalois.BaseChangeLemmaOfInputs.FunEqOfConductors ArtinGalois.BaseChangeLemmaOfInputs.TwistedFunctionalEquationReduction
  intro h15 h16 h17 h18 h14 h13 h11 h12 h8 h9 h10 h1 h2 h3 h4 h5 h6 h7
  have hP : ArtinGaloisProofs.TensorFunctionalEquation.FamilyFunctionalEquationHypotheses := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
  unfold FamilyFunctionalEquation₃ ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hk Tw n π hN hr
  refine ⟨fun i τ => ?_, fun x₀ => ?_⟩
  · obtain ⟨g, hg, hgo, hgL⟩ := hC hP k k' L K hS T gc hk Tw n π hN hr i τ
    have hst := (h3 k k' L K hS T gc hk).2 π
    have hr' : (ArtinGalois.PW.base T).rank (ArtinGalois.PW.conjugateDualForm π) < Tw.N := by
      have := hst.2.1; simp only [ArtinGalois.PW.base] at this ⊢; rw [this]; exact hr
    obtain ⟨g', hg', hgo', hgL'⟩ := hC hP k k' L K hS T gc hk Tw n (ArtinGalois.PW.conjugateDualForm π) hN hr' i τ
    have hb : ∀ u : ℂ, 1 / 2 < u.re → g u = PartialRankinSelbergEulerProduct T Tw n gc i τ π u ∧ g' u = PartialRankinSelbergEulerProduct T Tw n gc i τ (ArtinGalois.PW.conjugateDualForm π) u :=
      fun u hu => ⟨hgL u hu, hgL' u hu⟩
    exact ⟨g, g', hg, hg', hgo, hgo', hb, hF hP k k' L K hS T gc hk Tw n π hN hr i τ g g' hg hg' hb⟩
  · obtain ⟨Kc, hK1, hKi⟩ := hE hP k k' L K hS T gc hk Tw n π hN hr
    refine ⟨Kc ^ |x₀|, Real.rpow_pos_of_pos (by linarith) _, fun i => ?_⟩
    obtain ⟨M, b, hM, hlo, hhi, hb, heq⟩ := hKi i
    have hfun : eps Tw i π = fun u => b * (M : ℂ) ^ (-u) := funext heq
    refine ⟨?_, fun u hu => ?_⟩
    · rw [hfun]
      exact (differentiable_neg.const_cpow (Or.inl (by exact_mod_cast hM.ne'))).const_mul b
    set r := (ArtinGalois.PW.base T).rank π with hrdef
    set X := Tw.X i.1 with hXdef
    have hX0 : 0 ≤ X := by
      rw [hXdef]; unfold ArtinGalois.FieldTowers.Tower.X ArtinGalois.FieldTowers.Tower.T
      apply pow_nonneg; apply Finset.prod_nonneg; intro w _; apply pow_nonneg
      unfold RamanujanSelberg.q; exact Nat.cast_nonneg _
    have hY : 0 < X ^ r := by
      by_contra h; have h' := not_lt.mp h; nlinarith
    have hn : ‖eps Tw i π u‖ = M ^ (-u.re) := by
      rw [heq, norm_mul, hb, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hM, Complex.neg_re]
    have hXr : X ^ (-((r : ℝ) * u.re)) = (X ^ r) ^ (-u.re) := by
      rw [show -((r : ℝ) * u.re) = (r : ℝ) * (-u.re) by ring, Real.rpow_natCast_mul hX0]
    set ρ := M / X ^ r with hρ
    have hMρ : M = ρ * X ^ r := by rw [hρ]; field_simp
    have hρ1 : Kc⁻¹ ≤ ρ := by rw [hρ, le_div_iff₀ hY]; exact hlo
    have hρ2 : ρ ≤ Kc := by rw [hρ, div_le_iff₀ hY]; exact hhi
    have hρ0 : 0 ≤ ρ := le_trans (inv_nonneg.mpr (by linarith)) hρ1
    have hut : |-u.re| ≤ |x₀| := by rw [abs_neg]; exact hu.trans (le_abs_self _)
    obtain ⟨s1, s2⟩ := inv_rpow_le_rpow_and_rpow_le hK1 hρ1 hρ2 hut
    have hMp : M ^ (-u.re) = ρ ^ (-u.re) * (X ^ r) ^ (-u.re) := by
      rw [hMρ, Real.mul_rpow hρ0 hY.le]
    have hYp : 0 < (X ^ r) ^ (-u.re) := Real.rpow_pos_of_pos hY _
    rw [hn, hXr, hMp]
    constructor
    · exact mul_le_mul_of_nonneg_right s1 hYp.le
    · exact mul_le_mul_of_nonneg_right s2 hYp.le
theorem isoCast {x : LocalCorrespondence.LF} {m n : ℕ} (h : m = n) (σ τ : LocalCorrespondence.Irr x m) (hi : σ.Iso τ) :
    (h ▸ σ : LocalCorrespondence.Irr x n).Iso (h ▸ τ : LocalCorrespondence.Irr x n) := by
  subst h; exact hi

theorem famNe : ArtinGaloisProofs.TensorFunctionalEquation.FamNe := by
  intro hP k _ _ Tw i
  rcases i with ⟨e, F, t, ht, rfl⟩
  obtain ⟨f, hf⟩ := ht
  refine ⟨t, ⟨⟨f, hf⟩, ?_⟩, f, hf⟩
  have hn : f.n = Tw.N := hf.1.1
  obtain ⟨a, ε, r, hL⟩ := hP.1.llc.2.2.1
  have hc := hP.1.compF a ε r hL k f hf.1.2.2.1
  refine ⟨f, f, hn, hn, hf, hf, ⟨fun z => (f.cusp.cen z).choose,
    fun z g => (f.cusp.cen z).choose_spec g, fun z g => (f.cusp.cen z).choose_spec g⟩, fun w _ => ?_⟩
  obtain ⟨σ, hσ, -⟩ := (hc.1 w).1
  exact ⟨σ, σ, hσ, hσ, isoCast hn σ σ ((hc.1 w).2 σ σ hσ hσ)⟩

theorem epsSz_of (hN : ArtinGaloisProofs.TensorFunctionalEquation.FamNe) (hE : ArtinGaloisProofs.TensorFunctionalEquation.EpsPair) (hC : ArtinGaloisProofs.TensorFunctionalEquation.CondCmp) : ArtinGaloisProofs.TensorFunctionalEquation.EpsSz := by
  intro hP
  unfold ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hk Tw n π hNn hr
  obtain ⟨Kc, hK1, hb⟩ := hC hP k k' L K hS T gc hk Tw n π hNn hr
  refine ⟨Kc, hK1, fun i => ?_⟩
  have hex := hN hP k Tw i
  have hm := hex.choose_spec.2.choose_spec
  have hf : ArtinGalois.Aut.Sph hex.choose_spec.2.choose.φ := hm.1.2.2.1
  have hg : ArtinGalois.Aut.Sph π.out.1.φ := π.out.2.1
  obtain ⟨M, b, hM, hbn, heq, a, ε, r, φ, ψ, η, hL, hφ, hψ, hT, hMd⟩ := hE hP k _ _ hf hg
  obtain ⟨h1, h2⟩ := hb i _ _ hex.choose_spec.1 hm a ε r φ ψ η hL hφ hψ hT
  refine ⟨M, b, hM, hMd ▸ h1, hMd ▸ h2, hbn, fun u => ?_⟩
  unfold ArtinGalois.AsaiFamilyMasses.eps
  rw [dif_pos hex]
  exact heq u

theorem q_one {k : Fld} [NumberField k] (v : RamanujanSelberg.Pl k) : (1 : ℝ) ≤ RamanujanSelberg.q v := by
  unfold RamanujanSelberg.q
  have : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr this

theorem disc_one (k : Fld) [NumberField k] (m : ℕ) : (1 : ℝ) ≤ ((|NumberField.discr k| : ℤ) : ℝ) ^ m := by
  apply one_le_pow₀
  have h := NumberField.discr_ne_zero k
  have : (1 : ℤ) ≤ |NumberField.discr k| := Int.one_le_abs h
  exact_mod_cast this

theorem condCmp_of (hL : ArtinGaloisProofs.TensorFunctionalEquation.CondLoc) : ArtinGaloisProofs.TensorFunctionalEquation.CondCmp := by
  intro hP
  unfold ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hk Tw n π hNn hr
  obtain ⟨A, hAf, hA⟩ := hL hP k k' L K hS T gc hk Tw n π hNn hr
  set R := (ArtinGalois.PW.base T).rank π
  set U : Finset (RamanujanSelberg.Pl k) := Tw.Sd ∪ hAf.toFinset with hU
  have hSdU : Tw.Sd ⊆ U := Finset.subset_union_left
  have hAU : Function.mulSupport (fun v => RamanujanSelberg.q v ^ A v) ⊆ U := by
    intro v hv
    by_contra hvU
    apply hv
    have : A v = 0 := by
      by_contra h0; exact hvU (Finset.mem_union_right _ (hAf.mem_toFinset.2 h0))
    simp [this]
  set Kc : ℝ := ((|NumberField.discr k| : ℤ) : ℝ) ^ (Tw.N * R) * ∏ v ∈ U, RamanujanSelberg.q v ^ A v with hKc
  have hprodA : 1 ≤ ∏ v ∈ U, RamanujanSelberg.q v ^ A v := by
    have := Finset.prod_le_prod₀ (s := U) (f := fun _ => (1 : ℝ)) (g := fun v => RamanujanSelberg.q v ^ A v)
      (fun _ _ => zero_le_one) (fun v _ => one_le_pow₀ (q_one v))
    simpa using this
  have hK1 : 1 ≤ Kc := by
    rw [hKc]; nlinarith [disc_one k (Tw.N * R)]
  refine ⟨Kc, hK1, fun i t f ht hm a ε r φ ψ η hIL hφ hψ hT => ?_⟩
  obtain ⟨hn, hv⟩ := hA i t f ht hm a ε r φ ψ η hIL hφ hψ hT
  set e := i.1
  have hsupp : Function.mulSupport (fun v => RamanujanSelberg.q v ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (η.fin v)) ⊆ U := by
    intro v hv'
    by_contra hvU
    apply hv'
    have hvS : v ∉ Tw.Sd := fun h => hvU (hSdU h)
    have hA0 : A v = 0 := by
      by_contra h0; exact hvU (Finset.mem_union_right _ (hAf.mem_toFinset.2 h0))
    have := (hv v).2
    rw [if_neg hvS, hA0] at this
    simp [Nat.le_zero.mp this]
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp]
  have hX : Tw.X e ^ R = ∏ v ∈ Tw.Sd, RamanujanSelberg.q v ^ (Tw.N * R * e) := by
    unfold ArtinGalois.FieldTowers.Tower.X ArtinGalois.FieldTowers.Tower.T
    rw [← pow_mul, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← pow_mul]; congr 1; ring
  have hX0 : 0 ≤ Tw.X e ^ R := by rw [hX]; exact Finset.prod_nonneg fun v _ => pow_nonneg (by linarith [q_one v]) _
  have hD := disc_one k η.n
  constructor
  ·
    have h1 : ∏ v ∈ Tw.Sd, RamanujanSelberg.q v ^ (Tw.N * R * e) ≤ ∏ v ∈ Tw.Sd, RamanujanSelberg.q v ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (η.fin v) :=
      Finset.prod_le_prod₀ (fun v _ => pow_nonneg (by linarith [q_one v]) _)
        (fun v hvS => pow_le_pow_right₀ (q_one v) ((hv v).1 hvS))
    have h2 : ∏ v ∈ Tw.Sd, RamanujanSelberg.q v ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (η.fin v) ≤ ∏ v ∈ U, RamanujanSelberg.q v ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (η.fin v) := by
      rw [← Finset.prod_sdiff hSdU]
      have h3 : 1 ≤ ∏ v ∈ U \ Tw.Sd, RamanujanSelberg.q v ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (η.fin v) := by
        have := Finset.prod_le_prod₀ (s := U \ Tw.Sd) (f := fun _ => (1 : ℝ))
          (g := fun v => RamanujanSelberg.q v ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (η.fin v)) (fun _ _ => zero_le_one) (fun v _ => one_le_pow₀ (q_one v))
        simpa using this
      have h4 : 0 ≤ ∏ v ∈ Tw.Sd, RamanujanSelberg.q v ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (η.fin v) :=
        Finset.prod_nonneg fun v _ => pow_nonneg (by linarith [q_one v]) _
      nlinarith
    have hKi : Kc⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK1
    have hP0 : 0 ≤ ∏ v ∈ U, RamanujanSelberg.q v ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (η.fin v) :=
      Finset.prod_nonneg fun v _ => pow_nonneg (by linarith [q_one v]) _
    rw [hX] at hX0 ⊢
    calc Kc⁻¹ * ∏ v ∈ Tw.Sd, RamanujanSelberg.q v ^ (Tw.N * R * e) ≤ 1 * ∏ v ∈ Tw.Sd, RamanujanSelberg.q v ^ (Tw.N * R * e) :=
          mul_le_mul_of_nonneg_right hKi hX0
      _ ≤ ((|NumberField.discr k| : ℤ) : ℝ) ^ η.n * ∏ v ∈ U, RamanujanSelberg.q v ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (η.fin v) := by
          nlinarith
  ·
    have h1 : ∏ v ∈ U, RamanujanSelberg.q v ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (η.fin v) ≤
        ∏ v ∈ U, ((if v ∈ Tw.Sd then RamanujanSelberg.q v ^ (Tw.N * R * e) else 1) * RamanujanSelberg.q v ^ A v) := by
      refine Finset.prod_le_prod₀ (fun v _ => pow_nonneg (by linarith [q_one v]) _) fun v _ => ?_
      have hb := (hv v).2
      calc RamanujanSelberg.q v ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (η.fin v)
          ≤ RamanujanSelberg.q v ^ ((if v ∈ Tw.Sd then Tw.N * R * e else 0) + A v) := pow_le_pow_right₀ (q_one v) hb
        _ = _ := by rw [pow_add]; split_ifs <;> simp
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.inter_eq_right.mpr hSdU] at h1
    have hd : ((|NumberField.discr k| : ℤ) : ℝ) ^ η.n = ((|NumberField.discr k| : ℤ) : ℝ) ^ (Tw.N * R) := by rw [hn]
    rw [hd, hX]
    have hD0 : 0 ≤ ((|NumberField.discr k| : ℤ) : ℝ) ^ (Tw.N * R) := by linarith [disc_one k (Tw.N * R)]
    rw [hKc]
    calc ((|NumberField.discr k| : ℤ) : ℝ) ^ (Tw.N * R) * ∏ v ∈ U, RamanujanSelberg.q v ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (η.fin v)
        ≤ ((|NumberField.discr k| : ℤ) : ℝ) ^ (Tw.N * R) *
          ((∏ v ∈ Tw.Sd, RamanujanSelberg.q v ^ (Tw.N * R * e)) * ∏ v ∈ U, RamanujanSelberg.q v ^ A v) :=
          mul_le_mul_of_nonneg_left h1 hD0
      _ = _ := by ring

theorem epsPair_of (hI : ArtinGaloisProofs.TensorFunctionalEquation.EpsIndep) (hS : ArtinGaloisProofs.TensorFunctionalEquation.EpsShape) : ArtinGaloisProofs.TensorFunctionalEquation.EpsPair := by
  intro hP k _ _ f g hf hg
  have hllc : LocalCorrespondence.LLC := hP.1.llc
  obtain ⟨a, ε, r, hL⟩ := hllc.2.2.1
  have hops := ArtinGalois.EN.nOpsEx_holds hllc a ε r hL k k
  obtain ⟨φ, hφ0⟩ := (hP.1.comp a ε r hL k (ArtinGalois.Par.single f) (fun _ => hf)).1
  obtain ⟨ψ, hψ0⟩ := (hP.1.comp a ε r hL k (ArtinGalois.Par.single g) (fun _ => hg)).1
  have hφ : ArtinGalois.Par.OfForm r f φ := (hops.2.2.2.2.2 f φ).1 hφ0
  have hψ : ArtinGalois.Par.OfForm r g ψ := (hops.2.2.2.2.2 g ψ).1 hψ0
  obtain ⟨η, hT⟩ := (hops.1 φ ψ).1
  obtain ⟨D, hD⟩ := (hP.2.2.2.2.2.2.2.1.2.2 k).1
  let Φ : ∀ v : RamanujanSelberg.Pl k, (LocalCorrespondence.lf v).W := fun v => ((hllc.2.1.1 (LocalCorrespondence.lf v)).2.2).choose
  have hΦ : ArtinGalois.Par.IsGeometricFrobeniusFamily Φ := fun v => ((hllc.2.1.1 (LocalCorrespondence.lf v)).2.2).choose_spec
  have key : ∀ s, epsF f g s = ∏ᶠ v, (η.fin v).eps ε (Φ v) (D v).ψ s := by
    intro s
    unfold ArtinGalois.AsaiFamilyMasses.epsF
    split_ifs with h
    · exact (h.choose_spec a ε r hL φ ψ η D Φ hφ hψ hT hD hΦ s).symm
    · exact absurd ⟨fun s => ∏ᶠ v, (η.fin v).eps ε (Φ v) (D v).ψ s,
        fun a' ε' r' hL' φ' ψ' η' D' Φ' h1 h2 h3 h4 h5 s =>
          hI hP k f g hf hg a' ε' r' φ' ψ' η' D' Φ' a ε r φ ψ η D Φ hL' h1 h2 h3 h4 h5 hL hφ hψ hT hD hΦ s⟩ h
  obtain ⟨hMpos, b, hb, hshape⟩ := hS hP k f g hf hg a ε r φ ψ η D Φ hL hφ hψ hT hD hΦ
  exact ⟨_, b, hMpos, hb, fun u => by rw [key]; exact hshape u, a, ε, r, φ, ψ, η, hL, hφ, hψ, hT, rfl⟩

end ArtinGaloisProofs.TensorFunctionalEquation
