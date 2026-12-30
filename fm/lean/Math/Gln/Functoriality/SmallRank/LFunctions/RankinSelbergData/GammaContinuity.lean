import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.SplitPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.MonomialGammaFactor
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.ArchimedeanPlaces
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.SpectralIdentityClassForm
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.IsometricTransport
open NumberField Filter Complex Polynomial Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.GammaFactorContinuity
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction.QuadraticBaseChangeDatum BaseChangeAndInduction.ArchimedeanFunctionalEquation
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso pψ)

theorem continuousAt_complex_gamma_factor (l : ℤ) (t : ℝ) (u : ℂ) {z : ℂ} (h : z.re + u.re < 1) :
    ContinuousAt (fun s => gC (0 + l) (u + t * I) s) z := by
  have e : (fun s => gC (0 + l) (u + t * I) s) = fun s => gC l (t * I) (s + u) := funext fun s => complexGammaFactor_shift l t u s
  rw [e]
  exact ContinuousAt.comp (f := fun s : ℂ => s + u) (g := gC l (t * I)) (continuousAt_complexGammaFactor₄ l t (by simpa using h)) (by fun_prop)

theorem cU_left_cancel {x y : Pt} (c : y.K ≃+* x.K) {a b : Chr x} (h : cU c a = cU c b) : a = b := by
  have := congrArg (cU c.symm) h
  rwa [LocalLanglandsCorrespondence.tr.cU_symm_cU, LocalLanglandsCorrespondence.tr.cU_symm_cU] at this
end BaseChangeAndInduction.GammaFactorContinuity
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction.QuadraticBaseChangeDatum BaseChangeAndInduction.ArchimedeanFunctionalEquation BaseChangeAndInduction.GammaFactorContinuity
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso pψ)

theorem gamCont : QuadraticBaseChangeDatum.GamCont := by
  intro u₁ u₂ k _ w l t s hs
  have a1 := le_abs_self u₁.re
  have a2 := le_abs_self u₂.re
  have m1 := le_max_left |u₁.re| |u₂.re|
  have m2 := le_max_right |u₁.re| |u₂.re|
  have b : s.re < 1 - max |u₁.re| |u₂.re| := hs.2
  have := (continuousAt_complex_gamma_factor l t u₁ (z := s) (by linarith)).mul (continuousAt_complex_gamma_factor l t u₂ (z := s) (by linarith))
  exact ContinuousAt.continuousWithinAt this

theorem splFd : QuadraticBaseChangeDatum.SplFd := fun _ _ _ _ _ _ _ _ hs => SupportCharacterSeparation.residueDegree_of_localIso hs

theorem inducedPairNoPole_holds [Fact AutomorphicRepresentationsGL.CharCusp] (hG : Glob) (hP : AutomorphicTensorProduct.Places) : QuadraticBaseChangeDatum.InducedPairNoPole := by
  intro k k' _ _ s σ η C π Sg θ μ w₀ hu hsp hsph hθ hμ hX t hD
  obtain ⟨h, he⟩ := hD
  have he' : π.twAbs (t * I) = Sg.dual := he
  have e1 : localComponentClass (π.twAbs (t * I)) (und C.le w₀) = localComponentClass Sg.dual (und C.le w₀) := by rw [he']
  obtain ⟨-, -, -, -, -, -, -, -, -, h10, -⟩ := hG k 2 π (und C.le w₀) two_pos
  obtain ⟨-, Z, -, hZ⟩ := h10 hsph
  rw [CuspFormLocalComponents₂.localComponent_twAbs, CuspFormLocalComponents₂.localComponent_dual] at e1
  have dπ : 0 < dm (localComponentClass π (und C.le w₀)) := by rw [CuspFormLocalComponents₂.rank_localComponent]; norm_num
  have dS : 0 < dm (localComponentClass Sg (und C.le w₀)) := by rw [CuspFormLocalComponents₂.rank_localComponent]; norm_num
  have e2 := congrArg supp e1
  rw [supp_tw (nu_cont _) dπ, support_classDual dS, hZ] at e2
  obtain ⟨-, hs2⟩ := supp_sigma hP C hX hsp
  have m : ch (pchar C.le (und C.le w₀) (θ.hmul μ) w₀) ∈ supp (localComponentClass Sg (und C.le w₀)) := by
    rw [hs2]
    exact Multiset.mem_map_of_mem (fun w => ch (pchar C.le (und C.le w₀) (θ.hmul μ) w)) (mem_placesOver₆.2 rfl : w₀ ∈ ov C.le (und C.le w₀))
  have m2 := Multiset.mem_map_of_mem mirrorClass m
  rw [← e2] at m2
  obtain ⟨_, hy, ey⟩ := Multiset.mem_map.1 m2
  obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hy
  rw [twist_charClass, classDual_character] at ey
  have e3 := charClass_injective ey
  have e4 : pchar C.le (und C.le w₀) (θ.hmul μ) w₀ = nu _ (-(t * I + z)) := by
    rw [nu_neg, nu_add, e3]
    exact (inv_inv (G := Chr (ptV k (und C.le w₀))) _).symm
  have hex : ∃ e, IsSplitCompletionIso (incl C.le) (und C.le w₀) w₀ e := exists_isSplitCompletionIso_of_splitIn hP C Nat.prime_two rfl hsp
  have tp := splE_incl hex.choose_spec (SupportCharacterSeparation.residueDegree_of_localIso hex.choose_spec)
  have e5 : cU hex.choose (lch (θ.hmul μ) w₀) = nu _ (-(t * I + z)) := by
    rw [← e4]; simp only [pchar, dif_pos hex]
  rw [← nu_pull tp] at e5
  have e6 := cU_left_cancel _ e5
  obtain ⟨r, hr⟩ := unr_hecke hμ
  rw [localChar_mul, hr] at e6
  exact hθ (-(t * I + z) - r) (by
    rw [sub_eq_add_neg, nu_add, nu_neg r, ← e6]
    exact (mul_inv_cancel_right (G := Chr (ptV k' w₀)) _ _).symm)
end BaseChangeAndInduction
