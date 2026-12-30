import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.NonSplitPlaces
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.EulerProduct
import Gln.Functoriality.SmallRank.LFunctions.TateThesis.HeckeCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.ArchimedeanPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.GammaFactorInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CentralCharacter02
section
open NumberField Filter Topology Complex
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.CharacterGammaInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction.QuadraticCharacterInduction BaseChangeAndInduction.SupportCharacterSeparation BaseChangeAndInduction.ArchimedeanFunctionalEquation
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {K : Fld} [NumberField K]
theorem continuous_invGammaReal (e : ℕ) : Continuous (RankinSelbergTheory.iR e) := by
  unfold RankinSelbergTheory.iR
  exact (differentiable_Gammaℝ_inv.comp (differentiable_id.add_const _)).continuous
theorem invGammaReal_ne_zero (e : ℕ) {s : ℂ} (h : 0 < s.re) : RankinSelbergTheory.iR e s ≠ 0 := by
  unfold RankinSelbergTheory.iR
  have hp : 0 < (s + ((e % 2 : ℕ) : ℂ)).re := by
    rw [add_re, natCast_re]; positivity
  exact inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hp)
theorem continuousAt_realGammaFactor (e : ℕ) (t : ℝ) {z : ℂ} (h : z.re < 1) : ContinuousAt (gR e (t * I)) z := by
  unfold gR
  refine ContinuousAt.div ?_ ?_ (invGammaReal_ne_zero e (by simp; linarith))
  · exact continuousAt_const.mul ((continuous_invGammaReal e).continuousAt.comp (by fun_prop))
  · exact (continuous_invGammaReal e).continuousAt.comp (by fun_prop)
theorem not_dual_trivial_of_ramified (G : Glob) {ψ : Hecke K} (h : ∃ w, ¬ ψ.Unr w) (t : ℝ) : ¬ RankinSelbergTheory.Du ψ.cusp (Hecke.one K).cusp t := by
  rintro ⟨e, he⟩
  obtain ⟨w, hw⟩ := h
  have he' : (Hecke.one K).cusp.twAbs (t * I) = ψ.cusp.dual := he
  have e1 : localComponentClass ((Hecke.one K).cusp.twAbs (t * I)) w = localComponentClass ψ.cusp.dual w := by rw [he']
  rw [(G K 1 (Hecke.one K).cusp w one_pos).2.2.2.2.2.2.1, (G K 1 ψ.cusp w one_pos).2.2.2.2.2.1, localComponentClass_hecke₂, localComponentClass_hecke₂,
    classDual_character, twist_charClass, localCharacter_one₂, mul_one (nu _ (t * I))] at e1
  have e2 : lch ψ w = nu _ (-(t * I)) := by
    rw [nu_neg, charClass_injective e1, inv_inv (lch ψ w)]
  refine hw fun u hu => ?_
  have e3 : u ∈ F.CompletionUnits w := by
    have h0 : ‖(u : AdelicSymplecticBasics.Fv K w)‖ = _ := LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od (x := ptV K w) u
    rw [hu] at h0
    exact F.mem_completionUnits_iff_ord.2 (neg_eq_zero.1 ((zpow_right_strictMono₀ (LocalCoefficients.Loc.q1 (ptV K w))).injective (h0.symm.trans (zpow_zero _).symm)))
  show lch ψ w u = 1
  rw [e2]; exact nu_unit _ e3
theorem jpssFactors_eq_lPolynomial (G : Glob) {ψ : Hecke K} {P Pd ε} (J : RankinSelbergTheory.AreFiniteLocalFactors ψ.cusp (Hecke.one K).cusp P Pd ε) (w : AutomorphicTensorProduct.Pl K) :
    P w = Lc (lch ψ w) ∧ Pd w = Lc (lch ψ w)⁻¹ := by
  have d := (LE_loc_iff_GD_localComponent G one_pos one_pos).1 (J w)
  rw [localComponentClass_hecke₂, localComponentClass_hecke₂, localCharacter_one₂] at d
  have := gammaData_characters_eq_lPolynomial (WeilDeligneTheory.F.psi_good _) (continuous_heckeChar_localChar ψ w) continuous_const d
  have i1 : (1 : Chr (ptV K w))⁻¹ = 1 := inv_one (G := Chr (ptV K w))
  rw [mul_one (lch ψ w), i1, mul_one (lch ψ w)⁻¹] at this
  exact this
theorem cancel {b F : ℂ → ℂ} (hb : Differentiable ℂ b) (b0 : b ≠ 0) {z : ℂ} (c : ContinuousAt F z)
    (H : ∀ᶠ s in 𝓝 z, b s * F s = 0) : F z = 0 :=
  eq0 c (by
    filter_upwards [ev_ne hb b0 z, H.filter_mono nhdsWithin_le_nhds] with s h1 h2
    exact (mul_eq_zero.1 h2).resolve_left h1)
theorem strip_nhds {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) : ∀ᶠ s : ℂ in 𝓝 z, 0 < s.re ∧ s.re < 1 :=
  ((continuous_re.tendsto z).eventually (lt_mem_nhds h0)).and ((continuous_re.tendsto z).eventually (gt_mem_nhds h1))
theorem heckeL (hS : RankinSelbergTheory.Sha) (hP : RankinSelbergTheory.Part) (hE : RankinSelbergTheory.Ent) (hN : RankinSelbergTheory.LocalFactorsHaveNoPoles₂) (hF : RankinSelbergTheory.GlobalFunctionalEquation₂) (G : Glob) (T : TateG) : HeckeL := by
  intro K _ ψ e t l r u hA hr
  have uc : ψ.cusp.Unitary := (Hecke.unitary_iff _).2 u
  have uo : (Hecke.one K).cusp.Unitary := (Hecke.unitary_iff _).2 fun _ => norm_one
  have hD := not_dual_trivial_of_ramified G hr
  obtain ⟨P0, Pd0, ε0, J0⟩ := BaseChangeAndInduction.TateHarmonicGaussians.exists_rankinSelberg_data_gl_one ψ.cusp (Hecke.one K).cusp
  obtain ⟨a, b, hab⟩ := hF K 1 1 ψ.cusp (Hecke.one K).cusp one_pos one_pos uc uo
  have hG := hab _ _ uc uo (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  obtain ⟨f, fd, df, pf, dfd, pfd, hf, hfd, -⟩ := CuspFormLocalComponents₂.fe2 hS hP hE hN one_pos one_pos uc uo J0 hD hG
  have e1 : ∀ s : ℂ, (fun w : AutomorphicTensorProduct.Pl K => (evq w (Lc (lch ψ w)) s)⁻¹) = fun v => ((P0 v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹ :=
    fun s => funext fun w => by rw [(jpssFactors_eq_lPolynomial G J0 w).1]; rfl
  have e2 : ∀ s : ℂ, (fun w : AutomorphicTensorProduct.Pl K => (evq w (Lc (lch ψ w)⁻¹) s)⁻¹) = fun v => ((Pd0 v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹ :=
    fun s => funext fun w => by rw [(jpssFactors_eq_lPolynomial G J0 w).2]; rfl
  refine ⟨f, fd, df, pf, dfd, pfd, fun s hs => ⟨e1 s ▸ hf s hs, e2 s ▸ hfd s hs⟩, ?_⟩
  intro _ P Pd ε J
  obtain ⟨S', h1, hc⟩ := CuspFormLocalComponents₂.eps_fin hS one_pos one_pos J
  refine ⟨S'.finite_toSet.eventually_cofinite_notMem.mono fun v hv => h1 v hv, fun s h0 h1' => ?_⟩
  obtain rfl : P = P0 := funext fun w => (jpssFactors_eq_lPolynomial G J w).1.trans (jpssFactors_eq_lPolynomial G J0 w).1.symm
  obtain rfl : Pd = Pd0 := funext fun w => (jpssFactors_eq_lPolynomial G J w).2.trans (jpssFactors_eq_lPolynomial G J0 w).2.symm
  obtain ⟨f', fd', df', -, dfd', -, hf', hfd', fe⟩ := CuspFormLocalComponents₂.fe2 hS hP hE hN one_pos one_pos uc uo J hD hG
  have id1 : f' = f := RankinSelbergTheory.C4.ext_lR df' df (LocalHarmonicAnalysis.MirabolicRankinSelberg.ev_lR.2 ⟨1, fun s hs => (hf' s hs).unique (hf s hs)⟩)
  have id2 : fd' = fd := RankinSelbergTheory.C4.ext_lR dfd' dfd (LocalHarmonicAnalysis.MirabolicRankinSelberg.ev_lR.2 ⟨1, fun s hs => (hfd' s hs).unique (hfd s hs)⟩)
  subst id1 id2
  have hE' : (fun s => ∏ᶠ v, ε v s) = fun s => ∏ v ∈ S', ε v s := funext fun s =>
    finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
      by_contra h; exact hv (by show ε v s = 1; rw [h1 v h]; rfl)
  have cE : Continuous fun s => ∏ᶠ v, ε v s := by
    rw [hE']; exact continuous_finsetProd S' fun v _ => hc v
  have db := hG.2.1
  have b0 := hG.2.2.2.1
  have cR : ContinuousAt (fun s => ∏ w, gR (e w) (t w * I) s) s :=
    tendsto_finsetProd _ fun w _ => continuousAt_realGammaFactor (e w) (t w) h1'
  have cC : ContinuousAt (fun s => ∏ w, gC (l w) (r w * I) s) s :=
    tendsto_finsetProd _ fun w _ => continuousAt_complexGammaFactor₄ (l w) (r w) h1'
  have c1 : ContinuousAt (fun z => f' z - (∏ᶠ w, ε w z) * (∏ w, gR (e w) (t w * I) z) * (∏ w, gC (l w) (r w * I) z) * fd' (1 - z)) s :=
    df'.continuous.continuousAt.sub (((cE.continuousAt.mul cR).mul cC).mul
      (dfd'.continuous.comp (continuous_const.sub continuous_id)).continuousAt)
  have := cancel db b0 c1 (by
    filter_upwards [strip_nhds h0 h1'] with z hz
    have h2 := fe (1 - z)
    simp only [sub_sub_cancel] at h2
    rw [(T K ψ u).2 e t l r a b hA hG z hz.1 hz.2] at h2
    linear_combination h2)
  exact sub_eq_zero.1 this
end BaseChangeAndInduction.CharacterGammaInduction
end
end
section
namespace BaseChangeAndInduction
theorem heckeL (hS : RankinSelbergTheory.Sha) (hP : RankinSelbergTheory.Part) (hE : RankinSelbergTheory.Ent) (hN : RankinSelbergTheory.LocalFactorsHaveNoPoles₂) (hF : RankinSelbergTheory.GlobalFunctionalEquation₂) (G : Glob) (T : TateG) : QuadraticCharacterInduction.HeckeL :=
  CharacterGammaInduction.heckeL hS hP hE hN hF G T
theorem gamInd (L : GammaComparisonOverExtensions) (G : Glob) (P : AutomorphicTensorProduct.Places) : QuadraticCharacterInduction.GamInd := CharacterGammaInduction.gamInd L G P
theorem omgFin (P : AutomorphicTensorProduct.Places) : QuadraticCharacterInduction.CentralCharacterFinitePlace := CharacterGammaInduction.omgFin P
end BaseChangeAndInduction
end
