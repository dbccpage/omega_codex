import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.NonSplitPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.RamifiedGammaFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicPrimeDegree
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.GaloisGroups
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.HeckeLFunction
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.LocalMatching
import Gln.Functoriality.SmallRank.LFunctions.QuadraticBaseChangeGL2.GammaIntegrals
section
open NumberField Filter Complex Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.RamifiedMonomialFactors
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction.QuadraticCharacterInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {K : Fld} [NumberField K]
theorem localChar_hecke_one₂ (w : AutomorphicTensorProduct.Pl K) : lch (Hecke.one K) w = 1 := by
  ext b; simp [localCharacter_apply, Hecke.one]
theorem gammaData_hecke_localComponents [Fact CharCusp] (χ χ' : Hecke K) (w : AutomorphicTensorProduct.Pl K) {P Pd : ℂ[X]} {ε : ℂ → ℂ}
    (L : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (χ.cusp.loc w) (χ'.cusp.loc w) (ψv w) P Pd ε) :
    G.IsClassRankinSelbergData (x := ptV K w) (ψv w) (ch (lch χ w)) (ch (lch χ' w)) P Pd ε := by
  have Gd : GoodPsi (ptV K w) (ψv w) := WeilDeligneTheory.F.psi_good _
  have c := cuspidal_charClass (continuous_heckeChar_localChar χ w)
  have c' := cuspidal_charClass (continuous_heckeChar_localChar χ' w)
  have e : cl (χ.cusp.loc w) = ch (lch χ w) := localComponentClass_hecke₂ χ w
  have e' : cl (χ'.cusp.loc w) = ch (lch χ' w) := localComponentClass_hecke₂ χ' w
  exact ⟨1, 1, χ.cusp.loc w, χ'.cusp.loc w, BaseChangeAndInduction.G.irreducibleGeneric_of_generic_class (e ▸ c.pos) (e ▸ c.gp Gd),
    BaseChangeAndInduction.G.irreducibleGeneric_of_generic_class (e' ▸ c'.pos) (e' ▸ c'.gp Gd), e, e', L⟩
theorem q_mono {q : ℝ} (hq : 0 < q) (f : ℕ) (n : ℤ) (s z : ℂ) :
    (((q ^ f : ℝ)) : ℂ) ^ (-((n : ℂ) * (s + z))) = ((q : ℂ) ^ (-z) * (q : ℂ) ^ (-s)) ^ (n * (f : ℤ)) := by
  have L : ∀ r : ℝ, 0 < r → ∀ u : ℂ, (r : ℂ) ^ u = Complex.exp (Real.log r * u) := fun r hr u => by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hr.ne'), Complex.ofReal_log hr.le]
  rw [L _ (pow_pos hq f), L q hq, L q hq, ← Complex.exp_add, ← Complex.exp_int_mul, Real.log_pow]
  congr 1; push_cast; ring
theorem ramifiedPlaceMonomialFactors_holds : RamifiedPlaceMonomialFactors₂ := by
  intro k k' _ _ s σ η C _ χ v w hov hr
  have Gd : GoodPsi (ptV k' w) (ψv w) := WeilDeligneTheory.F.psi_good _
  have hw : und C.le w = v := mem_placesOver₆.1 (by rw [hov]; exact Finset.mem_singleton_self w)
  have hc := continuous_heckeChar_localChar χ w
  obtain ⟨c, n, c0, hg⟩ := BaseChangeAndInduction.QuadraticBaseChangeDatum.gam_ram Gd hc (fun z e => hr ⟨z, e⟩)
  refine ⟨c, n * (fd C.le w : ℤ), c0, fun μ hμ P' Pd' ε' L => ?_⟩
  obtain ⟨z, hz⟩ := unr_of_hecke hμ
  have hφ : lch (χ.mul (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le μ)) w = nu (ptV k' w) z * lch χ w := by
    rw [localCharacter_mul, localCharacter_nmH_eq_characterCompNorm hw, hz, characterCompNorm_nu hw]; exact mul_comm (lch χ w) (nu (ptV k' w) z)
  have hram : ¬ Unr (nu (ptV k' w) z * lch χ w) := fun h => hr (by
    have := unr_mul (unr_inv ⟨z, rfl⟩ : Unr (nu (ptV k' w) z)⁻¹) h
    rwa [inv_mul_cancel_left (nu (ptV k' w) z) (lch χ w)] at this)
  have d := gammaData_hecke_localComponents _ _ w L
  rw [hφ, localChar_hecke_one₂] at d
  have hcn := (nu_cont z).mul hc
  obtain ⟨p1, p2⟩ := gammaData_characters_eq_lPolynomial Gd hcn continuous_const d
  have e1 : P' = 1 := by rw [p1, mul_one (nu (ptV k' w) z * lch χ w), lc_ram hram]
  have e2 : Pd' = 1 := by
    have e3 : (nu (ptV k' w) z * lch χ w)⁻¹ * (1 : Chr (ptV k' w))⁻¹ = (nu (ptV k' w) z * lch χ w)⁻¹ := by
      rw [inv_one (G := Chr (ptV k' w)), mul_one ((nu (ptV k' w) z * lch χ w)⁻¹)]
    rw [p2, e3, lc_ram fun h => hram (by
      have := unr_inv h; rwa [inv_inv (nu (ptV k' w) z * lch χ w)] at this)]
  subst e1 e2
  refine ⟨rfl, rfl, fun t => ?_⟩
  have c1 : Cu (ch (1 : Chr (ptV k' w))) := cuspidal_charClass continuous_const
  have c2 : Cu (ch (lch χ w)) := cuspidal_charClass hc
  have g1 := congrFun (d.gam Gd) t
  rw [← twist_charClass, gam_nu Gd z c2.pos c1.pos (c2.gp Gd) (c1.gp Gd)] at g1
  simp only [evq, eval_one, mul_one, div_one] at g1
  have hu : ((μ.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) = ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-z) := by
    have := nu_unif (x := ptV k v) z
    rw [← hz] at this; exact this
  have hq : SymplecticTransfer.qv (ptV k' w).v = SymplecticTransfer.qv v ^ fd C.le w := by
    have := qv_eq_qv_placeUnder_pow_residueDegree C.le w; rw [hw] at this; exact this
  rw [← g1, hg, hu, hq, q_mono (SymplecticTransfer.residueCard_pos₃ v)]
end BaseChangeAndInduction.RamifiedMonomialFactors
end
end
section
namespace BaseChangeAndInduction
theorem ramifiedPlaceMonomialFactors : QuadraticCharacterInduction.RamifiedPlaceMonomialFactors₂ := RamifiedMonomialFactors.ramifiedPlaceMonomialFactors_holds
end BaseChangeAndInduction
end
section
open NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem exists_not_splitIn (C : CycExt k k' 2 s σ η) : ∃ v : Pl k, ¬ SplitIn C.le v := by
  have hC : CharactersWithLocalConditions.Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  have hn : s ∉ Gal k' := fun m => by
    obtain ⟨ξ, hξ, h1⟩ := C.hom
    have e := (hξ ⟨s, C.mem⟩).2 m
    rw [h1] at e
    exact absurd (Multiplicative.ofAdd.injective (e.trans ofAdd_zero.symm)) (by decide)
  obtain ⟨P, hP, -, -, φ, hFr, hg⟩ := hC k k' inferInstance (galOver_of_cyc C) s C.mem ∅ (by simp)
  have hφn : φ ∉ Gal k' := fun m => hn (by
    have := mul_mem m hg
    simpa using this)
  let v : Pl k := ⟨P.under (𝓞 k), inferInstance, CharactersWithLocalConditions.under_ne_bot k P⟩
  exact ⟨v, fun e => hφn ((BaseChangeAndInduction.Q.splitIn_iff C.le v).1 e P hP rfl ⟨BaseChangeAndInduction.Ch.frob_dec hFr, hFr.1⟩)⟩
theorem not_unramified_comp_norm (P : Places) (C : CycExt k k' 2 s σ η) {v : Pl k} {w : Pl k'} (hw : und C.le w = v)
    {ξ : Chr (ptV k v)} (hξ : Continuous ξ) (hc : cond (ptV k v) (lch η v) < cond (ptV k v) ξ) :
    ¬ QuadraticCharacterInduction.Unr (cN C.le w ξ) := by
  rintro ⟨z, hz⟩
  have e : cN C.le w ξ = cN C.le w (nu _ z) := hz.trans ((QuadraticCharacterInduction.quadratic_place_above_properties P C hw).2.2.1 z).symm
  obtain ⟨j, hj⟩ := (BaseChangeAndInduction.characterCompNorm_eq_iff P C Nat.prime_two hw hξ (nu_cont _)).1 e
  refine absurd (ClassFieldsTheory.D.cond_le fun u hu => ?_) (not_le.2 hc)
  have h1 : lch η v u = 1 := ClassFieldsTheory.D.cond_spec (BaseChangeAndInduction.continuous_heckeChar_localChar η v) u hu
  have h2 : nu (ptV k v) z u = 1 := QuadraticCharacterInduction.nu_unit z (F.mem_completionUnits_iff_ord.2 (F.completion_ord_eq_iff.2 (by simpa using hu.1)))
  have h3 := DFunLike.congr_fun hj u
  simpa [h1, h2] using h3.symm
theorem twist_ramified (P : Places) : QuadraticCharacterInduction.TwRam := by
  intro k k' _ _ s σ η C _ χ
  obtain ⟨v, hv⟩ := exists_not_splitIn C
  obtain ⟨w, hw⟩ := (QuadraticCharacterInduction.not_splitIn_iff_exists_ov_eq_singleton P C v).1 hv
  have hw' : und C.le w = v := mem_placesOver₅.1 (by rw [hw]; exact Finset.mem_singleton_self w)
  by_cases hr : QuadraticCharacterInduction.Unr (lch χ w)
  · obtain ⟨z, hz⟩ := hr
    choose ξ c f e g using fun u : Pl k => TensorLocalData.ex_even (ptV k u) (cond (ptV k u) (lch η u) + 1)
    obtain ⟨θ, hθ, h⟩ := TensorLocalData.glob_S {v} ξ c f
    refine ⟨θ, hθ, v, hv, fun w₁ hm hu => ?_⟩
    rw [hw, Finset.mem_singleton] at hm
    subst hm
    rw [BaseChangeAndInduction.localCharacter_mul, BaseChangeAndInduction.localCharacter_nmH_eq_characterCompNorm hw', h v (Finset.mem_singleton_self v), hz] at hu
    have h2 := QuadraticCharacterInduction.unr_mul (QuadraticCharacterInduction.unr_inv (⟨z, rfl⟩ : QuadraticCharacterInduction.Unr (nu (ptV k' w₁) z))) hu
    rw [inv_mul_cancel_left (G := Chr (ptV k' w₁))] at h2
    exact not_unramified_comp_norm P C hw' (c v) (Nat.lt_of_succ_le (g v)) h2
  · refine ⟨Hecke.one k, TensorLocalData.fin0_one, v, hv, fun w₁ hm hu => ?_⟩
    rw [hw, Finset.mem_singleton] at hm
    subst hm
    rw [BaseChangeAndInduction.localCharacter_mul, BaseChangeAndInduction.localCharacter_nmH_eq_characterCompNorm hw', TensorLocalData.localChar_hecke_one, BaseChangeAndInduction.characterCompNorm_one, TensorLocalData.char_mul_one] at hu
    exact hr hu
end AutomorphicTensorProduct
end
end
section
namespace BaseChangeAndInduction
theorem ai2 (cp : CPS2) (T : TateG) (L : GammaComparisonOverExtensions) (gl : Glob) (P : AutomorphicTensorProduct.Places) (WO : WeakLiftFormalProperties) (UW : WeakLiftUnitarity)
    (hS : RankinSelbergTheory.Sha) (hP : RankinSelbergTheory.Part) (hE : RankinSelbergTheory.Ent) (hN : RankinSelbergTheory.LocalFactorsHaveNoPoles₂) (hF : RankinSelbergTheory.GlobalFunctionalEquation₂) : AI2 :=
  QuadraticCharacterInduction.quadraticInduction_of_hypotheses cp P gl T WO UW AutomorphicTensorProduct.archimedean_family_holds (AutomorphicTensorProduct.twist_ramified P) (heckeL hS hP hE hN hF gl T) (omgFin P) (locMatch' L gl P) ramifiedPlaceMonomialFactors
end BaseChangeAndInduction
end
