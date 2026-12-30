import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.NiceFamilies
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.UnitaryComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.CMFields.GlobalInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
open NumberField Filter Complex
open scoped Classical Pointwise Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.Cv.CvG
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc
variable {F K : Fld} [NumberField F] [NumberField K]
theorem parameter_character_induced (h : F ≤ K) (ψ : LocalParameterFamily K) (Θ : PrimeIndexedFunctionSystem) (eq : ∀ s ∈ Gal K, ∀ P g, Θ (s • P) (s * g * s⁻¹) = Θ P g)
    (hψ : ∀ w, chP _ (ψ w) = Θ (ptV K w).P) (v : AutomorphicTensorProduct.Pl F) : chP _ (indFin h ψ v) = IndS F K Θ (ptV F v).P := funext fun g => by
  have := gal_fi (N := K) inferInstance
  let _ : Fintype (Gal F ⧸ (Gal K).subgroupOf (Gal F)) := Fintype.ofFinite _
  rw [parameterCharacter_eq_invariant weil, AutomorphicRepresentationsGL.CM.Z_indFin h ψ _ v (reps_out (Gal F) (Gal K)), IndS, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hr : (t.out : G) ∈ Gal F := t.out.2
  generalize (t.out : G) = r at hr
  obtain ⟨w, u, hu, e⟩ := AutomorphicRepresentationsGL.CM.exists_pt K (WeilDeligneTheory.max_smul r⁻¹ (ptV F v).max)
  have o : WeilDeligneTheory.Ov (ptV F v) (ptV K w) (u⁻¹ * r⁻¹) :=
    ⟨h, (Gal F).mul_mem (inv_mem (Gal_anti h hu)) (inv_mem hr), by rw [mul_smul, e, inv_smul_smul]⟩
  rw [AutomorphicRepresentationsGL.CM.Tg_eq_Z_conj ψ _ hu e, e, ← eq u⁻¹ (inv_mem hu), inv_smul_smul, inv_inv, ← hψ]
  by_cases m : u⁻¹ * (r⁻¹ * g * r) * u ∈ (ptV K w).W
  · rw [parameterCharacter_eq_invariant weil, LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.tau_eq_tau_conj_of_over o m]
    group
  · rw [Z_not _ _ _ m, LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_eq_zero_of_not_mem _ m]
theorem isobaric_system_eq_parameter_character (A : Isob K) (v : AutomorphicTensorProduct.Pl K) : wS A (ptV K v).P = chP _ (LocalLanglandsCorrespondence.isobaricParamAtPlace A v) := by
  rw [wS, dif_pos (ptV K v).max]
  exact LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.isobaricChar_point (ptV K v) A
theorem parameterLFactorInv_of_not_unramified {x : Pt} {φ : Par x} (h : ∀ a ∈ φ, ¬ IsUnramifiedIrreducible a.1.1) (s) : ParameterLFactorInv (l := locOf x) φ s = 1 :=
  Multiset.prod_eq_one fun b hb => by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
    exact if_neg (h a ha)
end CvG
open CvG
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc
theorem gFE (hI : LocalFactorInductivity) (hx : TotallyRealFunctoriality.MbX) (I : AutomorphicTensorProduct.In) (Z : SupercuspidalCorrespondenceExists) (hW : WsA) : GlobalFunctionalEquationOfPair := by
  intro F K _ _ h tc n
  obtain ⟨c, c0, H⟩ := desc hI h n
  refine ⟨c, c0, ?_⟩
  rintro S σ Θ φ e u l z e' u' l' z' hn uS uσ sy ⟨par, unr⟩ ⟨-, -, tm⟩ ⟨Y, uY, wY, iY⟩ i i' ⟨v₀, -, hv⟩
  have O := fun w => LocalCoefficients.Det.parOps Z σ.rk (ptV K w) σ.f
  have sm : ∀ w, LocalLanglandsCorrespondence.SmP (tp σ φ w) := fun w => LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.smP_tenP (tm w) (par w).1
  have dn : ∀ w, parameterDim (l := locOf _) (tp σ φ w) = n := fun w => by
    rw [tp, (LocalCoefficients.wlf.laws _).dim_tensorParameter, (par w).2.2.1, (O w).2.2.2.2.1, mul_comm, hn]
  have ch : ∀ w, chP _ (tp σ φ w) = (Θ * wS {σ}) (ptV K w).P := fun w => by
    rw [tp, LocalLanglandsCorrespondence.recs.chP_tenP, Pi.mul_apply, (par w).2.2.2, isobaric_system_eq_parameter_character, mul_comm]
    simp [LocalLanglandsCorrespondence.parI]
  have eY : LocalLanglandsCorrespondence.isobaricParamAtPlace Y = indFin h (tp σ φ) := funext fun v =>
    LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.par_eq LocalLanglandsCorrespondence.exP (LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.smooth_parI (LocalLanglandsCorrespondence.uniP_of_in I) Z uY v) (LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.smooth_indFin h sm v) (by
      rw [← isobaric_system_eq_parameter_character, wY, parameter_character_induced h _ _ (fun s hs P g => ?_) ch]
      simp only [Pi.mul_apply, sy.2.2 s hs, (hW K {σ} {σ}).1.2.2 s hs])
  refine H _ _ sm dn ?_ (eY ▸ isEntireWithFunctionalEquation_congr (isEntireWithFunctionalEquation_isobaric Z hx v₀ Y uY fun s => ?_) (arch h i i' iY))
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ae⟩ := BaseChangeAndInduction.Main.glob K σ.rk σ.f (Classical.arbitrary _) σ.2
    filter_upwards [ae, unr, LocalCoefficients.wlf.psi.ae K] with w a b d s
    exact LocalCoefficients.wlf.eps.unr _ _ _ s (LocalCoefficients.wlf.psi.std _).2 d ((LocalCoefficients.wlf.laws _).unramified_tensorParameter ((O w).2.2.2.2.2.1.1 a) b)
  · obtain ⟨lam, -, -, L⟩ := hI F K h
    rw [eY, ((L _ n v₀ dn).2 s).1, Finset.prod_eq_one fun w hw => parameterLFactorInv_of_not_unramified (hv w (BaseChangeAndInduction.mem_placesOver₆.1 hw)) s]
    exact one_ne_zero
end SolubleTowers.Cv
