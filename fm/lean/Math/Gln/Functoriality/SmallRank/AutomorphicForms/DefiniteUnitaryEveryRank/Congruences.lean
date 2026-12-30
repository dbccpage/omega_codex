import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryEveryRank.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryEveryRank.CoefficientSystems
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.Congruences

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedSectionVars false

namespace AutomorphyLifting
namespace E
namespace AutomorphicCongruenceAllRanks
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
noncomputable section

variable {l : ℕ} [Fact l.Prime] {a : ℕ} {K : Fld} [NumberField K]
  (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) {ι : Ql l ≃+* ℂ} {wt : (K →+* ℂ) → Fin a → ℤ} (𝒟 : UD0 𝒢 ι wt)
  {Q : Finset (Pl K)} {J : ∀ w : Pl K, Subgroup (Gv w a)} {η : ∀ w : Pl K, Gv w a → Ql l}

theorem hecke_degree_one_eq_trace_frobenius_smul_everyRank (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η) {w : Pl K} (hw : Good 𝒢 Q w) {ϖ : (Fv w)ˣ} (hϖ : Unif ϖ)
    {P : Ideal Zb} (hP : Ov w P) {φ : G} (hφ : IsFrob K P φ) (x : 𝒟.X) {f : GlobalFunctionSpaceEveryRank 𝒢 𝒟}
    (hf : f ∈ 𝒟.V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η) :
    Th 𝒢.D w (Ql l) _ (diagonalPowerOnSet ϖ (firstS a 1)) f = (gen (𝒟.r x) φ⁻¹).val.trace • f := by
  by_cases h0 : f = 0
  · rw [h0, map_zero, smul_zero]
  have hI : f ∈ 𝒟.V x ⊓ _root_.TameTaylorWilesSystems.Iso (𝒢.D.tr w (Ql l) _) (Kx w a) 1 :=
    ⟨hf.1, (IwahoriCharacters.mem_Iso _).2 fun h hh => by rw [tr_eq_self_of_mem_SJ_everyRank 𝒢 𝒟 hA hw hf.2 h hh]; simp⟩
  have hl : (l : Zb) ∉ P := fun h => hw.nl ((ReducedTraces.natCast_mem_iff_of_over hP l).1 h)
  exact (𝒟.sph x w P hw.gd hP hl ((Submodule.ne_bot_iff _).2 ⟨f, hI, h0⟩)).2 ϖ φ hϖ hφ f hI

theorem congB0_of_formsFreeBaseChange_everyRank (hFm : _root_.TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) : AutomorphyLifting.E.T.CongB0 := by
  intro l a _ K _ ι 𝒢 wt wt' 𝒟 𝒟' Q J η η' hFd _ _ hA hA' hS hη hξ x hx
  have hη1 : ∀ w ∈ Q, ∀ g ∈ J w, ‖η w g‖ ≤ 1 := fun w hw g hg => IntegralAutomorphicCongruence.norm_le_of (hη w hw g hg).1
  have hη2 : ∀ w ∈ Q, ∀ g ∈ J w, ‖η' w g‖ ≤ 1 := fun w hw g hg => IntegralAutomorphicCongruence.norm_le_of (hη w hw g hg).2
  obtain ⟨B⟩ := Bas.ex hFm (repOn_τO 𝒢 𝒟 hA hη1) hS
  obtain ⟨B'⟩ := Bas.ex hFm (repOn_τO 𝒢 𝒟' hA' hη2) hS
  choose ϖ hϖ using fun w : Pl K => _root_.TameTaylorWilesSystems.IntegralEigenvalues₂.exists_unif w
  have r1 := fun u hu => resT_eq 𝒢 𝒟 (η := η) (fun w hw g hg => ⟨hη1 w hw g hg, (hη w hw g hg).1⟩)
    (fun u hu => (hξ u hu).1) (u := u) hu
  have r2 := fun u hu => resT_eq 𝒢 𝒟' (η := η') (fun w hw g hg => ⟨hη2 w hw g hg, (hη w hw g hg).2⟩)
    (fun u hu => (hξ u hu).2) (u := u) hu
  have hΦ : ∀ f ∈ AlgebraicForms₃ 𝒢.Δ (𝒢.D.levelAtPlaces Q J) (resT (τO 𝒢 𝒟 Q η)), f ≠ 0 →
      ∃ φ : (Fin 𝒢.n × Fin 𝒟.d → kl l) →ₗ[kl l] (Fin 𝒢.n × Fin 𝒟'.d → kl l),
        (fun x => φ (f x)) ≠ 0 ∧ (fun x => φ (f x)) ∈ AlgebraicForms₃ 𝒢.Δ (𝒢.D.levelAtPlaces Q J) (resT (τO 𝒢 𝒟' Q η')) := by
    intro f hf h0
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
    obtain ⟨p₀, hp₀⟩ := Function.ne_iff.1 hx₀
    let e₁ : Fin 𝒟'.d := ⟨0, 𝒟'.pos⟩
    refine ⟨componentTransfer p₀.2 e₁, fun h => hp₀ ?_, ⟨fun δ hδ y => by simp only [hf.1 δ hδ], fun u hu y => ?_⟩⟩
    · have := congrFun (congrFun h x₀) (p₀.1, e₁)
      simpa [componentTransfer] using this
    · have := hf.2 u hu y
      simp only at this ⊢
      rw [r1 u hu] at this
      rw [r2 u hu, ← componentTransfer_kronecker_mulVec, this]
  obtain ⟨f₀, hf₀, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
  obtain ⟨x', hx', hc⟩ := congH 𝒢.D (J := IntegralAutomorphicCongruence.GoodPlaceFrobeniusPair 𝒢 Q) (fun p => p.1.1)
    (fun p => diagonalPowerOnSet (ϖ p.1.1) (firstS a 1)) B B'
    (fun p f hf => hecke_mem_integral_forms_everyRank 𝒢 𝒟 hA hη1 p.2.1 _ hf) (fun p f hf => hecke_mem_integral_forms_everyRank 𝒢 𝒟' hA' hη2 p.2.1 _ hf)
    𝒟.V (fun x p => (gen (𝒟.r x) p.1.2.2⁻¹).val.trace) 𝒟'.V (fun x p => (gen (𝒟'.r x) p.1.2.2⁻¹).val.trace)
    (fun x p f hf => hecke_degree_one_eq_trace_frobenius_smul_everyRank 𝒢 𝒟 hA p.2.1 (hϖ _) p.2.2.1 p.2.2.2 x ⟨hf.1, forms_genT_eq_SJ_everyRank 𝒢 𝒟 hη1 ▸ hf.2⟩)
    (fun x p f hf => hecke_degree_one_eq_trace_frobenius_smul_everyRank 𝒢 𝒟' hA' p.2.1 (hϖ _) p.2.2.1 p.2.2.2 x ⟨hf.1, forms_genT_eq_SJ_everyRank 𝒢 𝒟' hη2 ▸ hf.2⟩)
    (fun f hf => by rw [forms_genT_eq_SJ_everyRank 𝒢 𝒟' hη2] at hf ⊢; exact 𝒟'.span Q J η' hA' hf)
    hΦ x f₀ ⟨hf₀.1, (forms_genT_eq_SJ_everyRank 𝒢 𝒟 hη1).symm ▸ hf₀.2⟩ h0
  refine ⟨x', (forms_genT_eq_SJ_everyRank 𝒢 𝒟' hη2) ▸ hx', ?_⟩
  by_contra hnc
  obtain ⟨w, P, φ, hg, hov, hap, hlP, hφ, hne⟩ :=
    IntegralAutomorphicCongruence.exists_isFrob_trace_red_ne (T := ∅) TaylorWilesLevels.splitDense hFd.1 (𝒟.cont x) (𝒟'.cont x') Q hnc
  have good : Good 𝒢 Q w := ⟨hg, fun hq => hap w hq P P hov hov (Same.refl _ _), hap,
    fun h => hlP ((ReducedTraces.natCast_mem_iff_of_over hov l).2 h)⟩
  apply hne
  rw [ReducedTraces.trace_red, ReducedTraces.trace_red]
  refine (ReducedTraces.res_eq_iff _ _).2 ?_
  have := hc ⟨(w, P, φ), good, hov, hφ⟩
  simpa only [ReducedTraces.trace_gen] using this

end
end AutomorphicCongruenceAllRanks

namespace T

theorem autOf0 (hG : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (hF : _root_.TameTaylorWilesSystems.T.FinIdx) (hU : _root_.TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : _root_.TameTaylorWilesSystems.T.Jac)
    (hPs : _root_.TameTaylorWilesSystems.T.Psi) (hL : _root_.TameTaylorWilesSystems.T.PrincipalSeriesOfTraces) (hGl : BaseChangeAndInduction.Glob) : AutomorphyLifting.E.T.AutOf0 :=
  AutomorphicCongruenceAllRanks.autOf0' hG hF hU hJ hPs hL hGl

theorem out0_holds : AutomorphyLifting.E.T.Out0 := by
  intro l a _ K _ ι 𝒢 wt 𝒟 Q J η x w hxg hA hx
  exact ⟨fun P hgd hap hov => AutomorphicCongruenceAllRanks.sph_out 𝒢 𝒟 x hxg hA hx hgd hap hov,
    fun hw hJc => AutomorphicCongruenceAllRanks.iso_q 𝒢 𝒟 x hxg hA hx hw hJc⟩

theorem congB0 (hFm : _root_.TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) : AutomorphyLifting.E.T.CongB0 := AutomorphicCongruenceAllRanks.congB0_of_formsFreeBaseChange_everyRank hFm

end T
end E
end AutomorphyLifting
