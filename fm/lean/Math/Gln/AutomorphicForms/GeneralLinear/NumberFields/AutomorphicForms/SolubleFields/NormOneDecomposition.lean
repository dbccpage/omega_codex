import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.DescentSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.Cases
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.Multiples

open NumberField Filter Complex RamanujanSelberg
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Soluble
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.Local (lr Has TraceMatchesFrobenius)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.Twisted (eW Outer)
open GeneralLinearForms.ArchimedeanWhittaker (CharacterEntry GaussianGammaProductLeft GaussianGammaProductRight)
open GeneralLinearForms.SelbergMembership (ig)
open GeneralLinearForms.LocalZetaFunction (HasLevelAlong)
open GeneralLinearForms.WhittakerRays (InCuspidalClass)
open Module (finrank)
open GeneralLinearForms.Cuspidal GeneralLinearForms.Cuspidal.Mem GeneralLinearForms.Descent GeneralLinearForms.Soluble.Cases
open GeneralLinearForms.NoTransfers (IsCuspidalSystemOfRank)
open GeneralLinearForms.WhittakerExponentBound (ind)

namespace Ranks
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] {a : Sys k}

theorem hasTraceNormOne_of_cuspidal (h : IsCuspidalSystem a) : HasTraceNormOne a := (isCuspidalSystem_iff_exists_cus.1 h).elim fun S c => ((was k).cuspCondition₂ S a c).2
theorem term {ι : Type} [Fintype ι] {φ : ι → Pl k → ℂ} {ψ : Pl k → ℂ} {c : ℂ} (b : ∀ i, Bd (φ i)) (bψ : Bd ψ) (h : HasMeanInnerProduct (∑ i, φ i) ψ c) (c0 : c ≠ 0) :
    ∃ i, ¬ HasMeanInnerProduct (φ i) ψ 0 := by
  by_contra n
  push Not at n
  exact c0 (by simpa using Pair.unique h (Pair.sum_l (auxiliary_assembly_step_holds k) _ φ (fun _ => 0) bψ fun i _ => ⟨b i, n i⟩))

variable (Z : Scene)
theorem ring (k : Type) [Field k] [NumberField k] : LanglandsGroupStatements.Ring (Z.R k) := (Z.rules.ring k).1
theorem bd_rep (h : Z.R k a) : Bd (LanglandsGroupStatements.tr a) := (auxiliary_assembly_step_holds k).tm _ ((ring Z k).tm _ h)
theorem rep_sum {ι : Type} (s : Finset ι) (ρ : ι → Sys k) (h : ∀ i ∈ s, Z.R k (ρ i)) : Z.R k (∑ i ∈ s, ρ i) :=
  Finset.sum_induction ρ (Z.R k) (Z.rules.ring k).2.2 (Z.rules.ring k).2.1 h
theorem pieces (h : Z.R k a) : ∃ (m : ℕ) (ρ : Fin m → Sys k), (∀ t, Z.R k (ρ t) ∧ HasTraceNormOne (ρ t)) ∧ a =ᶠ[cofinite] ∑ t, ρ t :=
  have ⟨m, ρ, b, c⟩ := (ring Z k).split a h
  ⟨m, ρ, b, eq_of_close (ring Z k) h (rep_sum Z _ _ fun t _ => (b t).1) (close_of_ev (by rwa [tr_sum]))⟩

variable [Algebra k K] [IsGalois k K] (p : (finrank k K).Prime) (g : GoodField K)
include g in
omit [IsGalois k K] in
theorem rep_ind {c : Sys K} (h : IsWeaklyAutomorphic c) : Z.R k (ind K c) := (Z.moves k K).1 _ ((Z.rules.good K g _).2 h)
include p g
theorem weaklyAutomorphic_res_of_or (h : IsWeaklyAutomorphic a ∨ Z.R k a) : IsWeaklyAutomorphic (res K a) :=
  h.elim (weaklyAutomorphic_res_of_weakBaseChange (Cyclic.main k K p).2) fun h => (Z.rules.good K g _).1 ((Z.moves k K).2 _ h)
omit g in
theorem cases : Soluble.Cases k K Z.R := s_cases Cyclic.s_eta _ Z.rules k K p
end Ranks

end GeneralLinearForms.OneLevel
