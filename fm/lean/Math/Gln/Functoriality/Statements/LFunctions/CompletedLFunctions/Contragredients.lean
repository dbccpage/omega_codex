import Gln.Functoriality.Statements.Statements.CompletedLFunctions.ComparisonStatements
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.StrongMultiplicityOne
import Gln.Functoriality.Statements.ArchimedeanExactness.FrobeniusMatching
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.FinitePart
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.MatchedContragredients
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open AutomorphicRepComparison (IsRepresentationOfModelCuspForm AutomorphicHypotheses)
open AutomorphicRepresentation (Rep)
open CompletedLFunctionResults (contra Contra IsAbs)
open RamanujanSelberg (satR)
section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}
theorem satake_eq_of_heckeEigenvalues (π : Cusp k (Fin n)) {v : RamanujanSelberg.Pl k} {α : Fin n → ℂ} (h : HeckeM (π.loc v) α) : satR π v = ms α :=
  (RamanujanSelberg.satakeLocalComponentProperties_holds k n π v).2.2.2 α h
theorem ae_sph (π : Cusp k (Fin n)) : ∀ᶠ v in cofinite, (π.loc v).Sph := by
  obtain ⟨S, α, h⟩ := RankinSelbergTheory.GammaVerticalStrips.ex_sat π
  filter_upwards [S.finite_toSet.eventually_cofinite_notMem] with v hv
  exact (h v hv).1
theorem ae_dual (π : Cusp k (Fin n)) : ∀ᶠ v in cofinite, satR π.dual v = (satR π v).map (·⁻¹) := by
  obtain ⟨S, α, h⟩ := RankinSelbergTheory.GammaVerticalStrips.ex_sat π
  obtain ⟨γ, h', e⟩ := RankinSelbergTheory.HeckeEigenvalueBound.sat_dual h
  filter_upwards [S.finite_toSet.eventually_cofinite_notMem] with v hv
  have hv' : v ∉ S := hv
  rw [satake_eq_of_heckeEigenvalues _ (h' v hv'), satake_eq_of_heckeEigenvalues _ (h v hv'), e v hv']
  simp only [ms, Multiset.map_map, Function.comp_def, Pi.inv_apply]
theorem ae_tw (π : Cusp k (Fin n)) (z : ℂ) :
    ∀ᶠ v in cofinite, satR π v = (satR (π.twAbs z) v).map (· * (SymplecticTransfer.qv v : ℂ) ^ z) := by
  obtain ⟨S, α, h⟩ := RankinSelbergTheory.GammaVerticalStrips.ex_sat π
  obtain ⟨S', β, h'⟩ := RankinSelbergTheory.GammaVerticalStrips.ex_sat (π.twAbs z)
  filter_upwards [S.finite_toSet.eventually_cofinite_notMem, S'.finite_toSet.eventually_cofinite_notMem] with v hv hv2
  have hv' : v ∉ S := hv
  have hv2' : v ∉ S' := hv2
  rw [satake_eq_of_heckeEigenvalues _ (h v hv'), satake_eq_of_heckeEigenvalues _ (h' v hv2'), RankinSelbergTheory.GammaVerticalStrips.satake_multiset_twAbs (h v hv') (h' v hv2')]
  simp only [ms, Multiset.map_map, Function.comp_def]
theorem q_ne (v : RamanujanSelberg.Pl k) (t : ℝ) : ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ ((t : ℂ) * I) ≠ 0 := by
  have : ((SymplecticTransfer.qv v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ v).ne'
  exact fun h => this ((Complex.cpow_eq_zero_iff _ _).1 h).1
theorem twist_eq_dual_iff_satake (π π' : Cusp k (Fin n)) (hn : 0 < n) (t : ℝ) : π'.twAbs (t * I) = π.dual ↔
    ∀ᶠ v in cofinite, satR π' v = (satR π v).map fun z => ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ ((t : ℂ) * I) / z := by
  have mm : ∀ (v : RamanujanSelberg.Pl k) (a : Multiset ℂ), (a.map (·⁻¹)).map (· * ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ ((t : ℂ) * I)) =
      a.map fun z => ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ ((t : ℂ) * I) / z := fun v a => by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp [div_eq_mul_inv, mul_comm]
  constructor
  · intro e
    filter_upwards [ae_tw π' (t * I), ae_dual π] with v h1 h2
    rw [h1, e, h2, mm]
  · intro h
    refine AutomorphicRepComparison.CuspFormMultiplicityOne.cusp_eq_of_satake_eventually_eq _ _ hn ?_
    filter_upwards [h, ae_tw π' (t * I), ae_dual π] with v h0 h1 h2
    have inj : Function.Injective (· * ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ ((t : ℂ) * I)) := mul_left_injective₀ (q_ne v t)
    refine Multiset.map_injective inj ?_
    rw [h2, mm, ← h0, ← h1]
end
section
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K] {rec : LocalCorrespondence.Rec} {n n' : ℕ}
theorem q_eq (σ : k ≃+* K) (v : RamanujanSelberg.Pl K) : RamanujanSelberg.q v = SymplecticTransfer.qv (plE σ v) := by
  simp only [RamanujanSelberg.q, SymplecticTransfer.qv]
  rw [ArchimedeanWeilGroup.FrobeniusMatchingOnModel.norm_eq σ (plE σ v) v rfl, Ideal.absNorm_apply, Submodule.cardQuot_apply]
theorem sat_eq {σ : k ≃+* K} {ρ : Rep K n} {π : Cusp k (Fin n)} (L : IsRepresentationOfModelCuspForm rec σ ρ π) {v : RamanujanSelberg.Pl K} {a : Multiset ℂ}
    (h : ρ.HasSatakeParameters v a) : a = satR π (plE σ v) := (((L.sat v a).1 h).2).symm
theorem sats {σ : k ≃+* K} {ρ : Rep K n} {π : Cusp k (Fin n)} (L : IsRepresentationOfModelCuspForm rec σ ρ π) :
    ρ.HasSatakeFamily fun v => satR π (plE σ v) := by
  have := (plE σ).injective.tendsto_cofinite.eventually (ae_sph π)
  filter_upwards [this] with v h
  exact (L.sat v _).2 ⟨h, rfl⟩
end
end CompletedLFunctionTheory.MatchedContragredients
