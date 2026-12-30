import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.UnramifiedTwists
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.SolubleTowers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Pairs (Place Datum rankinSelbergData IsRatio HasFactors)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

theorem s_rules [Footing] {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} (H : Setting t L R) : St_rules t R := by
  obtain ⟨R₀, r, A, h⟩ := Deligne.s_laws
  obtain ⟨h, -, l⟩ := h K
  replace l : Deligne.LawsAt R₀ t := l p t
  have k := H.good
  have := Main.Top.s_Ra_adelesLocallyCompact ℚ
  obtain ⟨lo, all⟩ := h k
  obtain ⟨gl, -⟩ := Footing.fields.1.2.2.2.2 K k
  have u {γ : Sys K} (w : IsWeaklyAutomorphic γ) (g : CompletionLanglandsSubgroup t) : R t γ g = R₀ t γ g := lo.parameters.2.1 R₀ R lo.parameters.1 H.recAt p t γ w g g.2
  refine ⟨⟨gl.products.1, Link.G.t1 gl.ramanujan.1, gl.ramanujan.1, all.1, lo.constants.2.2.1, GodementJacquetLocalFactors.epsilon K all.1.2.1⟩, fun γ δ g w e => ?_, fun Y γ g h => ?_,
    fun γ w => ?_, fun y => ?_⟩
  · rw [u w, u ((Descent.was K).congr _ _ w e), l.congr _ _ w (.inl k) e]
  · rw [u (gl.systems.sat Y γ h).1, l.sum Y γ k h, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (u (Deligne.ArtinMapAndLocalConstantLaws.weaklyAutomorphic_satake_of_eigen ((Deligne.ArtinMapAndLocalConstantLaws.members h).1 i)) g).symm
  · obtain ⟨a, b⟩ := l.bar γ w (.inl k)
    exact ⟨a, fun g => by rw [u w, u a, b]; rfl⟩
  · obtain ⟨χ, h, e⟩ := Deligne.NormTwistShift.exists_norm K y
    rw [show (ch fun u : Pl K => qs u (y * I)) = Deligne.system χ from funext fun u => (Deligne.ArtinMapAndLocalConstantLaws.system_eq (e u)).symm]
    refine ⟨l.hecke χ h, fun g => ?_⟩
    rw [u (l.hecke χ h), Deligne.NormTwistShift.par_norm r l H.place h (e v), nu]
    congr 1; push_cast; ring

end GeneralLinearForms.LocalBijection
