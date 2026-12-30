import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.Defs
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Clauses
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.PlaceComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SolubleSteps
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TowerTensorProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.TensorProduct
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.MaassForms
import Gln.Functoriality.Statements.AutomorphicForms.BaseChangeCuspidality.GaloisConjugate
import Gln.Functoriality.Statements.Assembly.AdmissibleFields.MainTheorem
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace TransferCuspidality
namespace TensorInfinitesimalCharacter
theorem core (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) {F : Type} [Field F] [NumberField F] (adm : SolubleTowers.Admissible F) (π π' ρ : AutomorphicRepresentationsGL.UC F)
    (h : ∀ᶠ v in cofinite, RamanujanSelberg.sph π v ∧ RamanujanSelberg.sph π' v ∧ RamanujanSelberg.sph ρ v ∧ RamanujanSelberg.sat ρ v = AutomorphicTensorProduct.tens (RamanujanSelberg.sat π v) (RamanujanSelberg.sat π' v))
    (τ : F →+* ℂ) : RamanujanSelberg.inf ρ τ = (RamanujanSelberg.inf π τ).bind fun z => (RamanujanSelberg.inf π' τ).map (z + ·) := by
  obtain ⟨k, k', _, _, _, s, σ, -, -, -, -, hAd, -⟩ := SolubleTowers.modelsInAlgClosure_of_towers SolubleTowers.twF F F
  obtain ⟨pl, -, hd, -⟩ := RamanujanSelberg.ClauseTransportFieldIso.setup RamanujanSelberg.tr s
  obtain ⟨x, rx⟩ := hd π
  obtain ⟨x', rx'⟩ := hd π'
  obtain ⟨y, ry⟩ := hd ρ
  have W : AutomorphicTensorProduct.IsWeakTensorProduct₂ {TotallyRealFunctoriality.ofUnitaryCusp x} {TotallyRealFunctoriality.ofUnitaryCusp x'} {TotallyRealFunctoriality.ofUnitaryCusp y} := by
    filter_upwards [pl.symm.injective.tendsto_cofinite.eventually h] with w hw
    obtain ⟨a, b, c, e⟩ := hw
    rw [AutomorphicTensorProduct.isobaric_satake_singleton, AutomorphicTensorProduct.isobaric_satake_singleton, AutomorphicTensorProduct.isobaric_satake_singleton]
    have e1 := rx.hsat _ a
    have e2 := rx'.hsat _ b
    have e3 := ry.hsat _ c
    rw [Equiv.apply_symm_apply] at e1 e2 e3
    exact e3.trans (e.trans (by rw [← e1, ← e2]; rfl))
  have := ClosedImplications.SO.M.infta hG k {TotallyRealFunctoriality.ofUnitaryCusp x} {TotallyRealFunctoriality.ofUnitaryCusp x'} {TotallyRealFunctoriality.ofUnitaryCusp y} (hAd adm) (TotallyRealFunctoriality.unitary_singleton_unitaryCusp x) (TotallyRealFunctoriality.unitary_singleton_unitaryCusp x')
    (TotallyRealFunctoriality.unitary_singleton_unitaryCusp y) W (τ.comp (s : k →+* F))
  rw [SolubleTowers.E3.infChar_singleton_ofUnitaryCusp, SolubleTowers.E3.infChar_singleton_ofUnitaryCusp, SolubleTowers.E3.infChar_singleton_ofUnitaryCusp, rx.hinf, rx'.hinf, ry.hinf] at this
  exact this
end TensorInfinitesimalCharacter
theorem infinityTypeOfTensor_holds (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : InfinityTypeOfTensor := by
  intro F _ _ adm f f' a a' hf hf' g hg
  obtain ⟨π, -, hπS, hπI, -⟩ := RamanujanSelberg.dnF F f
  obtain ⟨π', -, hπS', hπI', -⟩ := RamanujanSelberg.dnF F f'
  obtain ⟨ρ, hρn, hρS, -, -⟩ := RamanujanSelberg.dnF F g
  obtain ⟨g', hn, hS, hI⟩ := RamanujanSelberg.up F ρ
  refine ⟨g', hn.trans hρn, fun v c hc => ?_, fun τ l l' hl hl' => ?_⟩
  · obtain ⟨s1, s2⟩ := hρS v c hc
    rw [← s2]
    exact hS v s1
  · rw [← hπI τ l hl, ← hπI' τ l' hl']
    have e := TensorInfinitesimalCharacter.core hG adm π π' ρ ?_ τ
    · rw [← e]
      exact hI τ
    filter_upwards [hf, hf', hg] with v h1 h2 h3
    obtain ⟨a1, b1⟩ := hπS v _ h1
    obtain ⟨a2, b2⟩ := hπS' v _ h2
    obtain ⟨a3, b3⟩ := hρS v _ h3
    refine ⟨a1, a2, a3, ?_⟩
    rw [b3, b1, b2]
    rfl
end TransferCuspidality
end
end
section
open Filter RamanujanSelberg
namespace TransferCuspidality
theorem transfers_of_admissible_theorem (h : AdmissibleField.TransfersOverAdmissibleFields) : AdmissibleTransfers ∧ AdmissibleSecondCondition :=
  ⟨⟨fun F _ _ a => ⟨fun f f' t => by
      obtain ⟨S, h1, h2, h3⟩ := (h F a).1 f f'
      exact ⟨S, h1, (h3 (.inl t)).1, h2, (h3 (.inl t)).2⟩, (h F a).2.2.2.2.2.1, fun f n u => by
      have b := ((h F a).2.2.1 f (.inl n)).2.2.2.1
      exact u.mono fun v ⟨c, s⟩ => ⟨c, s, b v c s⟩⟩,
    fun F K _ _ _ _ _ g => (h F g.1).2.1 K g.2⟩, fun F _ _ a => (h F a).1⟩
theorem cuspidality_main (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Main :=
  CuspidalityAssembly.mainOf (transfers_of_admissible_theorem (AdmissibleField.theoremD hG)).1 (transfers_of_admissible_theorem (AdmissibleField.theoremD hG)).2 (infinityTypeOfTensor_holds hG) (ClosedImplications.SO.baseChange hG)
end TransferCuspidality
end
