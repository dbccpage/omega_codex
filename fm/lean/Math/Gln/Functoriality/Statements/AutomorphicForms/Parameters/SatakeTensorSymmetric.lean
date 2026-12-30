import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CuspidalityStatements
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open RamanujanSelberg (Pl)
open CharactersWithLocalConditions (Fld)
open SymmetricPowerDeduction.Loc (tenP Unr sat)
namespace SatakeTensorSymmetric
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K]
theorem tenAt (x : WeilDeligneTheory.Pt) {φ φ' : WeilDeligneTheory.Par x} (u : Unr φ) (u' : Unr φ') :
    Unr (tenP φ φ') ∧ sat (tenP φ φ') = CyclicBaseChange.pairs (· * ·) (sat φ) (sat φ') :=
  ⟨(LocalCoefficients.wlf.laws x).unramified_tensorParameter u u', (LocalCoefficients.wlf.laws x).satakeClass_tensorParameter (AutomorphicRepresentationsGL.GaloisRepresentationBasics.q_pos x).ne' u u'⟩
theorem satake_tensor_family (σ : k ≃+* K) (φ φ' ψ : TotallyRealAndCMFunctoriality.Fam k) (a a' : Pl K → Multiset ℂ)
    (h : ∀ v, ψ.fin v = tenP (φ.fin v) (φ'.fin v)) (ha : IsSatakeFrobeniusEigenvalueFamily σ φ a) (ha' : IsSatakeFrobeniusEigenvalueFamily σ φ' a') :
    IsSatakeFrobeniusEigenvalueFamily σ ψ (TransferCuspidality.tensorSatake a a') :=
  (ha.and ha').mono fun v p => by
    obtain ⟨⟨u, s⟩, u', s'⟩ := p
    have t := tenAt _ u u'
    rw [s, s'] at t
    rw [h]
    exact t
theorem symFam (σ : k ≃+* K) (j : ℕ) (φ ψ : TotallyRealAndCMFunctoriality.Fam k) (α β : Pl K → ℂ) (H : IsSymmetricPowerFamily j φ ψ)
    (ha : IsSatakeFrobeniusEigenvalueFamily σ φ (TransferCuspidality.two α β)) : IsSatakeFrobeniusEigenvalueFamily σ ψ (TransferCuspidality.sym α β j) :=
  ha.mono fun v p => RamanujanSelberg.UnramifiedSymmetricPower.symmetricPower_unramified_satake (H.1 _) p.1 p.2
end SatakeTensorSymmetric
theorem satakeTensorSymmetricPower_holds : SatakeTensorSymmetricPower := fun _ k _ K _ _ σ =>
  ⟨fun φ φ' ψ a a' h ha ha' => SatakeTensorSymmetric.satake_tensor_family σ φ φ' ψ a a' h ha ha',
    fun j φ ψ α β H ha => SatakeTensorSymmetric.symFam σ j φ ψ α β H ha⟩
end AutomorphicRepComparison
