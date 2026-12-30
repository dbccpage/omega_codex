import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.FromSolubleFields
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.Theorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.SolubleGaloisClosure
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open RamanujanSelberg

namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.Local

def LocalLanglandsPremises : Prop := ∀ (K : Type) [Field K] [NumberField K], RankinSelbergDefinitions.AdeleTopologyProperties K ∧ (∃ D, RankinSelbergDefinitions.IsDif (k := K) D) ∧ (∀ v : Pl K, (∃ ϖ, Unif v ϖ) ∧ ∃ μ ψ, GodementJacquetLocalFactors.IsStandard (v := v) μ ψ) ∧
  (GoodFieldModel.GoodField K → (∃ R : Family, GoodFieldModel.IsRecAt K R) ∧ ∀ v : Pl K, ∃ (p : Nat.Primes) (t : K →+* PadicAlgCl p), PlaceOf t v) ∧
  ∀ (N : Type) [Field N] [NumberField N] [Algebra K N], IsGalois ℚ N → Group.IsSolvable Gal(N/ℚ) → GoodFieldModel.GoodField K

theorem local_langlands_premises [Footing] : LocalLanglandsPremises := fun K _ _ =>
  have adl : RankinSelbergDefinitions.AdeleTopologyProperties K := Proofs₂.AdeleRingTopology.main K
  have ⟨R, _, _, h⟩ := Soluble.finalOf.1.2
  ⟨adl, Main.Top.adelic_analysis_aux_one K, fun v => ⟨Proofs₂.RecurrencesAndSeparation_Lib_loc.unif_ex v, GodementJacquetLocalFactors.RankinSelbergComponentFactors.standard v⟩,
    fun g => ⟨⟨R, (h K g).1.parameters.1⟩, (h K g).1.places⟩, fun N _ _ _ g s => Soluble.finalOf.2.2 K ⟨N, _, ‹_›, ‹_›, g, s⟩⟩

theorem premisesMet : LocalLanglandsPremises := @local_langlands_premises Footing.free

theorem allOf [Footing] : AllLocalFields ∧ LocalLanglandsPremises ∧ Result ∧ EveryField ∧ Deligne.EndClass ∧ Deligne.EndConstants ∧ Correspondence ∧ Uniqueness :=
  ⟨allLocalFields_of fun K N _ _ _ _ _ => (local_langlands_premises K).2.2.2.2 N, local_langlands_premises, finalOf⟩

theorem all : AllLocalFields ∧ LocalLanglandsPremises ∧ Result ∧ EveryField ∧ Deligne.EndClass ∧ Deligne.EndConstants ∧ Correspondence ∧ Uniqueness := @allOf Footing.free

end GeneralLinearForms.LocalBijection
