import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupCovers.EmbeddingsStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupCovers.Main

open NumberField RamanujanSelberg

namespace GeneralLinearForms.Langlands.Cover
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Main.Top

theorem good₂ : Good := fun _ _ _ _ _ D f K _ _ Λ n ρ i ε φ hn r => by
  obtain ⟨g, hg⟩ := (s_eig K).2 n hn (ofReleaseK φ)
  have s (v) (hv : v ∉ φ.S) : (⟨1, fun _ => g, 0⟩ : RealIsobaricSum K).HasIsobaricSatakeParameters v (FormsAsCovers.Statement.params φ v) := ⟨fun _ => _, fun _ => hg v hv, by simp; rfl⟩
  obtain ⟨a, u⟩ := r.2.1 _ ⟨fun _ => rfl, φ.S.eventually_cofinite_notMem.mono s⟩
  exact ⟨_, rfl, a, fun v hv => ⟨s v hv, u v _ (s v hv)⟩⟩

theorem oneGroup₂ : AdelicTransferComparison.Transfers → CoverGroupIdentification := fun t =>
  ⟨oneGroup t, fun _ _ _ _ _ N hE hA => (FiniteCoverTheory.Main.setting.infinite N hE).imp fun _ h => ⟨h, (oneGroup t).2.2.2 hE hA h⟩, good₂⟩

end GeneralLinearForms.Langlands.Cover
