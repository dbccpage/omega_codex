import Gln.AutomorphicForms.GeneralLinear.FieldClassBasics.Basic
import Gln.AutomorphicForms.GeneralLinear.Proofs.SolubleTowerLemmas.Part03

open NumberField IsDedekindDomain RamanujanSelberg GeneralLinearForms.SatakeSystemBackground
namespace GeneralLinearForms.FieldClassBasics

theorem s0T (a : NumberFieldPlaces.St_q3) (k : Type) [Field k] [NumberField k] (ι : Type) [Finite ι] (g : ι → Form k) (B : Finset (Pl k)) (h : ∀ i, Eigen (g i)) :
    ∃ S : Finset (Pl k), FieldClass.LevelPlaces S ∧ B ⊆ S ∧ ∀ i, ∃ a, Par (g i) S a := by
  obtain ⟨S, -, b, p⟩ := Proofs₂.SolubleTowerThirdPart.main a k ι g B h
  obtain ⟨S', s, t⟩ := exists_superset_levelPlaces S
  exact ⟨S', t, b.trans s, fun i => (p i).imp fun _ x v hv => x v fun c => hv (s c)⟩

end GeneralLinearForms.FieldClassBasics
