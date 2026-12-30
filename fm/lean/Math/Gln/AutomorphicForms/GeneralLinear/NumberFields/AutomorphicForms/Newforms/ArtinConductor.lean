import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.ConductorStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.Main

open NumberField RamanujanSelberg

namespace GeneralLinearForms.MainTheorems₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Newforms GeneralLinearForms.EpsilonFactors₂

theorem withNewforms_of (n : NoPremise) (x : Extras) : WithNewforms := ⟨x, fun K _ _ _ m F => by
  obtain ⟨𝔠, β, w, h⟩ := n K m F
  obtain ⟨R, _, hR⟩ := x.1.1.2.2.2
  have e := fun v => have i := ((x.1.2.product K).1 F.f v F.eigen _ _ _).2 ⟨rfl, rfl⟩
    ((h.place v).equation _ _ _).1 ⟨fun z hz => ⟨(i.1 z hz).1, (pow_le_one₀ (norm_nonneg _) (i.1 z hz).2).trans_lt (EpsilonFactors₂.Loc.q1 v)⟩, i.2⟩
  obtain rfl : lr (FunctorialLifts₂.sat F.f) = β := funext fun v => (e v).1
  obtain rfl : (fun v => (epsilonExponentAndRootNumber v F.f).2) = w := funext fun v => (e v).2.2
  have c := fun R i => (x.2.conductors K).2 R i _ _ (EpsilonFactors₂.Loc.has F.eigen)
  have u : ∀ a : Pl K →₀ ℕ, (∀ v, cond ⟨1, fun _ => F.f, 0⟩ v = a v) → a = 𝔠 := fun a ha => Finsupp.ext fun v =>
    Int.ofNat_inj.1 (by rw [← ha, ← (e v).2.1]; exact Fin.sum_univ_one _)
  refine ⟨𝔠, h, fun v => (e v).2.1, fun μ N ε y => ?_, fun R i p t v ht => ?_⟩
  · obtain ⟨a, ha, -, z⟩ := c R hR.parameters.1
    simpa [u a ha, RealIsobaricSum.rank] using z μ N ε y
  · obtain ⟨a, ha, z, -⟩ := c R i
    exact u a ha ▸ (z p t v ht).1⟩

end GeneralLinearForms.MainTheorems₃
