import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Assembly.Statements
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.EichlerShimura.UnitarianTrick
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.IdeleClassCharacters

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Descent GeneralLinearForms.Main.Top
open GeneralLinearForms.ProductsFromTransfers (HasResidueDegreeOne)

theorem BothCore.isCharacter_normPow_imaginary (k : Type) [Field k] [NumberField k] (t : ℝ) : Chr fun v : Pl k => qs v (t * I) := by
  obtain ⟨f, hf⟩ := (s_chr k).one
  obtain ⟨g, -, hg, -⟩ := s_NormTwist_St_twInf k f ∅ _ t hf
  refine ⟨g, fun v hv => ?_⟩
  have := hg v hv
  simpa only [tw, ch, Multiset.map_singleton, one_mul] using this

theorem eichlerShimura_satake : EichlerShimuraStatement₂ := by
  rintro - R P A B ⟨𝒞, hC, few⟩ S f c hn hf
  have := GeneralLinearForms.Proofs₂.CountablePlaces.countable_places GaussianRationalField
  have q1 (v : Pl GaussianRationalField) : 1 < q v := one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds GaussianRationalField).1 v)
  refine (BothCore.untwist (P := Pl GaussianRationalField) (l := fun v => Real.log (q v)) (fun v => (Real.log_pos (q1 v)).ne') (e := fun v t => qs v (t * I))
    (fun v t => by rw [qs, cpow_def_of_ne_zero (ofReal_ne_zero.2 (one_pos.trans (q1 v)).ne'), ofReal_log (one_pos.trans (q1 v)).le])
    (fun α => R GaussianRationalField α ∧ Irr α) (fun α t h => ⟨P.twist GaussianRationalField α _ h.1 (BothCore.isCharacter_normPow_imaginary GaussianRationalField t), ?_⟩) (fun α h => ⟨(A GaussianRationalField).cj α h.1, ?_⟩)
    (fun α h => ((A GaussianRationalField).tm α h.1).elim fun _ k => k.mono fun _ hv => hv.2) hC (fun α h => few α h.1 h.2) (HasResidueDegreeOne ℚ) c fun t => ?_).imp fun α h => ⟨h.1.1, h.1.2, h.2⟩
  · have e := funext fun v => BothCore.norm_tw (α v) ((s_chr GaussianRationalField).norm _ (BothCore.isCharacter_normPow_imaginary GaussianRationalField t) v)
    exact (congrArg (HasDirichletMean₂ · 1) e).mpr h.2
  · have e := funext fun v => BothCore.sum_map_conj_mul_conj (α v)
    exact (congrArg (HasDirichletMean₂ · 1) e).mpr h.2
  · obtain ⟨g, e, hg, -⟩ := s_NormTwist_St_twInf GaussianRationalField f S c t hf
    obtain ⟨α, a, b, d⟩ := B S g _ (e ▸ hn) hg
    exact ⟨α, ⟨a, b⟩, d⟩

end UnramifiedPlaces.PotentialAutomorphy
