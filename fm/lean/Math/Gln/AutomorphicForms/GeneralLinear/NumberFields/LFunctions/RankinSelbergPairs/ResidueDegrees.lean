import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.InjectivityStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.DecompositionGroups
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.Frobenius

open NumberField RamanujanSelberg
open QuaternionForms (WeilGroup)

namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted

theorem s_degrees (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] : St_degrees K := by
  intro p t v pl
  obtain ⟨-, a, b⟩ := s_dec K K p t v pl
  have F := s_fr K K
  have u : v.under (𝓞 K) = v := by ext x; rfl
  have m (g : LG p) : ActsAs₂ t g (1 : Gal(K/K)) ↔ g ∈ CompletionLanglandsSubgroup t := by simp [ActsAs₂, CompletionLanglandsSubgroup, eq_comm]
  have pos (g) (hg : g ∈ CompletionLanglandsSubgroup t) (h : 0 ≤ WeilGroup.deg g.1) : (primeDegreeK v : ℤ) ∣ WeilGroup.deg g.1 := by
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h
    rw [hk, Int.natCast_dvd_natCast, ← u]
    exact F.dvd v 1 _ _ k a ((b 1 k).2 ⟨g, hk, (m g).2 hg⟩)
  refine ⟨fun g hg => (le_total 0 _).elim (pos g hg) fun h => ?_, ?_⟩
  · have e : WeilGroup.deg g⁻¹.1 = -WeilGroup.deg g.1 := QuaternionForms.Local.Fields.deg_inv
    exact dvd_neg.1 (e ▸ pos _ (inv_mem hg) (by omega))
  · obtain ⟨σ, hσ⟩ := F.ex v
    obtain ⟨g, c, d⟩ := (b 1 _).1 (by rwa [← a, Subsingleton.elim 1 σ])
    exact ⟨g, (m g).1 d, u ▸ c⟩

end GeneralLinearForms.Pairs
