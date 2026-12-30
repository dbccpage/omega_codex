import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.InjectivityStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.Theorem

open RamanujanSelberg

namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Link GeneralLinearForms.MainTheorems₃ GeneralLinearForms.GodementJacquetLocalFactors
variable (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K]

theorem premises (t : AdelicTransferComparison.Transfers) : Premises K := by
  have b (k : Type) [Field k] [NumberField k] : EpsilonFactors₂.Base k := EpsilonFactors₂.base_of (G.ur ((analytic t).ramanujan k).1) ((analytic t).riemann k).2.1
  have e := EpsilonFactors₂.three ((analytic t).ramanujan ℚ).1 (b ℚ) K (b K) ((AdelicTransferComparison.toBoth t).2 ℚ K).1
  have ev := ((analytic t).ramanujan K).1
  exact ⟨fun c d hc hd => have ⟨Y, _, _, y, _⟩ := ev.2.2.1 c d; ⟨Y, (hc.and hd).mono fun u ⟨⟨a, ha⟩, b, hb⟩ => ⟨a, b, ha, hb, y u a b ha hb⟩⟩, G.t1 ev, ev, e.1, e.2.2, (GodementJacquetLocalFactors.result t).2 K⟩

theorem correspondence {R : Family} (l : Locality K R) (i : Injectivity K R) : Correspondence K R :=
  fun n hn φ φ' hφ hφ' v V V' _ _ _ _ π π' j j' p t c c' pl => ⟨i n hn φ φ' hφ hφ' v V V' π π' j j' p t c c' pl, fun ⟨e⟩ =>
    l n hn φ φ' hφ hφ' v V π j (j' ∘ₗ e.toLinearEquiv.toLinearMap) c ⟨c.irr, fun h x g => by
      have := LinearMap.congr_fun (e.isIntertwining' h) x
      simp only [LinearMap.comp_apply] at this ⊢
      rw [← c'.comm]; exact congrFun (congrArg j' this) g, fun x hx => c'.cl _ (by simpa using hx)⟩ p t pl⟩

theorem result_of (f : ∀ (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K], St_factors K ∧ St_degrees K ∧ St_locality K ∧ St_injective K) (t : AdelicTransferComparison.Transfers) : Result :=
  fun K _ _ _ => have p := premises K t; have ⟨a, d, l, i⟩ := f K
    ⟨a p, fun R r s => correspondence K (l p d R r s) (i p d R r s)⟩

end GeneralLinearForms.Pairs
