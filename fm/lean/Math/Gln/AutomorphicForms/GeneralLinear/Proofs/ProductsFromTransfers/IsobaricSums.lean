import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.FiniteFibres

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.TransferIsobaricSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers

theorem fwd (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (m : Multiset (ℝ × Sys k))
    (h : IsSum satakeSystemTheory S m) : ∃ Y : RealIsobaricSum k, ∀ v ∉ S, Y.HasIsobaricSatakeParameters v (ev m v) := by
  have hm : ∀ i : Fin m.toList.length, m.toList[i.1] ∈ m := fun i =>
    Multiset.mem_toList.1 (List.getElem_mem i.2)
  have hf : ∀ i : Fin m.toList.length, ∃ f : Form k, Par f S (m.toList[i.1]).2 := fun i => (h _ (hm i)).1
  choose f hf using hf
  refine ⟨⟨m.toList.length, f, fun i => -(m.toList[i.1]).1⟩, fun v hv => ⟨fun i => (m.toList[i.1]).2 v, fun i => hf i v hv, ?_⟩⟩
  have e : ev m v = ((m.toList : Multiset (ℝ × Sys k)).map
      fun x => (x.2 v).map (· * ((q v ^ x.1 : ℝ) : ℂ))).sum := by
    rw [Multiset.coe_toList]; rfl
  rw [e, Multiset.map_coe, Multiset.sum_coe, ← Fin.sum_univ_fun_getElem]
  simp only [neg_neg]

theorem main : IsobaricSumAsSumOfTerms → St_a0 := by
  intro h k _ _ S γ
  constructor
  · rintro ⟨m, hm, he⟩
    obtain ⟨Y, hY⟩ := fwd k S m hm
    exact ⟨Y, fun v hv => he v hv ▸ hY v hv⟩
  · rintro ⟨Y, hY⟩
    obtain ⟨m, hm, he, -⟩ := h k S γ Y hY
    exact ⟨m, hm, he⟩

end GeneralLinearForms.Proofs₂.TransferIsobaricSums
