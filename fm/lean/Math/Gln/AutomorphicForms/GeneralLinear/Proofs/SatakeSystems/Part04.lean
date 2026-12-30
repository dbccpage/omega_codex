import Gln.AutomorphicForms.GeneralLinear.SatakeSystems.ProductsAndLifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SatakeSystemsFourthPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.SatakeSystems

theorem main : NumberFieldPlaces.St_up → WeakLiftsOfSatakeSystems := by
  intro hup k k' _ _ _ _ _ hW S a ha
  obtain ⟨f, hf⟩ := ha
  have hE : Eigen f := by
    refine Filter.eventually_cofinite.2 (S.finite_toSet.subset fun v hv => ?_)
    by_contra hvS
    exact hv ⟨a v, hf v hvS⟩
  obtain ⟨Y, hY⟩ := hW f hE
  have hfin := Filter.eventually_cofinite.1 hY
  obtain ⟨S', hS'⟩ := (hup k k').1 S
  have hex : ∀ w : Pl k', ∃ b : Fin Y.r → Multiset ℂ, w ∉ hfin.toFinset ∪ S' → (∀ i, Sat w (Y.f i).φ (b i)) ∧
      res k' a w = ∑ i, (b i).map fun z => z * ((q w ^ (-Y.x i) : ℝ) : ℂ) := by
    intro w
    by_cases hw : w ∈ hfin.toFinset ∪ S'
    · exact ⟨fun _ => 0, fun h => absurd hw h⟩
    · have h1 : w ∉ hfin.toFinset := fun h => hw (Finset.mem_union_left _ h)
      have h2 : w ∉ S' := fun h => hw (Finset.mem_union_right _ h)
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at h1
      obtain ⟨b, hb, he⟩ := h1 (a (w.under (𝓞 k))) (hf _ (fun h => h2 ((hS' w).2 h)))
      exact ⟨b, fun _ => ⟨hb, he⟩⟩
  choose B hB using hex
  refine ⟨hfin.toFinset ∪ S', Finset.univ.val.map (fun i => (-Y.x i, fun w => B w i)), ?_, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    exact ⟨Y.f i, fun w hw => (hB w hw).1 i⟩
  · intro w hw
    rw [(hB w hw).2, Multiset.bind_map]
    rfl

end GeneralLinearForms.Proofs₂.SatakeSystemsFourthPart
