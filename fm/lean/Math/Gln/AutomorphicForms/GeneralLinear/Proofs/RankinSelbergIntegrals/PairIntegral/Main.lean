import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.PartialLFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergPairIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.RankinSelbergIntegrals

theorem tensor_multiset_comm₃ (a b : Multiset ℂ) : ten a b = ten b a := by
  unfold ten
  rw [Multiset.bind_map_comm]
  apply Multiset.bind_congr
  intro w _
  apply Multiset.map_congr rfl
  intro z _
  ring

theorem flip (a b : Multiset ℂ) (c : ℂ) (hb : (0 : ℂ) ∉ b) (h : b = a.map fun z => c / z) : a = b.map fun z => c / z := by
  subst h
  rw [Multiset.map_map]
  conv_lhs => rw [← Multiset.map_id a]
  refine Multiset.map_congr rfl fun z hz => ?_
  have h0 : c / z ≠ 0 := fun h0 => hb (Multiset.mem_map.2 ⟨z, hz, h0⟩)
  have hc : c ≠ 0 := fun h => h0 (by rw [h, zero_div])
  have hz0 : z ≠ 0 := fun h => h0 (by rw [h, div_zero])
  simp only [id, Function.comp]
  field_simp

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_char → St_I1 → St_I3 → St_I0 := by
  intro _ hch h1 h3 k _ _
  obtain ⟨T1, h1⟩ := h1 k
  obtain ⟨T3, h3⟩ := h3 k
  refine ⟨T1 ∪ T3, fun f g S₁ a b _ hf hg => ?_⟩
  have sub1 : ∀ S : Finset (Pl k), S ∩ (T1 ∪ T3) ⊆ S₁ → S ∩ T1 ⊆ S₁ := fun S h =>
    (Finset.inter_subset_inter_left Finset.subset_union_left).trans h
  have sub3 : ∀ S : Finset (Pl k), S ∩ (T1 ∪ T3) ⊆ S₁ → S ∩ T3 ⊆ S₁ := fun S h =>
    (Finset.inter_subset_inter_left Finset.subset_union_right).trans h
  rcases lt_trichotomy g.n f.n with hlt | heq | hgt
  · obtain ⟨u, σ₀, hσ, H⟩ := h3 f g S₁ a b hlt hf hg
    refine ⟨u, σ₀, hσ, fun r R hr hR => ?_⟩
    obtain ⟨C, H⟩ := H r R hr hR
    exact ⟨C, fun S hS hS0 => H S hS (sub3 S hS0)⟩
  · obtain ⟨u, σ₀, hσ, H⟩ := h1 f g S₁ a b heq hf hg
    refine ⟨u, σ₀, hσ, fun r R hr hR => ?_⟩
    obtain ⟨C, H⟩ := H r R hr hR
    exact ⟨C, fun S hS hS0 => H S hS (sub1 S hS0)⟩
  · obtain ⟨u, σ₀, hσ, H⟩ := h3 g f S₁ b a hgt hg hf
    refine ⟨u, σ₀, hσ, fun r R hr hR => ?_⟩
    obtain ⟨C, H⟩ := H r R hr hR
    refine ⟨C, fun S hS hS0 χ e hχ hχr he => ?_⟩
    obtain ⟨F, d1, d2, d3, d4⟩ := H S hS (sub3 S hS0) χ e hχ hχr he
    refine ⟨F, d1, d2, fun s hs hsR => ?_, fun hR0 hF v hv => ?_⟩
    · simpa only [tensor_multiset_comm₃ (a _) (b _)] using d3 s hs hsR
    · refine flip _ _ _ (fun h0 => ?_) (d4 hR0 hF v hv)
      obtain ⟨η, -, -, hη⟩ := (hch k).1 g
      have := (hη v (b v) (hg v fun h => hv (hS h))).2
      rw [Multiset.prod_eq_zero h0, norm_zero] at this
      exact zero_ne_one this

end GeneralLinearForms.Proofs₂.RankinSelbergPairIntegral
