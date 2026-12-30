import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.KernelSubfield
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.Part03
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductRiemannRoch.ValuationLemmas

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem polarPairingIndependentOfLift_of_residue_of_cartier (hRs : ResidueStatement) (hCa0 : CartierOperatorStatement) : PolarPairingIndependentOfLift := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ hd L D hD
  have hq3 := liftsDifferByParameterDerivation_of_killsParameter derivation_eq_zero_of_kills_parameter p K k Ω hp hU C hC Δ hd L D hD
  have hres := (hRs p K k Ω hp hU C hC Δ).1
  have hrs : ∀ (V : C.CurvePlace₂) (h τ : C.F), B.IsUnif V τ → Δ.rs V h = C.cf V τ 1 (h / Δ.dr τ) :=
    fun V h => ((hCa0 p K k Ω hp hU C hC Δ).2.2.2.2.2.2 V h).2
  have hgn := (gn_holds₃ p K k Ω hp hU C hC).1
  have hloc : ∀ (V : C.CurvePlace₂) (η q : C.F), (∀ f ∈ C.FunctionSubfieldOver L, f ∈ V.1 → η * Δ.dr f ∈ V.1) →
      q ∈ B.LSp (2 • Δ.K₀) → Δ.rs V (η * q) = 0 := by
    intro V η q hη hq
    obtain ⟨t, ht0, htV, hτ⟩ := hgn V
    have hdt : Δ.dr (t - algebraMap Ω C.F (C.vl V t)) = Δ.dr t := by
      rw [map_sub, Derivation.map_algebraMap, sub_zero]
    have h1 : V.1.valuation (η * Δ.dr (t - algebraMap Ω C.F (C.vl V t))) ≤ 1 := by
      rw [hdt, V.1.valuation_le_one_iff]
      exact hη t (Subfield.subset_closure (Or.inl ht0)) htV
    rw [hrs V _ _ hτ]
    obtain ⟨-, -, hval, -⟩ := laurentExpansion_Cf_holds p K k Ω hp hU C hC V _ hτ
    refine (hval _ 0).1 ?_ 1 one_pos
    rw [neg_zero, zpow_zero]
    have hqL := ((mem_riemannRochSpace_iff₄ _ q).1 hq) V _ hτ
    have hK := Δ.hK V _ hτ
    have hτ0 := uniformizer_ne_zero₆ hτ
    have hvτ : V.1.valuation (t - algebraMap Ω C.F (C.vl V t)) ≠ 0 := (Valuation.ne_zero_iff _).2 hτ0
    have hdr0 : Δ.dr (t - algebraMap Ω C.F (C.vl V t)) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hK; exact zpow_ne_zero _ hvτ hK.symm
    have he : η * q / Δ.dr (t - algebraMap Ω C.F (C.vl V t)) =
        (η * Δ.dr (t - algebraMap Ω C.F (C.vl V t))) *
          (q / Δ.dr (t - algebraMap Ω C.F (C.vl V t)) ^ 2) := by
      field_simp
    rw [he, map_mul]
    refine mul_le_one' h1 ?_
    rw [map_div₀, map_pow, hK]
    have hpos : 0 < (V.1.valuation (t - algebraMap Ω C.F (C.vl V t)) ^ (-Δ.K₀ V)) ^ 2 :=
      zero_lt_iff.mpr (pow_ne_zero _ (zpow_ne_zero _ hvτ))
    rw [div_le_one₀ hpos, ← zpow_natCast, ← zpow_mul]
    convert hqL using 2
    simp only [Finsupp.smul_apply, smul_eq_mul]; push_cast; ring
  classical
  by_cases hex : ∃ (δ₀ : C.F → C.F) (ξ₀ : C.CurvePlace₂ →₀ C.F), IsDerivationLiftToFunctions C L D δ₀ ∧ Δ.IsPolarPartOfDerivation L δ₀ ξ₀
  swap
  · exact ⟨fun _ => 0, fun δ ξ hδ hξ => absurd ⟨δ, ξ, hδ, hξ⟩ hex⟩
  obtain ⟨δ₀, ξ₀, hδ₀, hξ₀⟩ := hex
  refine ⟨fun q => Δ.pr ξ₀ q, fun δ ξ hδ hξ q hq => ?_⟩
  have hc := hq3 δ₀ δ hδ₀ hδ
  have hη : ∀ V, ∀ f ∈ C.FunctionSubfieldOver L, f ∈ V.1 →
      (ξ V - ξ₀ V - (δ Δ.t₀ - δ₀ Δ.t₀)) * Δ.dr f ∈ V.1 := by
    intro V f hf hfV
    have e := hc f hf
    have : (ξ V - ξ₀ V - (δ Δ.t₀ - δ₀ Δ.t₀)) * Δ.dr f =
        -((δ f - ξ V * Δ.dr f) - (δ₀ f - ξ₀ V * Δ.dr f)) := by linear_combination e
    rw [this]; exact neg_mem (sub_mem (hξ V f hf hfV) (hξ₀ V f hf hfV))
  have hrsadd : ∀ V x y, Δ.rs V (x + y) = Δ.rs V x + Δ.rs V y := by
    intro V x y
    obtain ⟨t, -, -, hτ⟩ := hgn V
    rw [hrs V _ _ hτ, hrs V x _ hτ, hrs V y _ hτ, add_div]
    have := (laurentExpansion_Cf_holds p K k Ω hp hU C hC V _ hτ).2.1 1 1
      (x / Δ.dr (t - algebraMap Ω C.F (C.vl V t))) (y / Δ.dr (t - algebraMap Ω C.F (C.vl V t)))
    simpa using this
  have hrs0 : ∀ V, Δ.rs V 0 = 0 := fun V => by
    have := hrsadd V 0 0; rw [add_zero] at this; simpa using this
  set c := δ Δ.t₀ - δ₀ Δ.t₀ with hcdef
  have hoff : ∀ V ∉ ξ.support ∪ ξ₀.support, Δ.rs V (c * q) = 0 := by
    intro V hV
    have h1 : ξ V = 0 := Finsupp.notMem_support_iff.mp (fun h => hV (Finset.mem_union_left _ h))
    have h2 : ξ₀ V = 0 := Finsupp.notMem_support_iff.mp (fun h => hV (Finset.mem_union_right _ h))
    have h3 := hloc V (-c) q (fun f hf hfV => by
      have := hη V f hf hfV; rw [h1, h2] at this; simpa using this) hq
    have e := hrsadd V (c * q) (-c * q)
    rw [show c * q + -c * q = 0 by ring, hrs0, h3, add_zero] at e
    exact e.symm
  have hsumS : ∑ V ∈ ξ.support ∪ ξ₀.support, Δ.rs V (c * q) = 0 := by
    rw [← finsum_eq_sum_of_support_subset _ (fun V hV => by
      by_contra h; exact hV (hoff V h))]
    exact hres (c * q)
  have hpr : ∀ ξ' : C.CurvePlace₂ →₀ C.F, ξ'.support ⊆ ξ.support ∪ ξ₀.support →
      Δ.pr ξ' q = ∑ V ∈ ξ.support ∪ ξ₀.support, Δ.rs V (ξ' V * q) := by
    intro ξ' hs
    unfold CoordinateDerivation₂.pr
    exact Finsupp.sum_of_support_subset ξ' hs _ (fun V _ => by rw [zero_mul, hrs0])
  show Δ.pr ξ q = Δ.pr ξ₀ q
  rw [hpr ξ Finset.subset_union_left, hpr ξ₀ Finset.subset_union_right]
  have hpt : ∀ V, Δ.rs V (ξ V * q) = Δ.rs V (ξ₀ V * q) + Δ.rs V (c * q) := by
    intro V
    have h0 := hloc V (ξ V - ξ₀ V - c) q (hη V) hq
    have e1 := hrsadd V (ξ₀ V * q + c * q) ((ξ V - ξ₀ V - c) * q)
    have e2 := hrsadd V (ξ₀ V * q) (c * q)
    rw [h0, add_zero, e2] at e1
    rw [← e1]; congr 1; ring
  rw [Finset.sum_congr rfl (fun V _ => hpt V), Finset.sum_add_distrib, hsumS, add_zero]

end PadicSections.G.Mv
