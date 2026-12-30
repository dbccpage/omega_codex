import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.TraceStatement
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.LiftUniqueness
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
theorem exists_integral_lift_la_pow_eq_self {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] {b : ConstantFieldWithResidueMap l Ω κ} {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R]
    {P : HeightTwoPeriodRing k ρ f R} {a : κ} {ε : ℤˣ} (E' : El P b a ε) : ∃ c : b.O, b.j c = E'.la.1 ∧ b.r c = a ∧ E'.la.1 ^ l ^ 2 = E'.la.1 := by
  obtain ⟨c, hc1, hc2⟩ := E'.ok.2.2.2.2.1
  have h3 : E'.la.1 ^ l ^ 2 = E'.la.1 := by
    have := congrArg Subtype.val E'.ok.2.2.1
    simpa using this
  exact ⟨c, hc1, hc2, h3⟩
theorem readingForFinitelyManyPoints_of_liftUnique (hla : FrobeniusSqFixedLiftUnique) (ht : LiftsAndTracesOnAllParts) (hr : TracesToReadingsSummed) : ReadingForFinitelyManyPoints := by
  intro l _ Ω κ F _ _ _ _ b k τ a ε a' M k₁ hA hS hC hk hs n v
  obtain ⟨r, E, iF, iA, hff, p, q, cc, hrel⟩ := hC
  by_cases hex : ∃ c₀ : b.O, b.r c₀ = a ∧ b.j c₀ ^ l ^ 2 = b.j c₀
  · obtain ⟨c₀, hc₀r, hc₀j⟩ := hex
    have H := fun σ : Σ i, Fin (n i) => ht l Ω κ F b k τ a ε M r E p q σ.1 (v σ.1 σ.2) c₀ hA hS hc₀r hff
    choose cf Mf xf yf xcf ycf uf xf' yf' mf pf δf T₀f hδ hT₀ hL hM1 hM2 hM3 hM4 hM5 hL' hR using H
    have H2 := fun σ : Σ i, Fin (n i) => hr l Ω κ F b k τ a ε M k₁ r E p q cc a' σ.1 (v σ.1 σ.2) c₀ (cf σ) (Mf σ) (xf σ) (yf σ)
      (xcf σ) (ycf σ) (uf σ) (xf' σ) (yf' σ) (mf σ) (pf σ) (δf σ) (T₀f σ) hA hS hk hs hc₀r hff hrel (hδ σ) (hT₀ σ) (hL σ) ⟨hM1 σ, hM2 σ, hM3 σ, hM4 σ, hM5 σ⟩ (hL' σ) (hR σ)
    choose Tf hTf hTk using H2
    refine ⟨⋃ σ, Tf σ, Set.finite_iUnion hTf, fun t h hav hsame => ?_⟩
    have H3 := fun σ : Σ i, Fin (n i) => hTk σ t h (fun w hw => hav w (Set.mem_iUnion.2 ⟨σ, hw⟩)) hsame
    choose kf hkf hK using H3
    have : ∀ σ, FiniteDimensional ℚ_[l] (kf σ).1 := fun σ => (kf σ).2
    have : FiniteDimensional ℚ_[l] k₁.1 := k₁.2
    refine ⟨⟨k₁.1 ⊔ ⨆ σ, (kf σ).1, inferInstance⟩, le_sup_left, ?_⟩
    intro k' ρ f R _ P E' hk' rr S X i s J hJ
    have hle : (kf ⟨i, s⟩).1 ≤ k'.1 :=
      le_trans (le_trans (le_iSup (fun σ => (kf σ).1) ⟨i, s⟩) le_sup_right) hk'
    have hla' : E'.la.1 = b.j c₀ := by
      obtain ⟨c, hc1, hc2, h3⟩ := exists_integral_lift_la_pow_eq_self E'
      rw [← hc1]
      exact hla l Ω κ b c c₀ (hc2.trans hc₀r.symm) (by rw [hc1]; exact h3) hc₀j
    obtain ⟨Js, hJs, hrelJ⟩ := hK ⟨i, s⟩ k' ρ f R P E' hle hla' rr S X J hJ
    have hmem : ∀ ι i₀, Js ι i₀ ∈ InducedHomLattice X E' := fun ι i₀ => by
      unfold InducedHomLattice
      exact AddSubgroup.subset_closure ⟨i₀, _, hJs ι i₀⟩
    refine ⟨∑ ι, ∑ i₀, cc ι • Js ι i₀, AddSubgroup.sum_mem _ fun ι _ => AddSubgroup.sum_mem _ fun i₀ _ =>
      AddSubgroup.zsmul_mem _ (hmem ι i₀) _, (l : ℤ) ^ mf ⟨i, s⟩,
      pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero), hrelJ⟩
  · refine ⟨∅, Set.finite_empty, fun t h _ _ => ⟨k₁, le_rfl, ?_⟩⟩
    intro k' ρ f R _ P E' _ rr S X i s J _
    exfalso
    obtain ⟨c, hc1, hc2, h3⟩ := exists_integral_lift_la_pow_eq_self E'
    exact hex ⟨c, hc2, by rw [hc1]; exact h3⟩
theorem readingForFinitelyManyPoints_of_tracesOnParts (hu : LiftsAndTracesOnAllParts) (hs : TracesToReadingsSummed) : ReadingForFinitelyManyPoints := readingForFinitelyManyPoints_of_liftUnique frobeniusSqFixedLiftUnique_holds hu hs
end PadicSections.G.LocalCurveModels
