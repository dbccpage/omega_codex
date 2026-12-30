import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscAutomorphisms.ParameterImage
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section O6N
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}

theorem preservesIntegralConstants_of_OnK_of_Iso {s : ConstantPreservingAut₃ Ω F} {g : Ω ≃+* Ω} {σ : Au l} (hs : OnK s g) (hg : ∀ c, b.j (g c) = σ (b.j c)) (hσ : Iso σ)
    (ht : s.σ M.t = M.t) : PreservesIntegralConstants b M.t s.σ :=
  preservesIntegralConstants_of_kAut b M.t s (fun c => ⟨g c, hs c, by rw [b.ok.2.2.1, b.ok.2.2.1, hg, hσ]⟩) ht

end O6N
section O6N2
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}
  (X : ModelInDiscsAtInfinity M τ C)

theorem norm_coeff_semilinear_image_discParameter (s : ConstantPreservingAut₃ Ω F) (he : PreservesIntegralConstants b M.t s.σ) (he' : PreservesIntegralConstants b M.t s.inv.σ)
    (j : Fin (r + 1)) :
    (∀ n < (0 : ℤ), C.co (X.ex (s.σ (X.ta (ImageDisc X he' j)))) j n = 0) ∧
    (∀ n, ‖C.co (X.ex (s.σ (X.ta (ImageDisc X he' j)))) j n‖ ≤ 1) ∧
    ‖C.co (X.ex (s.σ (X.ta (ImageDisc X he' j)))) j 0‖ < 1 ∧
    ‖C.co (X.ex (s.σ (X.ta (ImageDisc X he' j)))) j 1‖ = 1 := by
  set i0 := ImageDisc X he' j with hi0
  have hσ : ImageDisc X he i0 = j := imageDisc_imageDisc_inv X s he he' j
  set a := s.σ (X.ta i0) with ha
  have hxp := (X.xp.2.2 a).2.2.2 j
  have hreg : ∀ n < (0 : ℤ), C.co (X.ex a) j n = 0 :=
    hxp.2.1.1 (fun P hP => map_mem_of_mem_push_inv s P _ (discParameter_mem_place_over X i0 _ (push_place_over_imageDisc X s.inv he' j P hP)))
  have hV : a ∈ M.V (X.w j).1 := by
    have := map_mem_valuationRing_imageDisc X he i0 _ (discParameter_mem_valuationRing X i0)
    rwa [hσ] at this
  have hu0 : IsUnif (X.w i0).2 (M.red (X.w i0).1 (X.ta i0)) := (X.pl.2.2.2.2 i0).2.2.1
  have hua : IsUnif (X.w j).2 (M.red (X.w j).1 a) := by
    have := isUnif_reduction_imageDisc X s he i0 _ hu0
    rwa [hσ] at this
  refine ⟨hreg, hxp.1.1 hV, ?_, ?_⟩
  · have hv0 : Val (X.w j).2 (M.red (X.w j).1 a) (b.r 0) := by
      have := hua.1
      simpa [ArtinSchreierPicard.Val, PadicSections.V.IsValueAtPlace] using this
    have := ((hxp.2.2 hV 0).1 hv0).1
    simpa using this
  · have htaV := discParameter_mem_valuationRing X j
    have hut : IsUnif (X.w j).2 (M.red (X.w j).1 (X.ta j)) := (X.pl.2.2.2.2 j).2.2.1
    have hr0 : M.red (X.w j).1 (X.ta j) ≠ 0 := by
      intro h; have := PadicSections.B.Voc_unif_ne_zero _ hut; rw [h, map_zero] at this; exact this rfl
    have hinvV := inv_mem_valuationRing_of_reduction_ne_zero (X.w j).1 htaV hr0
    have hta0 : X.ta j ≠ 0 := by
      intro h; apply hr0; unfold GaussModel.red; rw [dif_pos htaV]
      exact (congrArg (M.R _) (Subtype.ext h : (⟨X.ta j, htaV⟩ : M.V (X.w j).1) = 0)).trans (map_zero _)
    set g := a * (X.ta j)⁻¹ with hg
    have hgV : g ∈ M.V (X.w j).1 := (M.V _).mul_mem _ _ hV hinvV
    have hag : a = X.ta j * g := by rw [hg, mul_comm a, ← mul_assoc, mul_inv_cancel₀ hta0, one_mul]
    have hredg : M.red (X.w j).1 a = M.red (X.w j).1 (X.ta j) * M.red (X.w j).1 g := by
      rw [hag]; exact reduction_mul_of_mem_valuationRing _ htaV hgV
    have hv1 : (X.w j).2.1.valuation (M.red (X.w j).1 g) = 1 := by
      have e1 := ZeroSetFiniteness.unif_eq hua hut
      rw [hredg, map_mul] at e1
      have hn : (X.w j).2.1.valuation (M.red (X.w j).1 (X.ta j)) ≠ 0 := PadicSections.B.Voc_unif_ne_zero _ hut
      rcases (mul_eq_left₀ hn).1 e1 with h
      exact h
    have hgW : M.red (X.w j).1 g ∈ (X.w j).2.1 := ((X.w j).2.1.valuation_le_one_iff _).1 (le_of_eq hv1)
    haveI : IsAlgClosed κ := b.ok.1.2.1
    obtain ⟨cb, hcb⟩ := ZeroSetFiniteness.val_ex (M.rd (X.w j).1).1 (X.w j).2 hgW
    obtain ⟨c, rfl⟩ := b.ok.2.1 cb
    have hcne : b.r c ≠ 0 := by
      intro h0
      rw [h0] at hcb
      have : (X.w j).2.1.valuation (M.red (X.w j).1 g) < 1 := by simpa [ArtinSchreierPicard.Val, PadicSections.V.IsValueAtPlace] using hcb
      rw [hv1] at this; exact lt_irrefl _ this
    have hc1 : ‖b.j c‖ = 1 := by
      apply le_antisymm ((b.ok.2.2.1 c).1 c.2)
      haveI := b.ok.1.2.2
      obtain ⟨u, hu⟩ := isUnit_of_map_unit b.r c (isUnit_iff_ne_zero.2 hcne)
      have hinv : ((u⁻¹ : b.Oˣ) : b.O).1 * c.1 = 1 := by
        rw [← hu, ← Subring.coe_mul, Units.inv_mul]; rfl
      have hle : ‖b.j ((u⁻¹ : b.Oˣ) : b.O).1‖ ≤ 1 := (b.ok.2.2.1 _).1 ((u⁻¹ : b.Oˣ) : b.O).2
      have := congrArg (fun z => ‖b.j z‖) hinv
      simp only [map_mul, norm_mul, map_one, norm_one] at this
      nlinarith [norm_nonneg (b.j c), norm_nonneg (b.j ((u⁻¹ : b.Oˣ) : b.O).1)]
    have hval := (((X.xp.2.2 g).2.2.2 j).2.2 hgV c).1 hcb
    have hg0 : ‖C.co (X.ex g) j 0‖ = 1 := by
      have h1 := hval.1
      apply le_antisymm
      · have := IsUltrametricDist.norm_add_le_max (C.co (X.ex g) j 0 - b.j c) (b.j c)
        rw [sub_add_cancel, hc1] at this
        exact this.trans (max_le h1.le le_rfl)
      · have h2 : (1 : ℝ) ≤ max ‖C.co (X.ex g) j 0 - b.j c‖ ‖C.co (X.ex g) j 0‖ := by
          have := IsUltrametricDist.norm_add_le_max (b.j c - C.co (X.ex g) j 0) (C.co (X.ex g) j 0)
          rw [sub_add_cancel, hc1, norm_sub_rev] at this
          exact this
        by_contra hlt; push_neg at hlt
        exact lt_irrefl _ (lt_of_le_of_lt h2 (max_lt h1 hlt))
    rw [hag, map_mul, co_mul_fin C.toLr (X.ex g) j {1} (fun i hi => by
      rw [coeff_expansion_discParameter]; exact Pi.single_eq_of_ne (Finset.notMem_singleton.1 hi) _) 1]
    simp only [Finset.sum_singleton, coeff_expansion_discParameter, Pi.single_eq_same, one_mul, sub_self]
    exact hg0


end O6N2
end PadicSections.G.LocalCurveModels
