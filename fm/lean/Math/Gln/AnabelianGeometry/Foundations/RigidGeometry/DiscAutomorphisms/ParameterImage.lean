import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscAutomorphisms.DiscPermutation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSubstitution.Coefficients
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.OrderBound
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section O6B
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}
  (X : ModelInDiscsAtInfinity M τ C)

theorem coeff_expansion_discParameter (i : Fin (r + 1)) : C.co (X.ex (X.ta i)) i = Pi.single 1 1 := (X.pl.2.2.2.2 i).2.2.2

theorem discParameter_mem_place_over (i : Fin (r + 1)) (P : HPlace Ω F) (hP : M.PlaceReducesTo₂ P (X.w i)) : X.ta i ∈ P.1 :=
  ((X.xp.2.2 (X.ta i)).2.2.2 i).2.1.2 (fun n hn => by
    rw [coeff_expansion_discParameter]; exact Pi.single_eq_of_ne (by omega) _) P hP

theorem discParameter_mem_valuationRing (i : Fin (r + 1)) : X.ta i ∈ M.V (X.w i).1 :=
  ((X.xp.2.2 (X.ta i)).2.2.2 i).1.2 (fun n => by
    rw [coeff_expansion_discParameter]
    by_cases h : n = 1
    · subst h; simp
    · rw [Pi.single_eq_of_ne h, norm_zero]; exact zero_le_one)

theorem reduction_mul_of_mem_valuationRing (i : Fin M.n) {x y : F} (hx : x ∈ M.V i) (hy : y ∈ M.V i) :
    M.red i (x * y) = M.red i x * M.red i y := by
  unfold GaussModel.red
  rw [dif_pos hx, dif_pos hy, dif_pos ((M.V i).mul_mem _ _ hx hy), ← map_mul]
  rfl

theorem inv_mem_valuationRing_of_reduction_ne_zero (i : Fin M.n) {x : F} (hx : x ∈ M.V i) (h0 : M.red i x ≠ 0) : x⁻¹ ∈ M.V i := by
  unfold GaussModel.red at h0
  rw [dif_pos hx] at h0
  have hu : IsUnit (M.R i ⟨x, hx⟩) := isUnit_iff_ne_zero.2 h0
  haveI := (M.rd i).2.1
  obtain ⟨u, hu'⟩ := (isUnit_of_map_unit (M.R i) _ hu)
  have hx0 : x ≠ 0 := by
    intro h; subst h; apply h0
    exact (congrArg (M.R i) (Subtype.ext rfl : (⟨0, hx⟩ : M.V i) = 0)).trans (map_zero _)
  have : ((u⁻¹ : (M.V i)ˣ) : M.V i).1 = x⁻¹ := by
    have h1 : (u : M.V i).1 * ((u⁻¹ : (M.V i)ˣ) : M.V i).1 = 1 := by
      rw [← Subring.coe_mul, Units.mul_inv]; rfl
    rw [hu'] at h1
    exact eq_inv_of_mul_eq_one_right h1
  rw [← this]
  exact ((u⁻¹ : (M.V i)ˣ) : M.V i).2

end O6B

section O6B2
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}
  (X : ModelInDiscsAtInfinity M τ C)

theorem map_mem_of_mem_push_inv (s : ConstantPreservingAut₃ Ω F) (P : HPlace Ω F) (x : F) (h : x ∈ (HPlace.push s.inv P).1) : s.σ x ∈ P.1 := by
  simpa [HPlace.push, ConstantPreservingAut₃.inv, ValuationSubring.mem_comap] using h

theorem OnK_inv_one_and_fixes_t {s : ConstantPreservingAut₃ Ω F} (hs : OnK s 1) (ht : s.σ M.t = M.t) : OnK s.inv 1 ∧ s.inv.σ M.t = M.t := by
  refine ⟨fun c => ?_, ?_⟩
  · show s.σ.symm (algebraMap Ω F c) = algebraMap Ω F ((1 : Ω ≃+* Ω) c)
    rw [RingEquiv.symm_apply_eq]; simpa using (hs c).symm
  · show s.σ.symm M.t = M.t
    rw [RingEquiv.symm_apply_eq]; exact ht.symm

theorem norm_coeff_image_discParameter (s : ConstantPreservingAut₃ Ω F) (hs : OnK s 1) (he : PreservesIntegralConstants b M.t s.σ) (he' : PreservesIntegralConstants b M.t s.inv.σ)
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

end O6B2
end PadicSections.G.LocalCurveModels
