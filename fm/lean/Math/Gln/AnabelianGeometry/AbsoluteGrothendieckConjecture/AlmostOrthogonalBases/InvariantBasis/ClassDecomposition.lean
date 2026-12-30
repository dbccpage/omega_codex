import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.InvariantBasis.AlmostInvariantVector
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.InvariantBasis.PositiveDistance

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.LeafBundles.LeafBundleExample MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] {S : W4Base p Cp G}

theorem sum_single_sub (y : powerSeriesGroupRing S) {s : Finset (padicRationalSpace p S.h)}
    (hs : ∀ b, b ∉ s → y.coeff b = 0) :
    groupRingQuotMk S y = ∑ b ∈ s, S.mono b (y.coeff b) := by
  classical
  have e : y = ∑ b ∈ y.coeff.support, AddMonoidAlgebra.single b (y.coeff b) := by
    conv_lhs => rw [← AddMonoidAlgebra.ofCoeff_coeff y, ← Finsupp.sum_single y.coeff]
    rw [Finsupp.sum, AddMonoidAlgebra.ofCoeff_sum]
    rfl
  conv_lhs => rw [e]
  rw [groupRingQuotMk_sum S]
  simp only [groupRingQuotMk_single]
  refine Finset.sum_subset (fun b hb => ?_) (fun b _ hb => ?_)
  · by_contra h
    exact (Finsupp.mem_support_iff.1 hb) (hs b h)
  · rw [Finsupp.notMem_support_iff.1 hb, ainf_mono_zero]

open Classical in
theorem classComponent_sub_supp (a0 : padicRationalSpace p S.h) (y : powerSeriesGroupRing S) {s : Finset (padicRationalSpace p S.h)}
    (hs : ∀ b, b ∉ s → y.coeff b = 0) :
    classComponent S a0 y =
      ∑ b ∈ s, if b - a0 ∈ S.T then y.coeff b * S.expLin (S.lin (b - a0)) else 0 := by
  unfold classComponent
  rw [Finsupp.sum]
  refine Finset.sum_subset (fun b hb => ?_) (fun b _ hb => ?_)
  · by_contra h
    exact (Finsupp.mem_support_iff.1 hb) (hs b h)
  · rw [Finsupp.notMem_support_iff.1 hb]
    simp

theorem decomp_fam {n : ℕ} (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) {ι : Type*}
    [Fintype ι] (y : ι → powerSeriesGroupRing S) (hy : ∀ k, isRepresentative S n (y k)) :
    ∃ s : Finset (padicRationalSpace p S.h), 0 ∈ s ∧ (∀ β ∈ s, β ∈ S.lat n) ∧
      (∀ a ∈ s, ∀ b ∈ s, a - b ∈ S.T → a = b) ∧
      ∀ k, groupRingQuotMk S (y k) = ∑ β ∈ s, S.mono β (classComponent S β (y k)) := by
  classical
  set supp := Finset.univ.biUnion fun k => (y k).coeff.support with hsupp
  have hout : ∀ k b, b ∉ supp → (y k).coeff b = 0 := by
    intro k b hb
    by_contra h
    exact hb (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finsupp.mem_support_iff.2 h⟩)
  have hsl : ∀ b ∈ supp, b ∈ S.lat n := by
    intro b hb
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hb
    by_contra h
    exact (Finsupp.mem_support_iff.1 hk) ((hy k).2 b h)
  have T0 : (0 : padicRationalSpace p S.h) ∈ S.T := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.zero_mem_small S
  let r : padicRationalSpace p S.h → padicRationalSpace p S.h := fun b =>
    if b ∈ S.T then 0 else Classical.epsilon fun b' => b' ∈ supp ∧ b - b' ∈ S.T
  have hspec : ∀ b ∈ supp, b ∉ S.T → r b ∈ supp ∧ b - r b ∈ S.T := by
    intro b hb h
    simp only [r, if_neg h]
    exact Classical.epsilon_spec (p := fun b' => b' ∈ supp ∧ b - b' ∈ S.T)
      ⟨b, hb, by rw [sub_self]; exact T0⟩
  have hr1 : ∀ b ∈ supp, b - r b ∈ S.T := by
    intro b hb
    by_cases h : b ∈ S.T
    · simp only [r, if_pos h, sub_zero]; exact h
    · exact (hspec b hb h).2
  have hr3 : ∀ b b', b - b' ∈ S.T → r b = r b' := by
    intro b b' hbb
    by_cases h : b ∈ S.T
    · have h' : b' ∈ S.T := by
        have := sub_mem_T S h hbb
        rwa [sub_sub_cancel] at this
      simp only [r, if_pos h, if_pos h']
    · have h' : b' ∉ S.T := fun h' => h (by
        have := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.add_mem_small₂ S hbb h'
        rwa [sub_add_cancel] at this)
      simp only [r, if_neg h, if_neg h']
      congr 1
      funext b''
      apply propext
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have := sub_mem_T S h2 hbb
        rwa [sub_sub_sub_cancel_left] at this
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.add_mem_small₂ S hbb h2
        rwa [sub_add_sub_cancel] at this
  have hr0 : r 0 = 0 := by simp only [r, if_pos T0]
  set s := insert 0 (supp.image r) with hs
  have hrs : ∀ b ∈ supp, r b ∈ s := fun b hb =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem r hb)
  have hidem : ∀ β ∈ s, r β = β := by
    intro β hβ
    rcases Finset.mem_insert.1 hβ with h0 | h1
    · rw [h0, hr0]
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h1
      refine hr3 (r b) b ?_
      have := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.neg_mem_small₂ S (hr1 b hb)
      rwa [neg_sub] at this
  have hiff : ∀ β ∈ s, ∀ b ∈ supp, (r b = β ↔ b - β ∈ S.T) := by
    intro β hβ b hb
    constructor
    · intro h; rw [← h]; exact hr1 b hb
    · intro h; rw [hr3 b β h, hidem β hβ]
  refine ⟨s, Finset.mem_insert_self _ _, fun β hβ => ?_, fun a ha b hb hab => ?_, fun k => ?_⟩
  · rcases Finset.mem_insert.1 hβ with h0 | h1
    · rw [h0]; exact zero_mem _
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h1
      have h2 : b - r b ∈ S.lat n := hT (hr1 b hb)
      have := sub_mem (hsl b hb) h2
      rwa [sub_sub_cancel] at this
  · rw [← hidem a ha, ← hidem b hb]
    exact hr3 a b hab
  · rw [sum_single_sub (y k) (hout k),
      ← Finset.sum_fiberwise_of_maps_to (g := r) (t := s) hrs]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [classComponent_sub_supp β (y k) (hout k), ← Finset.sum_filter, ainf_mono_sum]
    rw [Finset.filter_congr (fun b hb => (hiff β hβ b hb).symm)]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbT := (Finset.mem_filter.1 hb).2
    have := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.mono_add_T S ((hiff β hβ b (Finset.mem_filter.1 hb).1).1 hbT)
      β ((y k).coeff b)
    rw [add_sub_cancel] at this
    rw [this]

theorem sum_triangularCombination_eq {m Q : ℕ} (e : Fin m → Fin Q → S.Ainf) (U : Fin m → Fin m → S.PS) (i : ℕ)
    (la : Fin m → S.Ainf) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < i), la k • triangularCombination S U e k =
      initialCombination S e i (fun j => ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < i),
        if j ≤ k then la k * S.mono 0 (U j k) else 0) := by
  classical
  unfold initialCombination triangularCombination
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k.val < i := (Finset.mem_filter.1 hk).2
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
  omega

theorem almostOrthogonalUpTo_mono {m Q n i : ℕ} {e : Fin m → Fin Q → S.Ainf} {U : Fin m → Fin m → S.PS}
    {C C' : ℝ} (h : almostOrthogonalUpTo S n U e i C) (hC : C ≤ C') : almostOrthogonalUpTo S n U e i C' :=
  ⟨h.1, h.2.1, fun la hla k hk => (h.2.2 la hla k hk).trans
    (mul_le_mul_of_nonneg_right hC (vectorSpectralNorm_nonneg S _))⟩

theorem componentBoundConst_mono {C CF : ℝ} (hC : 0 ≤ C) (hCF : 0 ≤ CF) {k l : ℕ} (hkl : k ≤ l) :
    componentBoundConst C CF k ≤ componentBoundConst C CF l := by
  refine monotone_nat_of_le_succ (fun j => ?_) hkl
  show componentBoundConst C CF j ≤ max (componentBoundConst C CF j * max 1 C) (CF * C)
  refine le_max_of_le_left ?_
  have := componentBoundConst_nonneg hC hCF j
  nlinarith [le_max_left 1 C]

theorem almostInvariantConst_mono {M R : ℝ} (hM : 1 ≤ M) (hR : 0 ≤ R) {k l : ℕ} (hkl : k ≤ l) :
    almostInvariantConst M R k ≤ almostInvariantConst M R l := by
  refine monotone_nat_of_le_succ (fun j => ?_) hkl
  show almostInvariantConst M R j ≤ max (almostInvariantConst M R j * M) R
  refine le_max_of_le_left ?_
  have := almostInvariantConst_nonneg (M := M) hR j
  nlinarith

end

end AbsoluteGrothendieck.UniformSenBounds.Core
