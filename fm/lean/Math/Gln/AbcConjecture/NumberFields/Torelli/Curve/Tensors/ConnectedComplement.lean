import Gln.AbcConjecture.NumberFields.Torelli.Curve.Tensors.NormalForms

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

namespace Surf
variable {S : Surf}

theorem basic_disc (P : S.C) {T : Set S.C} (hT : T.Finite) : ∃ D : Set S.C, IsPreconnected D ∧ D.Nonempty ∧
    D ⊆ Tᶜ ∧ insert P D ∈ 𝓝 P := by
  have h1 : ∀ᶠ u in 𝓝[≠] S.pt P, S.loc P u ∈ Tᶜ ∧ u ∈ (chartAt ℂ P).target := by
    have ht : Tendsto (S.loc P) (𝓝[≠] S.pt P) (𝓝[≠] P) := (map_loc_nhdsNE P).le
    filter_upwards [ht.eventually (nhdsNE_le_cofinite P hT.compl_mem_cofinite),
      (basic_tgt P).filter_mono nhdsWithin_le_nhds] with u h1 h2 using ⟨h1, h2⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at h1
  obtain ⟨r, hr, hball⟩ := h1
  refine ⟨S.loc P '' (ball (S.pt P) r \ {S.pt P}), ?_, ?_, ?_, ?_⟩
  · exact (basic_punct_conn _ r).image _ fun u hu =>
      ((chartAt ℂ P).continuousAt_symm (hball u hu.1 hu.2).2).continuousWithinAt
  · refine ⟨_, S.pt P + ((r / 2 : ℝ) : ℂ), ⟨?_, ?_⟩, rfl⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hr)]
      linarith
    · simp only [mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero]
      exact (half_pos hr).ne'
  · rintro _ ⟨u, hu, rfl⟩; exact (hball u hu.1 hu.2).1
  · have : S.loc P '' ball (S.pt P) r ∈ 𝓝 P := by
      rw [← map_loc_nhds P]; exact image_mem_map (ball_mem_nhds _ hr)
    refine mem_of_superset this ?_
    rintro _ ⟨u, hu, rfl⟩
    by_cases e : u = S.pt P
    · left; rw [e, loc_pt]
    · right; exact ⟨u, ⟨hu, e⟩, rfl⟩

theorem isPreconnected_compl {T : Set S.C} (hT : T.Finite) : IsPreconnected Tᶜ := by
  have hTo : IsOpen Tᶜ := hT.isClosed.isOpen_compl
  choose D hDc hDn hDs hDP using fun P => basic_disc P hT
  intro u v hu hv hsub hsu hsv
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hdis : Disjoint (u ∩ Tᶜ) (v ∩ Tᶜ) := by
    rw [Set.disjoint_iff]
    rintro Q ⟨⟨h1, h2⟩, h3, -⟩
    have : Q ∈ Tᶜ ∩ (u ∩ v) := ⟨h2, h1, h3⟩
    rw [hne] at this; exact this
  have hside : ∀ P, D P ⊆ u ∩ Tᶜ ∨ D P ⊆ v ∩ Tᶜ := fun P =>
    (hDc P).subset_or_subset (hu.inter hTo) (hv.inter hTo) hdis fun Q hQ => by
      rcases hsub (hDs P hQ) with h | h
      · exact Or.inl ⟨h, hDs P hQ⟩
      · exact Or.inr ⟨h, hDs P hQ⟩
  set u' := (u ∩ Tᶜ) ∪ {P | P ∈ T ∧ D P ⊆ u ∩ Tᶜ}
  set v' := (v ∩ Tᶜ) ∪ {P | P ∈ T ∧ D P ⊆ v ∩ Tᶜ}
  have hopen : ∀ w : Set S.C, IsOpen w → IsOpen ((w ∩ Tᶜ) ∪ {P | P ∈ T ∧ D P ⊆ w ∩ Tᶜ}) := by
    intro w hw
    rw [isOpen_iff_mem_nhds]
    rintro P (hP | ⟨hPT, hPD⟩)
    · exact mem_of_superset ((hw.inter hTo).mem_nhds hP) subset_union_left
    · refine mem_of_superset (hDP P) ?_
      rintro Q (rfl | hQ)
      · exact Or.inr ⟨hPT, hPD⟩
      · exact Or.inl (hPD hQ)
  have hcover : u' ∪ v' = univ := by
    refine eq_univ_of_forall fun P => ?_
    by_cases hP : P ∈ T
    · rcases hside P with h | h
      · exact Or.inl (Or.inr ⟨hP, h⟩)
      · exact Or.inr (Or.inr ⟨hP, h⟩)
    · rcases hsub hP with h | h
      · exact Or.inl (Or.inl ⟨h, hP⟩)
      · exact Or.inr (Or.inl ⟨h, hP⟩)
  have hdisj : Disjoint u' v' := by
    rw [Set.disjoint_iff]
    rintro P ⟨h1 | ⟨h1T, h1D⟩, h2 | ⟨h2T, h2D⟩⟩
    · exact hdis.le_bot ⟨h1, h2⟩
    · exact h1.2 h2T
    · exact h2.2 h1T
    · obtain ⟨Q, hQ⟩ := hDn P
      exact Set.disjoint_left.1 hdis (h1D hQ) (h2D hQ)
  have hcl : IsClopen u' := by
    refine ⟨?_, hopen u hu⟩
    rw [← isOpen_compl_iff]
    have : u'ᶜ = v' := by
      ext P
      constructor
      · intro h
        have := hcover ▸ mem_univ P
        rcases this with h' | h'
        · exact absurd h' h
        · exact h'
      · intro h h'
        exact hdisj.le_bot ⟨h', h⟩
    rw [this]; exact hopen v hv
  rcases isClopen_iff.1 hcl with h0 | h0
  · obtain ⟨Q, hQ1, hQ2⟩ := hsu
    have : Q ∈ u' := Or.inl ⟨hQ2, hQ1⟩
    rw [h0] at this; exact this
  · obtain ⟨Q, hQ1, hQ2⟩ := hsv
    have h1 : Q ∈ v' := Or.inl ⟨hQ2, hQ1⟩
    have h2 : Q ∈ u' := by rw [h0]; exact mem_univ Q
    exact hdisj.le_bot ⟨h2, h1⟩

end Surf
end AbcNumberFields.Torelli
