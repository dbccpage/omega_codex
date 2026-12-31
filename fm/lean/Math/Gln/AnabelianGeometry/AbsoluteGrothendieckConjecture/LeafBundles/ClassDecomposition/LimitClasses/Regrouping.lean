import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.GrowthChangeOfCentre
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassSums.SectionIndependence

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Split AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

open scoped Classical

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}
  (B : polydiscConnectionBundle p C' g act d) {r : ℝ} (hr : 0 < r) (hrad : r ∈ admissibleNormRadii C' p) (hp : 0 < p)

include hr hrad hp in
theorem eq_sum_filter_norm_sub_le_and_eq_zero {μ μ' : ℝ} (hμ' : 0 ≤ μ') (hle : μ' ≤ μ)
    {ι ι' : Type*} (s : Finset ι) (s' : Finset ι') (c : ι → C') (c' : ι' → C')
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ < ‖c i - c j‖)
    (hsep' : ∀ i ∈ s', ∀ j ∈ s', i ≠ j → μ' < ‖c' i - c' j‖)
    (u : ι → Fin B.n → MvPowerSeries (Fin g) C') (u' : ι' → Fin B.n → MvPowerSeries (Fin g) C')
    (hu : ∀ i ∈ s, u i ∈ sectionsOfGrowthLe B (c i) μ r) (hu' : ∀ i ∈ s', u' i ∈ sectionsOfGrowthLe B (c' i) μ' r)
    (hsum : ∑ i ∈ s, u i = ∑ i ∈ s', u' i) :
    (∀ i ∈ s, u i = ∑ i' ∈ s'.filter (fun i' => ‖c' i' - c i‖ ≤ μ), u' i') ∧
    (∀ i' ∈ s', (∀ i ∈ s, μ < ‖c' i' - c i‖) → u' i' = 0) := by
  have hμ : 0 ≤ μ := hμ'.trans hle
  have hsubmax : ∀ a b : C', ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
    intro a b
    rw [sub_eq_add_neg]
    simpa using IsUltrametricDist.norm_add_le_max a (-b)
  have hul : ∀ a b c₀ : C', ‖a - c₀‖ ≤ μ → ‖b - c₀‖ ≤ μ → ‖a - b‖ ≤ μ := by
    intro a b c₀ h1 h2
    have e : a - b = (a - c₀) - (b - c₀) := by ring
    rw [e]
    exact (hsubmax _ _).trans (max_le h1 h2)
  have huniq : ∀ i', ∀ i ∈ s, ∀ j ∈ s, ‖c' i' - c i‖ ≤ μ → ‖c' i' - c j‖ ≤ μ → i = j := by
    intro i' i hi j hj h1 h2
    by_contra hne
    have h3 := hsep i hi j hj hne
    have h4 : ‖c i - c j‖ ≤ μ := by
      rw [← norm_neg]
      have e : -(c i - c j) = (c' i' - c i) - (c' i' - c j) := by ring
      rw [e]
      exact (hsubmax _ _).trans (max_le h1 h2)
    linarith
  have hu'μ : ∀ i' ∈ s', u' i' ∈ sectionsOfGrowthLe B (c' i') μ r :=
    fun i' hi' => sectionsOfGrowthLe_mono B _ hle r (hu' i' hi')
  let near : ι' → ι → Prop := fun i' i => ‖c' i' - c i‖ ≤ μ
  let D : ι → Fin B.n → MvPowerSeries (Fin g) C' :=
    fun i => u i - ∑ i' ∈ s'.filter (fun i' => near i' i), u' i'
  have hD : ∀ i ∈ s, D i ∈ sectionsOfGrowthLe B (c i) μ r := by
    intro i hi
    simp only [D, sub_eq_add_neg]
    refine add_mem_sectionsOfGrowthLe₂ B hr hrad _ hμ (hu i hi) (growth_neg B hr hrad _ ?_)
    refine sum_mem_sectionsOfGrowthLe B hr hrad _ hμ _ _ fun i' hi' => ?_
    obtain ⟨hi's, hn⟩ := Finset.mem_filter.1 hi'
    exact mem_sectionsOfGrowthLe_of_norm_sub_le B hr hrad hμ hn (hu'μ i' hi's)
  let Fs : Finset ι' := s'.filter (fun i' => ¬ ∃ i ∈ s, near i' i)
  have hdouble : ∑ i ∈ s, ∑ i' ∈ s'.filter (fun i' => near i' i), u' i' =
      ∑ i' ∈ s'.filter (fun i' => ∃ i ∈ s, near i' i), u' i' := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => ?_
    by_cases h : ∃ i ∈ s, near i' i
    · obtain ⟨i₀, hi₀, hn₀⟩ := h
      rw [if_pos ⟨i₀, hi₀, hn₀⟩, Finset.sum_eq_single i₀]
      · rw [if_pos hn₀]
      · intro j hj hne
        rw [if_neg]
        intro hn
        exact hne (huniq i' j hj i₀ hi₀ hn hn₀)
      · intro h
        exact absurd hi₀ h
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [if_neg]
      exact fun hn => h ⟨i, hi, hn⟩
  have hkey : ∑ i ∈ s, D i = ∑ i' ∈ Fs, u' i' := by
    simp only [D, Finset.sum_sub_distrib]
    rw [hdouble, hsum, ← Finset.sum_filter_add_sum_filter_not s' (fun i' => ∃ i ∈ s, near i' i)]
    abel
  let cl : ι' → Finset ι' := fun i' => Fs.filter (fun j' => ‖c' j' - c' i'‖ ≤ μ)
  have hcl_self : ∀ i' ∈ Fs, i' ∈ cl i' := fun i' hi' =>
    Finset.mem_filter.2 ⟨hi', by simpa using hμ⟩
  have hcl_eq : ∀ i' j', ‖c' i' - c' j'‖ ≤ μ → cl i' = cl j' := by
    intro i' j' h
    ext k
    simp only [cl, Finset.mem_filter]
    constructor
    · rintro ⟨hk, h1⟩
      refine ⟨hk, ?_⟩
      have e : c' k - c' j' = (c' k - c' i') + (c' i' - c' j') := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h)
    · rintro ⟨hk, h1⟩
      refine ⟨hk, ?_⟩
      have e : c' k - c' i' = (c' k - c' j') - (c' i' - c' j') := by ring
      rw [e]
      exact (hsubmax _ _).trans (max_le h1 h)
  let Ks : Finset (Finset ι') := Fs.image cl
  let cen : Finset ι' → C' := fun K => if h : K.Nonempty then c' h.choose else 0
  have descentField1 : ∀ K ∈ Ks, ∃ a ∈ Fs, K = cl a ∧ ∃ b ∈ K, cen K = c' b := by
    intro K hK
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hK
    have hne : (cl a).Nonempty := ⟨a, hcl_self a ha⟩
    refine ⟨a, ha, rfl, hne.choose, hne.choose_spec, ?_⟩
    simp only [cen, dif_pos hne]
  have descentField1_near : ∀ K ∈ Ks, ∀ j ∈ K, ‖c' j - cen K‖ ≤ μ := by
    intro K hK j hj
    obtain ⟨a, ha, rfl, b, hb, hcb⟩ := descentField1 K hK
    rw [hcb]
    exact hul _ _ (c' a) (Finset.mem_filter.1 hj).2 (Finset.mem_filter.1 hb).2
  have hKsub : ∀ K ∈ Ks, K ⊆ Fs := by
    intro K hK j hj
    obtain ⟨a, ha, rfl, -⟩ := descentField1 K hK
    exact (Finset.mem_filter.1 hj).1
  have exists_place_above₆ : ∑ K ∈ Ks, ∑ j ∈ K, u' j = ∑ i' ∈ Fs, u' i' := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := cl) (t := Ks)
      (fun x hx => Finset.mem_image_of_mem cl hx)]
    refine Finset.sum_congr rfl fun K hK => ?_
    congr 1
    obtain ⟨a, ha, rfl, -⟩ := descentField1 K hK
    ext k
    constructor
    · intro hk
      have hk' : k ∈ Fs ∧ ‖c' k - c' a‖ ≤ μ := Finset.mem_filter.1 hk
      exact Finset.mem_filter.2 ⟨hk'.1, hcl_eq k a hk'.2⟩
    · intro hk
      have hk' := Finset.mem_filter.1 hk
      have h2 := hcl_self k hk'.1
      rw [hk'.2] at h2
      exact h2
  let S2 : Finset (ι ⊕ Finset ι') := s.disjSum Ks
  let cc : ι ⊕ Finset ι' → C' := Sum.elim c cen
  let ww : ι ⊕ Finset ι' → Fin B.n → MvPowerSeries (Fin g) C' :=
    Sum.elim D (fun K => -∑ j ∈ K, u' j)
  have hfar : ∀ K ∈ Ks, ∀ i ∈ s, μ < ‖cen K - c i‖ := by
    intro K hK i hi
    obtain ⟨a, ha, rfl, b, hb, hcb⟩ := descentField1 K hK
    rw [hcb]
    have hbF := (Finset.mem_filter.1 hb).1
    have := (Finset.mem_filter.1 hbF).2
    by_contra hle'
    exact this ⟨i, hi, not_lt.1 hle'⟩
  have hzero := uniq_sec B hp hrad S2 cc hμ ?sep ww ?grow ?sum0
  case sep =>
    intro x hx y hy hxy
    rcases x with i | K <;> rcases y with j | K'
    · exact hsep i (Finset.inl_mem_disjSum.1 hx) j (Finset.inl_mem_disjSum.1 hy)
        (fun h => hxy (by rw [h]))
    · have := hfar K' (Finset.inr_mem_disjSum.1 hy) i (Finset.inl_mem_disjSum.1 hx)
      simpa [cc, norm_sub_rev] using this
    · exact hfar K (Finset.inr_mem_disjSum.1 hx) j (Finset.inl_mem_disjSum.1 hy)
    · by_contra hle'
      push Not at hle'
      apply hxy
      obtain ⟨a, ha, rfl, b, hb, hcb⟩ := descentField1 K (Finset.inr_mem_disjSum.1 hx)
      obtain ⟨a', ha', rfl, b', hb', hcb'⟩ := descentField1 K' (Finset.inr_mem_disjSum.1 hy)
      simp only [cc, Sum.elim_inr, hcb, hcb'] at hle'
      rw [← hcl_eq b a (Finset.mem_filter.1 hb).2, ← hcl_eq b' a' (Finset.mem_filter.1 hb').2,
        hcl_eq b b' hle']
  case grow =>
    intro x hx
    rcases x with i | K
    · exact hD i (Finset.inl_mem_disjSum.1 hx)
    · have hK := Finset.inr_mem_disjSum.1 hx
      refine growth_neg B hr hrad _ (sum_mem_sectionsOfGrowthLe B hr hrad _ hμ _ _ fun j hj => ?_)
      exact mem_sectionsOfGrowthLe_of_norm_sub_le B hr hrad hμ (descentField1_near K hK j hj)
        (hu'μ j (Finset.mem_filter.1 (hKsub K hK hj)).1)
  case sum0 =>
    simp only [S2, ww, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib]
    rw [hkey, exists_place_above₆, add_neg_cancel]
  refine ⟨fun i hi => ?_, fun i' hi' hfar' => ?_⟩
  · have h := hzero (Sum.inl i) (Finset.inl_mem_disjSum.2 hi)
    simp only [ww, Sum.elim_inl, D] at h
    exact sub_eq_zero.1 h
  · have hi'F : i' ∈ Fs := Finset.mem_filter.2 ⟨hi', fun ⟨i, hi, hn⟩ => absurd (hfar' i hi) (not_lt.2 hn)⟩
    have hK : cl i' ∈ Ks := Finset.mem_image_of_mem cl hi'F
    have h := hzero (Sum.inr (cl i')) (Finset.inr_mem_disjSum.2 hK)
    simp only [ww, Sum.elim_inr, neg_eq_zero] at h
    exact uniq_sec B hp hrad (cl i') c' hμ'
      (fun a ha b hb hab => hsep' a (Finset.mem_filter.1 (hKsub _ hK ha)).1 b
        (Finset.mem_filter.1 (hKsub _ hK hb)).1 hab)
      u' (fun a ha => hu' a (Finset.mem_filter.1 (hKsub _ hK ha)).1) h i' (hcl_self i' hi'F)

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
