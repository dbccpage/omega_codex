import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.IncreasingUnionGluing
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.Defs
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.Statements
section
open Topology Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.QuotientChainShortExact
open ArithmeticGroupCohomology.Top ArithmeticGroupCohomology.DiagonalVanishingSplitting
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]

def clAt (s : S × D → Γ) (p : S × D) : Set Γ := {h | ∃ᶠ y in 𝓝 p.2, s (p.1, y) = h}
def clOf (s : S × D → Γ) (C : Set (S × D)) : Set Γ := {h | ∃ p ∈ C, h ∈ clAt s p}

theorem clAt_sub {s : S × D → Γ} {p : S × D} {A : Set Γ} (hA : ∀ᶠ y in 𝓝 p.2, s (p.1, y) ∈ A) :
    clAt s p ⊆ A := fun h hh => by
  obtain ⟨y, hy1, hy2⟩ := (Filter.Frequently.and_eventually hh hA).exists
  rw [← hy1]; exact hy2

theorem clAt_fin {s : S × D → Γ} (hs : IsSec Γ s) (p : S × D) : (clAt s p).Finite := by
  obtain ⟨A, hA, h⟩ := hs.2 p.1 p.2
  exact hA.subset (clAt_sub h)

theorem clAt_ev {s : S × D → Γ} (hs : IsSec Γ s) (p : S × D) :
    ∀ᶠ y in 𝓝 p.2, s (p.1, y) ∈ clAt s p := by
  obtain ⟨A, hA, h⟩ := hs.2 p.1 p.2
  have h2 : ∀ a ∈ A, ∀ᶠ y in 𝓝 p.2, a ∉ clAt s p → s (p.1, y) ≠ a := by
    intro a _
    by_cases ha : a ∈ clAt s p
    · exact Eventually.of_forall fun _ h => (h ha).elim
    · have : ∀ᶠ y in 𝓝 p.2, ¬ s (p.1, y) = a := Filter.not_frequently.1 ha
      filter_upwards [this] with y hy _ using hy
  filter_upwards [h, (eventually_all_finite hA).2 h2] with y hy1 hy2
  by_contra hc
  exact hy2 _ hy1 hc rfl

theorem clOf_fin {s : S × D → Γ} (hs : IsSec Γ s) {C : Set (S × D)} (hC : Cpc C) : (clOf s C).Finite := by
  have exists_place_above₆ : ∀ σ, ∃ A : Set Γ, A.Finite ∧ ∀ y ∈ {x | (σ, x) ∈ C}, clAt s (σ, y) ⊆ A := by
    intro σ
    have hloc : ∀ y, ∃ t : Set D, IsOpen t ∧ y ∈ t ∧ ∃ A : Set Γ, A.Finite ∧ ∀ y' ∈ t, s (σ, y') ∈ A := by
      intro y
      obtain ⟨A, hA, h⟩ := hs.2 σ y
      obtain ⟨t, ht, hto, hyt⟩ := eventually_nhds_iff.1 h
      exact ⟨t, hto, hyt, A, hA, ht⟩
    choose t ht hyt A hA htA using hloc
    obtain ⟨F, hF⟩ := (hC.2 σ).elim_finite_subcover t ht (fun y _ => Set.mem_iUnion.2 ⟨y, hyt y⟩)
    refine ⟨⋃ i ∈ F, A i, F.finite_toSet.biUnion fun i _ => hA i, fun y hy => ?_⟩
    obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (hF hy)
    refine (clAt_sub (p := (σ, y)) ?_).trans fun g hg => Set.mem_iUnion₂.2 ⟨i, hi, hg⟩
    filter_upwards [(ht i).mem_nhds hyi] with y' hy'
    exact htA i y' hy'
  choose A hA hyA using exists_place_above₆
  refine (hC.1.biUnion fun σ _ => hA σ).subset ?_
  rintro h ⟨p, hp, hh⟩
  exact Set.mem_iUnion₂.2 ⟨p.1, ⟨p, hp, rfl⟩, hyA p.1 p.2 hp hh⟩

theorem clOf_of [ContinuousConstSMul Γ D] {s : S × D → Γ} (hs : IsSec Γ s) {C : Set (S × D)} {p : S × D}
    {h γ : Γ} (hh : h ∈ clAt s p) (hp : γ • p ∈ C) : γ * h ∈ clOf s C := by
  refine ⟨γ • p, hp, ?_⟩
  have ht : Tendsto (fun y : D => γ • y) (𝓝 p.2) (𝓝 (γ • p).2) := (continuous_const_smul γ).tendsto p.2
  refine ht.frequently (p := fun y => s ((γ • p).1, y) = γ * h) ?_
  refine Filter.Frequently.mono hh fun y hy => ?_
  have e : s (γ • (p.1, y)) = γ * s (p.1, y) := hs.1 γ (p.1, y)
  rw [hy] at e
  exact e

def tm {q : ℕ} (c : AlexanderSpanierCochain₂ S D Λ q) (γ : Γ) (σ : S) (x : Fin (q + 1) → D) : Λ := c (γ • σ) fun i => γ • x i

theorem eventually_tm_eq_zero [ContinuousConstSMul Γ D] {q : ℕ} {c : AlexanderSpanierCochain₂ S D Λ q} {C : Set (S × D)} (hc : c ∈ van Λ Cᶜ q)
    {γ : Γ} {p : S × D} (hp : γ • p ∉ C) : ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), tm c γ p.1 x = 0 := by
  have hcont : Continuous fun x : Fin (q + 1) → D => (fun i => γ • x i) :=
    continuous_pi fun i => (continuous_const_smul γ).comp (continuous_apply i)
  exact (hcont.tendsto (fun _ => p.2)).eventually (hc (γ • p) hp)

theorem sum_canon {q : ℕ} {c : AlexanderSpanierCochain₂ S D Λ q}
    {C : Set (S × D)} {A : Finset Γ} {p : S × D} {h : Γ}
    {x : Fin (q + 1) → D} (hx : ∀ δ ∈ A, (δ * h⁻¹) • p ∉ C → tm c (δ * h⁻¹) p.1 x = 0) :
    ∑ δ ∈ A, tm c (δ * h⁻¹) p.1 x =
      ∑ γ ∈ (A.image fun δ => δ * h⁻¹).filter (fun γ => γ • p ∈ C), tm c γ p.1 x := by
  rw [Finset.sum_filter, Finset.sum_image (fun a _ b _ e => mul_right_cancel e)]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  split_ifs with h1
  · rfl
  · exact hx δ hδ h1

theorem mem_canon [ContinuousConstSMul Γ D] {s : S × D → Γ} (hs : IsSec Γ s) {C : Set (S × D)} {A : Finset Γ}
    (hA : clOf s C ⊆ A) {p : S × D} {h : Γ} (hh : h ∈ clAt s p) (γ : Γ) :
    γ ∈ (A.image fun δ => δ * h⁻¹).filter (fun γ => γ • p ∈ C) ↔ γ • p ∈ C := by
  simp only [Finset.mem_filter, Finset.mem_image]
  exact ⟨fun h' => h'.2, fun h' => ⟨⟨γ * h, hA (clOf_of hs hh h'), by simp⟩, h'⟩⟩

theorem germ_eq [ContinuousConstSMul Γ D] {s : S × D → Γ} (hs : IsSec Γ s) {q : ℕ} {c : AlexanderSpanierCochain₂ S D Λ q}
    {C : Set (S × D)} (hc : c ∈ van Λ Cᶜ q) {A A' : Finset Γ} (hA : clOf s C ⊆ A) (hA' : clOf s C ⊆ A')
    (p : S × D) : ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), ∀ h ∈ clAt s p, ∀ h' ∈ clAt s p,
      ∑ δ ∈ A, tm c (δ * h⁻¹) p.1 x = ∑ δ ∈ A', tm c (δ * h'⁻¹) p.1 x := by
  have hH := clAt_fin hs p
  have hev : ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), ∀ h ∈ clAt s p, ∀ δ ∈ A ∪ A',
      (δ * h⁻¹) • p ∉ C → tm c (δ * h⁻¹) p.1 x = 0 := by
    refine (eventually_all_finite hH).2 fun h _ => (Filter.eventually_all_finset _).2 fun δ _ => ?_
    by_cases hm : (δ * h⁻¹) • p ∈ C
    · exact Eventually.of_forall fun _ h => (h hm).elim
    · filter_upwards [eventually_tm_eq_zero hc hm] with x hx _ using hx
  filter_upwards [hev] with x hx h hh h' hh'
  rw [sum_canon fun δ hδ => hx h hh δ (Finset.mem_union_left _ hδ),
    sum_canon fun δ hδ => hx h' hh' δ (Finset.mem_union_right _ hδ)]
  congr 1
  ext γ
  rw [mem_canon hs hA hh, mem_canon hs hA' hh']

end ArithmeticGroupCohomology.QuotientChainShortExact
end
end
section
open Topology Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.QuotientChainShortExact
open ArithmeticGroupCohomology.Top ArithmeticGroupCohomology.DiagonalVanishingSplitting
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]

def avA (s : S × D → Γ) {q : ℕ} (A : Finset Γ) (c : AlexanderSpanierCochain₂ S D Λ q) : AlexanderSpanierCochain₂ S D Λ q :=
  fun σ x => ∑ δ ∈ A, tm c (δ * (s (σ, x 0))⁻¹) σ x

variable {s : S × D → Γ} {q : ℕ}

theorem avA_mem_invt (hs : IsSec Γ s) (A : Finset Γ) (c : AlexanderSpanierCochain₂ S D Λ q) : avA s A c ∈ invt Λ Γ q := by
  intro γ σ x
  have e : s (γ • σ, γ • x 0) = γ * s (σ, x 0) := hs.1 γ (σ, x 0)
  simp only [avA, tm, e, mul_inv_rev, mul_smul, inv_smul_smul]

theorem avA_add (A : Finset Γ) (c c' : AlexanderSpanierCochain₂ S D Λ q) : avA s A (c + c') = avA s A c + avA s A c' := by
  funext σ x; simp [avA, tm, Finset.sum_add_distrib]

theorem avA_smul (A : Finset Γ) (a : Λ) (c : AlexanderSpanierCochain₂ S D Λ q) : avA s A (a • c) = a • avA s A c := by
  funext σ x; simp [avA, tm, Finset.mul_sum]

theorem avA_trans (A : Finset Γ) (γ : Γ) (c : AlexanderSpanierCochain₂ S D Λ q) :
    avA s A (Top.trans Λ Γ q γ c) = avA s (A.image (γ⁻¹ * ·)) c := by
  funext σ x
  simp only [avA]
  rw [Finset.sum_image (fun a _ b _ e => mul_left_cancel e)]
  refine Finset.sum_congr rfl fun δ _ => ?_
  simp [tm, Top.trans, mul_smul]

theorem van_anti {U V : Set (S × D)} (h : V ⊆ U) : van Λ U q ≤ van Λ V q := fun _ hf p hp => hf p (h hp)

theorem avA_eventually_eq [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c : AlexanderSpanierCochain₂ S D Λ q} {C : Set (S × D)}
    (hc : c ∈ van Λ Cᶜ q) {A A' : Finset Γ} (hA : clOf s C ⊆ A) (hA' : clOf s C ⊆ A') (p : S × D) :
    ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), avA s A c p.1 x = avA s A' c p.1 x := by
  have h0 : ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), s (p.1, x 0) ∈ clAt s p :=
    ((continuous_apply 0).tendsto (fun _ : Fin (q + 1) => p.2)).eventually (clAt_ev hs p)
  filter_upwards [germ_eq hs hc hA hA' p, h0] with x hx h0
  exact hx _ h0 _ h0

theorem avA_sub_avA_mem_neg [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c : AlexanderSpanierCochain₂ S D Λ q} {C C' : Set (S × D)}
    {A A' : Finset Γ} (h1 : c ∈ van Λ Cᶜ q) (h1A : clOf s C ⊆ A) (h2 : c ∈ van Λ C'ᶜ q)
    (h2A : clOf s C' ⊆ A') : avA s A c - avA s A' c ∈ neg Λ Γ Set.univ q := by
  refine ⟨Submodule.sub_mem _ (avA_mem_invt hs _ _) (avA_mem_invt hs _ _), fun p _ => ?_⟩
  have u1 : (A : Set Γ) ⊆ ↑(A ∪ A') := Finset.coe_subset.2 Finset.subset_union_left
  have u2 : (A' : Set Γ) ⊆ ↑(A ∪ A') := Finset.coe_subset.2 Finset.subset_union_right
  filter_upwards [avA_eventually_eq hs h1 h1A (h1A.trans u1) p, avA_eventually_eq hs h2 (h2A.trans u2) h2A p] with x e1 e2
  simp [e1, e2]

def Adm (s : S × D → Γ) (c : AlexanderSpanierCochain₂ S D Λ q) (C : Set (S × D)) (A : Finset Γ) : Prop :=
  Cpc C ∧ c ∈ van Λ Cᶜ q ∧ clOf s C ⊆ A

def avS (s : S × D → Γ) (c : AlexanderSpanierCochain₂ S D Λ q) : AlexanderSpanierCochain₂ S D Λ q :=
  if h : ∃ C A, Adm s c C A then avA s (Classical.choose (Classical.choose_spec h)) c else 0

theorem exists_adm_avS_eq_avA {c : AlexanderSpanierCochain₂ S D Λ q} (h : ∃ C A, Adm s c C A) : ∃ C A, Adm s c C A ∧ avS s c = avA s A c := by
  refine ⟨Classical.choose h, Classical.choose (Classical.choose_spec h),
    Classical.choose_spec (Classical.choose_spec h), ?_⟩
  rw [avS, dif_pos h]

theorem avS_sub_avA_mem_neg [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c : AlexanderSpanierCochain₂ S D Λ q} {C : Set (S × D)} {A : Finset Γ}
    (h : Adm s c C A) : avS s c - avA s A c ∈ neg Λ Γ Set.univ q := by
  obtain ⟨C', A', h', e⟩ := exists_adm_avS_eq_avA ⟨C, A, h⟩
  rw [e]
  exact avA_sub_avA_mem_neg hs h'.2.1 h'.2.2 h.2.1 h.2.2

def compactlySupportedUnion (q : ℕ) : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q) where
  carrier := {c | ∃ C, Cpc C ∧ c ∈ van Λ Cᶜ q}
  add_mem' := by
    rintro f g ⟨C, hC, hf⟩ ⟨C', hC', hg⟩
    refine ⟨C ∪ C', compactSupportSet_union₂ hC hC', Submodule.add_mem _ (van_anti ?_ hf) (van_anti ?_ hg)⟩
    · exact Set.compl_subset_compl.2 Set.subset_union_left
    · exact Set.compl_subset_compl.2 Set.subset_union_right
  zero_mem' := ⟨∅, compactSupportSet_empty₂, Submodule.zero_mem _⟩
  smul_mem' := by
    rintro a f ⟨C, hC, hf⟩
    exact ⟨C, hC, Submodule.smul_mem _ a hf⟩

theorem mem_compactlySupportedCochains_iff {c : AlexanderSpanierCochain₂ S D Λ q} : c ∈ compactCochains S D Λ q ↔ ∃ C, Cpc C ∧ c ∈ van Λ Cᶜ q := by
  constructor
  · intro h
    have hle : compactCochains S D Λ q ≤ compactlySupportedUnion q := iSup₂_le fun C hC g hg => ⟨C, hC, hg⟩
    exact hle h
  · rintro ⟨C, hC, h⟩
    exact (le_iSup₂_of_le (f := fun C (_ : C ∈ {C : Set (S × D) | Cpc C}) => van Λ Cᶜ q) C hC le_rfl) h

theorem adm_of (hs : IsSec Γ s) {c : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ compactCochains S D Λ q) : ∃ C A, Adm s c C A := by
  obtain ⟨C, hC, h⟩ := mem_compactlySupportedCochains_iff.1 hc
  exact ⟨C, (clOf_fin hs hC).toFinset, hC, h, by simp⟩

theorem adm_mono {c : AlexanderSpanierCochain₂ S D Λ q} {C : Set (S × D)} {A B : Finset Γ} (h : Adm s c C A) (hAB : A ⊆ B) :
    Adm s c C B := ⟨h.1, h.2.1, h.2.2.trans (Finset.coe_subset.2 hAB)⟩

theorem clOf_union (C C' : Set (S × D)) : clOf s (C ∪ C') ⊆ clOf s C ∪ clOf s C' := by
  rintro h ⟨p, hp | hp, hh⟩
  · exact Or.inl ⟨p, hp, hh⟩
  · exact Or.inr ⟨p, hp, hh⟩

theorem adm_add {c c' : AlexanderSpanierCochain₂ S D Λ q} {C C' : Set (S × D)} {A A' : Finset Γ} (h : Adm s c C A)
    (h' : Adm s c' C' A') : Adm s (c + c') (C ∪ C') (A ∪ A') := by
  refine ⟨compactSupportSet_union₂ h.1 h'.1, Submodule.add_mem _ (van_anti ?_ h.2.1) (van_anti ?_ h'.2.1), ?_⟩
  · exact Set.compl_subset_compl.2 Set.subset_union_left
  · exact Set.compl_subset_compl.2 Set.subset_union_right
  · refine (clOf_union C C').trans ?_
    rw [Finset.coe_union]
    exact Set.union_subset_union h.2.2 h'.2.2

theorem avS_add_sub_mem_neg [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c c' : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ compactCochains S D Λ q)
    (hc' : c' ∈ compactCochains S D Λ q) : avS s (c + c') - avS s c - avS s c' ∈ neg Λ Γ Set.univ q := by
  obtain ⟨C, A, h⟩ := adm_of hs hc
  obtain ⟨C', A', h'⟩ := adm_of hs hc'
  have e0 := avS_sub_avA_mem_neg hs (adm_add h h')
  have e1 := avS_sub_avA_mem_neg hs (adm_mono h (Finset.subset_union_left (s₂ := A')))
  have e2 := avS_sub_avA_mem_neg hs (adm_mono h' (Finset.subset_union_right (s₁ := A)))
  rw [avA_add] at e0
  have := Submodule.sub_mem _ (Submodule.sub_mem _ e0 e1) e2
  convert this using 1
  abel

theorem avS_smul_sub_mem_neg [ContinuousConstSMul Γ D] (hs : IsSec Γ s) (a : Λ) {c : AlexanderSpanierCochain₂ S D Λ q}
    (hc : c ∈ compactCochains S D Λ q) : avS s (a • c) - a • avS s c ∈ neg Λ Γ Set.univ q := by
  obtain ⟨C, A, h⟩ := adm_of hs hc
  have e0 := avS_sub_avA_mem_neg hs (⟨h.1, Submodule.smul_mem _ a h.2.1, h.2.2⟩ : Adm s (a • c) C A)
  have e1 := avS_sub_avA_mem_neg hs h
  rw [avA_smul] at e0
  have := Submodule.sub_mem _ e0 (Submodule.smul_mem _ a e1)
  convert this using 1
  rw [smul_sub]
  abel

theorem cpc_preimage_inv_smul [ContinuousConstSMul Γ D] {C : Set (S × D)} (hC : Cpc C) (γ : Γ) :
    Cpc {p : S × D | γ⁻¹ • p ∈ C} := by
  refine ⟨(hC.1.image fun σ => γ • σ).subset ?_, fun σ => ?_⟩
  · rintro σ ⟨p, hp, rfl⟩
    exact ⟨(γ⁻¹ • p).1, ⟨_, hp, rfl⟩, by simp⟩
  · have e : {x | (σ, x) ∈ {p : S × D | γ⁻¹ • p ∈ C}} = (fun x => γ • x) '' {x | (γ⁻¹ • σ, x) ∈ C} := by
      ext x
      constructor
      · intro hx
        exact ⟨γ⁻¹ • x, hx, by simp⟩
      · rintro ⟨y, hy, rfl⟩
        show (γ⁻¹ • σ, γ⁻¹ • γ • y) ∈ C
        simpa using hy
    rw [e]
    exact (hC.2 _).image (continuous_const_smul γ)

theorem adm_trans [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c : AlexanderSpanierCochain₂ S D Λ q} {C : Set (S × D)}
    {A : Finset Γ} (h : Adm s c C A) (γ : Γ) :
    Adm s (Top.trans Λ Γ q γ c) {p : S × D | γ⁻¹ • p ∈ C} (A.image (γ * ·)) := by
  refine ⟨cpc_preimage_inv_smul h.1 γ, fun p hp => eventually_tm_eq_zero h.2.1 hp, ?_⟩
  rintro g ⟨p, hp, hg⟩
  have := h.2.2 (clOf_of hs hg hp)
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
  exact ⟨γ⁻¹ * g, this, by simp⟩

theorem average_trans_sub_average_mem_neg [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ compactCochains S D Λ q) (γ : Γ) :
    avS s (Top.trans Λ Γ q γ c) - avS s c ∈ neg Λ Γ Set.univ q := by
  obtain ⟨C, A, h⟩ := adm_of hs hc
  have e1 := avS_sub_avA_mem_neg hs (adm_trans hs h γ)
  have e : (A.image (γ * ·)).image (γ⁻¹ * ·) = A := by
    rw [Finset.image_image]; simp [Function.comp_def]
  rw [avA_trans, e] at e1
  have e2 := avS_sub_avA_mem_neg hs h
  have := Submodule.sub_mem _ e1 e2
  convert this using 1
  abel

end ArithmeticGroupCohomology.QuotientChainShortExact
end
end
section
open Topology Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.QuotientChainShortExact
open ArithmeticGroupCohomology.Top ArithmeticGroupCohomology.DiagonalVanishingSplitting
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
variable {s : S × D → Γ} {q : ℕ}

theorem clAt_ne (hs : IsSec Γ s) (p : S × D) : (clAt s p).Nonempty := by
  obtain ⟨y, hy⟩ := (clAt_ev hs p).exists
  exact ⟨_, hy⟩

theorem finite_average_eventually_eq_sum_translates [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c : AlexanderSpanierCochain₂ S D Λ q} {C : Set (S × D)}
    (hc : c ∈ van Λ Cᶜ q) {A : Finset Γ} (hA : clOf s C ⊆ A) (p : S × D) :
    ∃ T : Finset Γ, (∀ γ, γ ∈ T ↔ γ • p ∈ C) ∧
      ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), avA s A c p.1 x = ∑ γ ∈ T, tm c γ p.1 x := by
  obtain ⟨h0, hh0⟩ := clAt_ne hs p
  refine ⟨(A.image fun δ => δ * h0⁻¹).filter (fun γ => γ • p ∈ C), mem_canon hs hA hh0, ?_⟩
  have hev : ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), ∀ h ∈ clAt s p, ∀ δ ∈ A,
      (δ * h⁻¹) • p ∉ C → tm c (δ * h⁻¹) p.1 x = 0 := by
    refine (eventually_all_finite (clAt_fin hs p)).2 fun h _ =>
      (Filter.eventually_all_finset _).2 fun δ _ => ?_
    by_cases hm : (δ * h⁻¹) • p ∈ C
    · exact Eventually.of_forall fun _ h => (h hm).elim
    · filter_upwards [eventually_tm_eq_zero hc hm] with x hx _ using hx
  have h0' : ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), s (p.1, x 0) ∈ clAt s p :=
    ((continuous_apply 0).tendsto (fun _ : Fin (q + 1) => p.2)).eventually (clAt_ev hs p)
  filter_upwards [hev, h0'] with x hx hx0
  show ∑ δ ∈ A, tm c (δ * (s (p.1, x 0))⁻¹) p.1 x = _
  rw [sum_canon (hx _ hx0)]
  congr 1
  ext γ
  rw [mem_canon hs hA hx0, mem_canon hs hA hh0]

theorem finite_average_mem_neg_compl_sat [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c : AlexanderSpanierCochain₂ S D Λ q} {C : Set (S × D)}
    {A : Finset Γ} (h : Adm s c C A) : avA s A c ∈ neg Λ Γ (sat Γ C)ᶜ q := by
  refine ⟨avA_mem_invt hs A c, fun p hp => ?_⟩
  obtain ⟨T, hT, hev⟩ := finite_average_eventually_eq_sum_translates hs h.2.1 h.2.2 p
  filter_upwards [hev] with x hx
  rw [hx]
  exact Finset.sum_eq_zero fun γ hγ => (hp ⟨γ, (hT γ).1 hγ⟩).elim

theorem average_mem_cpt_of_mem_ccs [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ compactCochains S D Λ q) :
    avS s c ∈ cpt Λ Γ Set.univ q := by
  obtain ⟨C, A, h⟩ := adm_of hs hc
  refine mem_cpt.2 ⟨C, h.1, Set.subset_univ _, ?_⟩
  have e := avS_sub_avA_mem_neg hs h
  have := Submodule.add_mem _ (neg_anti (Set.subset_univ _) q e) (finite_average_mem_neg_compl_sat hs h)
  simpa using this

theorem cpc_setOf_exists_smul_mem [ContinuousConstSMul Γ D] {F : Set Γ} (hF : F.Finite) {C : Set (S × D)} (hC : Cpc C) :
    Cpc {p : S × D | ∃ γ ∈ F, γ • p ∈ C} := by
  refine ⟨(hF.biUnion fun γ _ => hC.1.image fun σ => γ⁻¹ • σ).subset ?_, fun σ => ?_⟩
  · rintro σ ⟨p, ⟨γ, hγ, hp⟩, rfl⟩
    exact Set.mem_iUnion₂.2 ⟨γ, hγ, ⟨(γ • p).1, ⟨_, hp, rfl⟩, by simp⟩⟩
  · have e : {x | (σ, x) ∈ {p : S × D | ∃ γ ∈ F, γ • p ∈ C}} =
        ⋃ γ ∈ F, (fun x => γ⁻¹ • x) '' {x | (γ • σ, x) ∈ C} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨γ, hγ, hx⟩
        exact ⟨γ, hγ, γ • x, hx, by simp⟩
      · rintro ⟨γ, hγ, y, hy, rfl⟩
        exact ⟨γ, hγ, by simpa using hy⟩
    rw [e]
    exact hF.isCompact_biUnion fun γ _ => (hC.2 _).image (continuous_const_smul _)

theorem exists_average_sub_mem_neg [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ cpt Λ Γ Set.univ q) :
    ∃ c ∈ compactCochains S D Λ q, avS s c - f ∈ neg Λ Γ Set.univ q := by
  obtain ⟨C, hC, -, hfC⟩ := mem_cpt.1 hf
  have hC2 := cpc_setOf_exists_smul_mem (clOf_fin hs hC) hC
  set C2 : Set (S × D) := {p | ∃ γ ∈ clOf s C, γ • p ∈ C} with hC2d
  set c := cut (fun p => s p = 1) f with hcd
  have hc2 : c ∈ van Λ C2ᶜ q := by
    intro p hp
    by_cases hps : p ∈ sat Γ C
    · refine vanishesNearDiagonal_cut₂ (Or.inr ?_)
      obtain ⟨γ, hγ⟩ := hps
      have h1 : (1 : Γ) ∉ clAt s p := fun h1 => hp ⟨γ, by simpa using clOf_of hs h1 hγ, hγ⟩
      exact Filter.not_frequently.1 h1
    · exact vanishesNearDiagonal_cut₂ (Or.inl (hfC.2 p hps))
  set A := (clOf_fin hs hC2).toFinset ∪ {1} with hAd
  have hAdm : Adm s c C2 A := ⟨hC2, hc2, by simp [A]⟩
  refine ⟨c, mem_compactlySupportedCochains_iff.2 ⟨C2, hC2, hc2⟩, ?_⟩
  have e : avA s A c = f := by
    funext σ x
    have ht : ∀ δ, tm c (δ * (s (σ, x 0))⁻¹) σ x = if δ = 1 then f σ x else 0 := by
      intro δ
      have e1 : s ((δ * (s (σ, x 0))⁻¹) • σ, (δ * (s (σ, x 0))⁻¹) • x 0) = δ := by
        have := hs.1 (δ * (s (σ, x 0))⁻¹) (σ, x 0)
        rw [show ((δ * (s (σ, x 0))⁻¹) • σ, (δ * (s (σ, x 0))⁻¹) • x 0) =
          (δ * (s (σ, x 0))⁻¹) • (σ, x 0) from rfl, this]
        simp
      simp only [tm, hcd, cut, e1]
      split_ifs
      · exact hfC.1 _ σ x
      · rfl
    show ∑ δ ∈ A, tm c (δ * (s (σ, x 0))⁻¹) σ x = f σ x
    rw [Finset.sum_congr rfl fun δ _ => ht δ, Finset.sum_ite_eq']
    simp [A]
  have := avS_sub_avA_mem_neg hs hAdm
  rwa [e] at this

end ArithmeticGroupCohomology.QuotientChainShortExact
end
end
section
open Topology Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.QuotientChainShortExact
open ArithmeticGroupCohomology.Top ArithmeticGroupCohomology.DiagonalVanishingSplitting
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
variable {s : S × D → Γ} {q : ℕ}

theorem average_mem_neg_of_mem_van [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c : AlexanderSpanierCochain₂ S D Λ q}
    (hc : c ∈ van Λ Set.univ q) : avS s c ∈ neg Λ Γ Set.univ q := by
  have h : Adm s c ∅ ∅ := ⟨compactSupportSet_empty₂, by simpa using hc, fun h ⟨p, hp, _⟩ => hp.elim⟩
  have e := avS_sub_avA_mem_neg hs h
  have z : avA s (∅ : Finset Γ) c = 0 := by funext σ x; simp [avA]
  rwa [z, sub_zero] at e

theorem average_sub_sub_mem_neg [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c c' : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ compactCochains S D Λ q)
    (hc' : c' ∈ compactCochains S D Λ q) : avS s (c - c') - (avS s c - avS s c') ∈ neg Λ Γ Set.univ q := by
  have e1 := avS_add_sub_mem_neg hs (Submodule.sub_mem _ hc hc') hc'
  rw [sub_add_cancel] at e1
  have := Submodule.neg_mem _ e1
  convert this using 1
  abel

theorem trans_mem_ccs [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ compactCochains S D Λ q) (γ : Γ) :
    Top.trans Λ Γ q γ c ∈ compactCochains S D Λ q := by
  obtain ⟨C, A, h⟩ := adm_of hs hc
  exact mem_compactlySupportedCochains_iff.2 ⟨_, (adm_trans hs h γ).1, (adm_trans hs h γ).2.1⟩

theorem average_mem_neg_of_mem_span_trans_sub [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {u : AlexanderSpanierCochain₂ S D Λ q}
    (hu : u ∈ Submodule.span Λ {f | ∃ γ, ∃ c' ∈ compactCochains S D Λ q, f = Top.trans Λ Γ q γ c' - c'}) :
    u ∈ compactCochains S D Λ q ∧ avS s u ∈ neg Λ Γ Set.univ q := by
  induction hu using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨γ, c', hc', rfl⟩ := hf
    have h1 := trans_mem_ccs hs hc' γ
    refine ⟨Submodule.sub_mem _ h1 hc', ?_⟩
    have := Submodule.add_mem _ (average_sub_sub_mem_neg hs h1 hc') (average_trans_sub_average_mem_neg hs hc' γ)
    simpa using this
  | zero => exact ⟨Submodule.zero_mem _, average_mem_neg_of_mem_van hs (Submodule.zero_mem _)⟩
  | add x y _ _ hx hy =>
    refine ⟨Submodule.add_mem _ hx.1 hy.1, ?_⟩
    have := Submodule.add_mem _ (avS_add_sub_mem_neg hs hx.1 hy.1) (Submodule.add_mem _ hx.2 hy.2)
    convert this using 1
    abel
  | smul a x _ hx =>
    refine ⟨Submodule.smul_mem _ a hx.1, ?_⟩
    have := Submodule.add_mem _ (avS_smul_sub_mem_neg hs a hx.1) (Submodule.smul_mem _ a hx.2)
    simpa using this

theorem sum_trans_cut (hs : IsSec Γ s) (A : Finset Γ) (c : AlexanderSpanierCochain₂ S D Λ q) :
    ∑ δ ∈ A, Top.trans Λ Γ q δ (cut (fun p => s p = 1) (Top.trans Λ Γ q δ⁻¹ c)) = cut (fun p => s p ∈ A) c := by
  funext σ x
  have e : ∀ δ : Γ, s (δ⁻¹ • σ, δ⁻¹ • x 0) = δ⁻¹ * s (σ, x 0) := fun δ => hs.1 δ⁻¹ (σ, x 0)
  simp only [Finset.sum_apply, cut, Top.trans, LinearMap.coe_mk, AddHom.coe_mk, e, inv_mul_eq_one, inv_inv,
    smul_inv_smul]
  rw [Finset.sum_ite_eq']
  congr 1

theorem sum_cut (A : Finset Γ) (c : AlexanderSpanierCochain₂ S D Λ q) :
    ∑ δ ∈ A, cut (fun p => s p = 1) (Top.trans Λ Γ q δ⁻¹ c) = cut (fun p => s p = 1) (avA s A c) := by
  funext σ x
  simp only [Finset.sum_apply]
  by_cases h1 : s (σ, x 0) = 1 <;> simp [cut, h1, avA, tm, Top.trans]

theorem average_mem_neg_iff_mem_span_sup_van [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ compactCochains S D Λ q) :
    avS s c ∈ neg Λ Γ Set.univ q ↔
      c ∈ (Submodule.span Λ {f | ∃ γ, ∃ c' ∈ compactCochains S D Λ q, f = Top.trans Λ Γ q γ c' - c'}) ⊔ van Λ Set.univ q := by
  constructor
  · intro hn
    obtain ⟨C, A, h⟩ := adm_of hs hc
    have hA : avA s A c ∈ neg Λ Γ Set.univ q := by
      have := Submodule.sub_mem _ hn (avS_sub_avA_mem_neg hs h)
      simpa using this
    have hk : ∀ δ : Γ, cut (fun p => s p = 1) (Top.trans Λ Γ q δ⁻¹ c) ∈ compactCochains S D Λ q := fun δ =>
      mem_compactlySupportedCochains_iff.2 ⟨_, (adm_trans hs h δ⁻¹).1, fun p hp => vanishesNearDiagonal_cut₂ (Or.inl ((adm_trans hs h δ⁻¹).2.1 p hp))⟩
    have hspan : ∑ δ ∈ A, (Top.trans Λ Γ q δ (cut (fun p => s p = 1) (Top.trans Λ Γ q δ⁻¹ c)) -
        cut (fun p => s p = 1) (Top.trans Λ Γ q δ⁻¹ c)) ∈
        Submodule.span Λ {f | ∃ γ, ∃ c' ∈ compactCochains S D Λ q, f = Top.trans Λ Γ q γ c' - c'} :=
      Submodule.sum_mem _ fun δ _ => Submodule.subset_span ⟨δ, _, hk δ, rfl⟩
    have hv1 : cut (fun p => s p = 1) (avA s A c) ∈ van Λ Set.univ q := fun p _ =>
      vanishesNearDiagonal_cut₂ (Or.inl (hA.2 p trivial))
    have e3 : c - cut (fun p => s p ∈ A) c = cut (fun p => ¬ s p ∈ A) c := by
      funext σ x; by_cases h' : s (σ, x 0) ∈ A <;> simp [cut, h']
    have hv2 : c - cut (fun p => s p ∈ A) c ∈ van Λ Set.univ q := by
      rw [e3]
      intro p _
      by_cases hp : p ∈ C
      · refine vanishesNearDiagonal_cut₂ (Or.inr ?_)
        filter_upwards [clAt_ev hs p] with y hy
        exact not_not.2 (h.2.2 ⟨p, hp, hy⟩)
      · exact vanishesNearDiagonal_cut₂ (Or.inl (h.2.1 p hp))
    refine Submodule.mem_sup.2 ⟨_, hspan, _, Submodule.add_mem _ hv1 hv2, ?_⟩
    rw [Finset.sum_sub_distrib, sum_trans_cut hs, sum_cut]
    abel
  · intro hm
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hm
    have h1 := average_mem_neg_of_mem_span_trans_sub hs hu
    have hvc : v ∈ compactCochains S D Λ q := mem_compactlySupportedCochains_iff.2 ⟨∅, compactSupportSet_empty₂, by simpa using hv⟩
    have := Submodule.add_mem _ (avS_add_sub_mem_neg hs h1.1 hvc) (Submodule.add_mem _ h1.2 (average_mem_neg_of_mem_van hs hv))
    convert this using 1
    abel

theorem dif_invt {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ invt Λ Γ q) : dif q f ∈ invt Λ Γ (q + 1) := by
  intro γ σ x
  change ∑ i : Fin (q + 2), (-1 : Λ) ^ (i : ℕ) * f (γ • σ) (fun j => γ • x (i.succAbove j)) =
    ∑ i : Fin (q + 2), (-1 : Λ) ^ (i : ℕ) * f σ (fun j => x (i.succAbove j))
  exact Finset.sum_congr rfl fun i _ => congrArg _ (hf γ σ _)

theorem finite_average_dif_sub_dif_mem_neg [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c : AlexanderSpanierCochain₂ S D Λ q} {C : Set (S × D)}
    {A : Finset Γ} (hc : c ∈ van Λ Cᶜ q) (hA : clOf s C ⊆ A) :
    avA s A (dif q c) - dif q (avA s A c) ∈ neg Λ Γ Set.univ (q + 1) := by
  refine ⟨Submodule.sub_mem _ (avA_mem_invt hs _ _) (dif_invt (avA_mem_invt hs _ _)), fun p _ => ?_⟩
  obtain ⟨T, hT, hev⟩ := finite_average_eventually_eq_sum_translates hs hc hA p
  obtain ⟨T', hT', hev'⟩ := finite_average_eventually_eq_sum_translates hs (CoboundaryZigzag.dif_van hc) hA p
  have eT : T' = T := Finset.ext fun γ => by rw [hT, hT']
  rw [eT] at hev'
  have hfaces : ∀ i : Fin (q + 2), ∀ᶠ x in 𝓝 (fun _ : Fin (q + 2) => p.2),
      avA s A c p.1 (fun j => x (i.succAbove j)) = ∑ γ ∈ T, tm c γ p.1 (fun j => x (i.succAbove j)) := by
    intro i
    have hcont : Continuous fun x : Fin (q + 2) → D => fun j => x (i.succAbove j) :=
      continuous_pi fun j => continuous_apply _
    exact (hcont.tendsto (fun _ => p.2)).eventually hev
  filter_upwards [hev', eventually_all.2 hfaces] with x h1 h2
  rw [Pi.sub_apply, Pi.sub_apply, h1, sub_eq_zero]
  change _ = ∑ i : Fin (q + 2), (-1 : Λ) ^ (i : ℕ) * avA s A c p.1 (fun j => x (i.succAbove j))
  simp only [h2]
  simp only [tm, dif, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  exact Finset.sum_comm

theorem average_dif_sub_dif_mem_neg [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ compactCochains S D Λ q) :
    avS s (dif q c) - dif q (avS s c) ∈ neg Λ Γ Set.univ (q + 1) := by
  obtain ⟨C, A, h⟩ := adm_of hs hc
  have h' : Adm s (dif q c) C A := ⟨h.1, CoboundaryZigzag.dif_van h.2.1, h.2.2⟩
  have e1 := avS_sub_avA_mem_neg hs h'
  have e2 := avS_sub_avA_mem_neg hs h
  have e3 : dif q (avS s c - avA s A c) ∈ neg Λ Γ Set.univ (q + 1) := ⟨dif_invt e2.1, CoboundaryZigzag.dif_van e2.2⟩
  have := Submodule.add_mem _ (Submodule.sub_mem _ e1 e3) (finite_average_dif_sub_dif_mem_neg hs h.2.1 h.2.2)
  convert this using 1
  rw [map_sub]
  abel

end ArithmeticGroupCohomology.QuotientChainShortExact
end
end
section
open Topology Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.QuotientChainShortExact
open ArithmeticGroupCohomology.Top ArithmeticGroupCohomology.DiagonalVanishingSplitting
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
variable {s : S × D → Γ} {q : ℕ} {φ : S → S → Λ}

theorem kernelOperator_apply_eq_sum₂ (hφ : IsKer Γ φ) (f : AlexanderSpanierCochain₂ S D Λ q) (σ : S) (x : Fin (q + 1) → D) :
    kernelOperator₂ φ f σ x = ∑ τ ∈ (hφ.row σ).toFinset, φ σ τ * f τ x := by
  unfold kernelOperator₂
  apply finsum_eq_sum_of_support_subset
  intro τ hτ
  simp only [Set.Finite.coe_toFinset, Set.mem_setOf_eq]
  intro h0
  apply hτ
  simp [h0]

theorem kernelOperator_sub₂ (hφ : IsKer Γ φ) (f g : AlexanderSpanierCochain₂ S D Λ q) : kernelOperator₂ φ (f - g) = kernelOperator₂ φ f - kernelOperator₂ φ g := by
  funext σ x
  rw [Pi.sub_apply, Pi.sub_apply, kernelOperator_apply_eq_sum₂ hφ, kernelOperator_apply_eq_sum₂ hφ, kernelOperator_apply_eq_sum₂ hφ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Pi.sub_apply, Pi.sub_apply, mul_sub]

theorem kernelOperator_mem_invt (hφ : IsKer Γ φ) {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ invt Λ Γ q) : kernelOperator₂ φ f ∈ invt Λ Γ q := by
  intro γ σ x
  simp only [kernelOperator₂]
  rw [← finsum_comp_equiv (MulAction.toPerm γ : Equiv.Perm S)]
  congr 1
  funext τ
  simp only [MulAction.toPerm_apply, hφ.inv]
  rw [hf γ τ x]

theorem kernelOperator_mem_van_univ (hφ : IsKer Γ φ) {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ van Λ Set.univ q) :
    kernelOperator₂ φ f ∈ van Λ Set.univ q := by
  intro p _
  have h : ∀ τ ∈ (hφ.row p.1).toFinset, ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), f τ x = 0 :=
    fun τ _ => hf (τ, p.2) trivial
  filter_upwards [(Filter.eventually_all_finset _).2 h] with x hx
  rw [kernelOperator_apply_eq_sum₂ hφ]
  exact Finset.sum_eq_zero fun τ hτ => by rw [hx τ hτ, mul_zero]

def kernelSupportSet (φ : S → S → Λ) (C : Set (S × D)) : Set (S × D) := {p | ∃ τ, φ p.1 τ ≠ 0 ∧ (τ, p.2) ∈ C}

theorem cpc_kernelSupportSet (hφ : IsKer Γ φ) {C : Set (S × D)} (hC : Cpc C) : Cpc (kernelSupportSet φ C) := by
  refine ⟨(hC.1.biUnion fun τ _ => hφ.col τ).subset ?_, fun σ => ?_⟩
  · rintro σ ⟨p, ⟨τ, hτ, hp⟩, rfl⟩
    exact Set.mem_iUnion₂.2 ⟨τ, ⟨_, hp, rfl⟩, hτ⟩
  · have e : {x | (σ, x) ∈ kernelSupportSet φ C} = ⋃ τ ∈ {τ | φ σ τ ≠ 0}, {x | (τ, x) ∈ C} := by
      ext x; simp [kernelSupportSet]
    rw [e]
    exact (hφ.row σ).isCompact_biUnion fun τ _ => hC.2 τ

theorem kernelOperator_mem_van_compl_kernelSupportSet (hφ : IsKer Γ φ) {c : AlexanderSpanierCochain₂ S D Λ q} {C : Set (S × D)} (hc : c ∈ van Λ Cᶜ q) :
    kernelOperator₂ φ c ∈ van Λ (kernelSupportSet φ C)ᶜ q := by
  intro p hp
  have h : ∀ τ ∈ (hφ.row p.1).toFinset, ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), c τ x = 0 := by
    intro τ hτ
    exact hc (τ, p.2) fun hm => hp ⟨τ, by simpa using hτ, hm⟩
  filter_upwards [(Filter.eventually_all_finset _).2 h] with x hx
  rw [kernelOperator_apply_eq_sum₂ hφ]
  exact Finset.sum_eq_zero fun τ hτ => by rw [hx τ hτ, mul_zero]

theorem translate_kernelOperator_eq_sum (hφ : IsKer Γ φ) (c : AlexanderSpanierCochain₂ S D Λ q) (γ : Γ) (σ : S) (x : Fin (q + 1) → D) :
    tm (kernelOperator₂ φ c) γ σ x = ∑ τ ∈ (hφ.row σ).toFinset, φ σ τ * tm c γ τ x := by
  have e : tm (kernelOperator₂ φ c) γ σ x = kernelOperator₂ φ (fun τ y => tm c γ τ y) σ x := by
    simp only [tm, kernelOperator₂]
    rw [← finsum_comp_equiv (MulAction.toPerm γ : Equiv.Perm S)]
    simp only [MulAction.toPerm_apply, hφ.inv]
  rw [e, kernelOperator_apply_eq_sum₂ hφ]

theorem finite_average_kernelOperator_sub_mem_neg [ContinuousConstSMul Γ D] (hs : IsSec Γ s) (hφ : IsKer Γ φ) {c : AlexanderSpanierCochain₂ S D Λ q}
    {C : Set (S × D)} {A B : Finset Γ} (hc : c ∈ van Λ Cᶜ q) (hA : clOf s C ⊆ A)
    (hB : clOf s (kernelSupportSet φ C) ⊆ B) : avA s B (kernelOperator₂ φ c) - kernelOperator₂ φ (avA s A c) ∈ neg Λ Γ Set.univ q := by
  refine ⟨Submodule.sub_mem _ (avA_mem_invt hs _ _) (kernelOperator_mem_invt hφ (avA_mem_invt hs _ _)), fun p _ => ?_⟩
  obtain ⟨T', hT', hev'⟩ := finite_average_eventually_eq_sum_translates hs (kernelOperator_mem_van_compl_kernelSupportSet hφ hc) hB p
  have hcan : ∀ τ ∈ (hφ.row p.1).toFinset, ∃ T : Finset Γ, (∀ γ, γ ∈ T ↔ γ • (τ, p.2) ∈ C) ∧
      ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), avA s A c τ x = ∑ γ ∈ T, tm c γ τ x :=
    fun τ _ => finite_average_eventually_eq_sum_translates hs hc hA (τ, p.2)
  choose! T hT hevT using hcan
  have hsub : ∀ τ ∈ (hφ.row p.1).toFinset, T τ ⊆ T' := by
    intro τ hτ γ hγ
    refine (hT' γ).2 ⟨γ • τ, ?_, (hT τ hτ γ).1 hγ⟩
    have h1 : φ p.1 τ ≠ 0 := by simpa using hτ
    show φ (γ • p.1) (γ • τ) ≠ 0
    rwa [hφ.inv]
  have hz : ∀ τ ∈ (hφ.row p.1).toFinset, ∀ γ ∈ T', ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2),
      γ ∉ T τ → tm c γ τ x = 0 := by
    intro τ hτ γ _
    by_cases hm : γ ∈ T τ
    · exact Eventually.of_forall fun _ h => (h hm).elim
    · filter_upwards [eventually_tm_eq_zero (p := (τ, p.2)) hc fun h => hm ((hT τ hτ γ).2 h)] with x hx _ using hx
  filter_upwards [hev', (Filter.eventually_all_finset _).2 fun τ hτ => hevT τ hτ,
    (Filter.eventually_all_finset _).2 fun τ hτ => (Filter.eventually_all_finset T').2 (hz τ hτ)]
    with x h1 h2 h3
  rw [Pi.sub_apply, Pi.sub_apply, h1, kernelOperator_apply_eq_sum₂ hφ, sub_eq_zero]
  simp only [translate_kernelOperator_eq_sum hφ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  rw [h2 τ hτ, Finset.mul_sum]
  symm
  refine Finset.sum_subset (hsub τ hτ) fun γ hγ hn => ?_
  rw [h3 τ hτ γ hγ hn, mul_zero]

theorem average_kernelOperator_sub_mem_neg [ContinuousConstSMul Γ D] (hs : IsSec Γ s) (hφ : IsKer Γ φ) {c : AlexanderSpanierCochain₂ S D Λ q}
    (hc : c ∈ compactCochains S D Λ q) : avS s (kernelOperator₂ φ c) - kernelOperator₂ φ (avS s c) ∈ neg Λ Γ Set.univ q := by
  obtain ⟨C, A, h⟩ := adm_of hs hc
  have hK : Adm s (kernelOperator₂ φ c) (kernelSupportSet φ C) (clOf_fin hs (cpc_kernelSupportSet hφ h.1)).toFinset :=
    ⟨cpc_kernelSupportSet hφ h.1, kernelOperator_mem_van_compl_kernelSupportSet hφ h.2.1, by simp⟩
  have e1 := avS_sub_avA_mem_neg hs hK
  have e2 := avS_sub_avA_mem_neg hs h
  have e3 : kernelOperator₂ φ (avS s c - avA s A c) ∈ neg Λ Γ Set.univ q := ⟨kernelOperator_mem_invt hφ e2.1, kernelOperator_mem_van_univ hφ e2.2⟩
  have := Submodule.add_mem _ (Submodule.sub_mem _ e1 e3) (finite_average_kernelOperator_sub_mem_neg hs hφ h.2.1 h.2.2 hK.2.2)
  convert this using 1
  rw [kernelOperator_sub₂ hφ]
  abel

end ArithmeticGroupCohomology.QuotientChainShortExact
end
end
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.QuotientChainShortExact
section proj
variable {T Γ X : Type} [CommRing T] [Group Γ] [AddCommGroup X] [Module T X]
variable (ρ : Representation T Γ X) (P : X →ₗ[T] X)

abbrev rangeTrivialRepBot : Rep T (⊥ : Subgroup Γ) := Rep.trivial T _ (LinearMap.range P)

def botIn : rangeTrivialRepBot P ⟶ Rep.res (⊥ : Subgroup Γ).subtype (Rep.of ρ) :=
  Rep.ofHom ⟨(LinearMap.range P).subtype, fun g => by
    obtain ⟨g, hg⟩ := g
    have : g = 1 := Subgroup.mem_bot.1 hg
    subst this
    ext x
    simp⟩

def indTo : Rep.ind (⊥ : Subgroup Γ).subtype (rangeTrivialRepBot P) ⟶ Rep.of ρ :=
  (Rep.indResHomEquiv (⊥ : Subgroup Γ).subtype (rangeTrivialRepBot P) (Rep.of ρ)).symm (botIn ρ P)

theorem indTo_mk (h : Γ) (a : LinearMap.range P) :
    (indTo ρ P).hom (Representation.IndV.mk (⊥ : Subgroup Γ).subtype (rangeTrivialRepBot P).ρ h a) = ρ h⁻¹ a.1 := by
  simp [indTo, botIn, Rep.indResHomEquiv]

variable {ρ P}

def summandCoordinates (h3 : ∀ v, ∃ F : Finset Γ, ∀ γ ∉ F, P (ρ γ⁻¹ v) = 0) : X →ₗ[T] (Γ →₀ LinearMap.range P) where
  toFun v := Finsupp.ofSupportFinite
    (fun γ => (⟨P (ρ γ⁻¹ v), LinearMap.mem_range_self P _⟩ : LinearMap.range P)) (by
      obtain ⟨F, hF⟩ := h3 v
      refine F.finite_toSet.subset fun γ hγ => ?_
      by_contra hn
      exact hγ (Subtype.ext (hF γ hn)))
  map_add' v w := Finsupp.ext fun γ => Subtype.ext (by simp [Finsupp.ofSupportFinite_coe])
  map_smul' a v := Finsupp.ext fun γ => Subtype.ext (by simp [Finsupp.ofSupportFinite_coe])

theorem coordinate_apply_eq_proj_rho_inv (h3 : ∀ v, ∃ F : Finset Γ, ∀ γ ∉ F, P (ρ γ⁻¹ v) = 0) (v : X) (γ : Γ) :
    (summandCoordinates h3 v γ).1 = P (ρ γ⁻¹ v) := rfl

def toInducedFromBot (h3 : ∀ v, ∃ F : Finset Γ, ∀ γ ∉ F, P (ρ γ⁻¹ v) = 0) :
    X →ₗ[T] Representation.IndV (⊥ : Subgroup Γ).subtype (rangeTrivialRepBot P).ρ :=
  (Finsupp.lsum T fun γ => Representation.IndV.mk (⊥ : Subgroup Γ).subtype (rangeTrivialRepBot P).ρ γ⁻¹) ∘ₗ summandCoordinates h3

theorem to_from (h3 : ∀ v, ∃ F : Finset Γ, ∀ γ ∉ F, P (ρ γ⁻¹ v) = 0)
    (h4 : ∀ v, ∃ F : Finset Γ, (∀ γ ∉ F, P (ρ γ⁻¹ v) = 0) ∧ v = ∑ γ ∈ F, ρ γ (P (ρ γ⁻¹ v))) (v : X) :
    (indTo ρ P).hom.toLinearMap (toInducedFromBot h3 v) = v := by
  have hΘ : (indTo ρ P).hom.toLinearMap ∘ₗ
      (Finsupp.lsum T fun γ => Representation.IndV.mk (⊥ : Subgroup Γ).subtype (rangeTrivialRepBot P).ρ γ⁻¹) =
      Finsupp.lsum T fun γ => ρ γ ∘ₗ (LinearMap.range P).subtype := by
    refine Finsupp.lhom_ext fun γ a => ?_
    simp only [LinearMap.comp_apply, Finsupp.lsum_single]
    exact (indTo_mk ρ P γ⁻¹ a).trans (by simp)
  have e1 := LinearMap.congr_fun hΘ (summandCoordinates h3 v)
  obtain ⟨F, hF, hv⟩ := h4 v
  have hsupp : (summandCoordinates h3 v).support ⊆ F := by
    intro γ hγ
    by_contra hn
    exact (Finsupp.mem_support_iff.1 hγ) (Subtype.ext (hF γ hn))
  simp only [LinearMap.comp_apply] at e1
  refine e1.trans ?_
  rw [Finsupp.lsum_apply, Finsupp.sum_of_support_subset _ hsupp _ (by simp)]
  conv_rhs => rw [hv]
  exact Finset.sum_congr rfl fun γ _ => rfl

theorem from_to (h1 : ∀ v, P (P v) = P v) (h2 : ∀ γ : Γ, γ ≠ 1 → ∀ v, P (ρ γ (P v)) = 0)
    (h3 : ∀ v, ∃ F : Finset Γ, ∀ γ ∉ F, P (ρ γ⁻¹ v) = 0) :
    toInducedFromBot h3 ∘ₗ (indTo ρ P).hom.toLinearMap = LinearMap.id := by
  refine Representation.IndV.hom_ext _ _ fun h => LinearMap.ext fun a => ?_
  obtain ⟨a, v, rfl⟩ := a
  have e0 : (indTo ρ P).hom.toLinearMap (Representation.IndV.mk (⊥ : Subgroup Γ).subtype (rangeTrivialRepBot P).ρ h ⟨P v, LinearMap.mem_range_self P v⟩) = ρ h⁻¹ (P v) :=
    indTo_mk ρ P h _
  refine (congrArg (toInducedFromBot h3) e0).trans ?_
  have e1 : summandCoordinates h3 (ρ h⁻¹ (P v)) = Finsupp.single h⁻¹ ⟨P v, LinearMap.mem_range_self P v⟩ := by
    refine Finsupp.ext fun γ => Subtype.ext ?_
    have hm : ∀ (g g' : Γ) (x : X), ρ g (ρ g' x) = ρ (g * g') x := fun g g' x => by
      rw [map_mul]; rfl
    rw [coordinate_apply_eq_proj_rho_inv]
    by_cases hγ : γ = h⁻¹
    · subst hγ
      rw [hm]
      simp [h1]
    · rw [Finsupp.single_eq_of_ne hγ, hm]
      exact h2 _ (fun h' => hγ (inv_inj.1 (mul_eq_one_iff_eq_inv.1 h'))) v
  show (Finsupp.lsum T fun γ => Representation.IndV.mk (⊥ : Subgroup Γ).subtype (rangeTrivialRepBot P).ρ γ⁻¹)
    (summandCoordinates h3 (ρ h⁻¹ (P v))) = _
  rw [e1, Finsupp.lsum_single, inv_inv]
  rfl

def indIsoOf (h1 : ∀ v, P (P v) = P v) (h2 : ∀ γ : Γ, γ ≠ 1 → ∀ v, P (ρ γ (P v)) = 0)
    (h4 : ∀ v, ∃ F : Finset Γ, (∀ γ ∉ F, P (ρ γ⁻¹ v) = 0) ∧ v = ∑ γ ∈ F, ρ γ (P (ρ γ⁻¹ v))) :
    Rep.ind (⊥ : Subgroup Γ).subtype (rangeTrivialRepBot P) ≅ Rep.of ρ :=
  have h3 : ∀ v, ∃ F : Finset Γ, ∀ γ ∉ F, P (ρ γ⁻¹ v) = 0 := fun v =>
    let ⟨F, hF, _⟩ := h4 v; ⟨F, hF⟩
  Rep.mkIso (.mk (LinearEquiv.ofLinear (indTo ρ P).hom.toLinearMap (toInducedFromBot h3)
    (LinearMap.ext fun v => to_from h3 h4 v) (from_to h1 h2 h3))
    fun γ => LinearMap.ext fun x => Rep.hom_comm_apply (indTo ρ P) γ x)

theorem acyc_of_proj (h1 : ∀ v, P (P v) = P v) (h2 : ∀ γ : Γ, γ ≠ 1 → ∀ v, P (ρ γ (P v)) = 0)
    (h4 : ∀ v, ∃ F : Finset Γ, (∀ γ ∉ F, P (ρ γ⁻¹ v) = 0) ∧ v = ∑ γ ∈ F, ρ γ (P (ρ γ⁻¹ v))) (j : ℕ) :
    Subsingleton (groupHomology (Rep.of ρ) (j + 1)) := by
  have h0 := isZero_groupHomology_succ_of_subsingleton (rangeTrivialRepBot (Γ := Γ) P) j
  have h5 := h0.of_iso (groupHomology.indIso (⊥ : Subgroup Γ) (rangeTrivialRepBot (Γ := Γ) P) (j + 1))
  have h6 := h5.of_iso ((groupHomology.functor T Γ (j + 1)).mapIso (indIsoOf h1 h2 h4)).symm
  exact ModuleCat.subsingleton_of_isZero h6

end proj
end ArithmeticGroupCohomology.QuotientChainShortExact
end
end
section
open Topology Filter CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.QuotientChainShortExact
open ArithmeticGroupCohomology.Top ArithmeticGroupCohomology.DiagonalVanishingSplitting
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
variable {q : ℕ}

theorem qRep_mk (Pm Q : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q)) (hP : Stab (Γ := Γ) Pm) (hQ : Stab (Γ := Γ) Q) (γ : Γ) (f : Pm) :
    (qRep Γ Pm Q hP hQ).ρ γ (Submodule.mkQ (Q.comap Pm.subtype) f) =
      Submodule.mkQ (Q.comap Pm.subtype) ⟨Top.trans Λ Γ q γ f.1, hP γ f.1 f.2⟩ := rfl

def quotientOperator₂ (Pm Q : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q)) (K : AlexanderSpanierCochain₂ S D Λ q →ₗ[Λ] AlexanderSpanierCochain₂ S D Λ q) (hKP : ∀ f ∈ Pm, K f ∈ Pm)
    (hKQ : ∀ f ∈ Q, K f ∈ Q) : (Pm ⧸ Q.comap Pm.subtype) →ₗ[Λ] (Pm ⧸ Q.comap Pm.subtype) :=
  Submodule.mapQ _ _ (K.restrict hKP) fun _ hf => hKQ _ hf

theorem quotientOperator_mkQ (Pm Q : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q)) (K : AlexanderSpanierCochain₂ S D Λ q →ₗ[Λ] AlexanderSpanierCochain₂ S D Λ q) (hKP : ∀ f ∈ Pm, K f ∈ Pm)
    (hKQ : ∀ f ∈ Q, K f ∈ Q) (f : Pm) :
    quotientOperator₂ Pm Q K hKP hKQ (Submodule.mkQ (Q.comap Pm.subtype) f) =
      Submodule.mkQ (Q.comap Pm.subtype) ⟨K f.1, hKP f.1 f.2⟩ := rfl

theorem acyc_q (Pm Q : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q)) (hP : Stab (Γ := Γ) Pm) (hQ : Stab (Γ := Γ) Q)
    (K : AlexanderSpanierCochain₂ S D Λ q →ₗ[Λ] AlexanderSpanierCochain₂ S D Λ q) (hKP : ∀ f ∈ Pm, K f ∈ Pm) (hKQ : ∀ f ∈ Q, K f ∈ Q)
    (k1 : ∀ f ∈ Pm, K (K f) - K f ∈ Q)
    (k2 : ∀ γ : Γ, γ ≠ 1 → ∀ f ∈ Pm, K (Top.trans Λ Γ q γ (K f)) ∈ Q)
    (k3 : ∀ f ∈ Pm, ∃ F : Finset Γ, (∀ γ ∉ F, K (Top.trans Λ Γ q γ⁻¹ f) ∈ Q) ∧
      f - ∑ γ ∈ F, Top.trans Λ Γ q γ (K (Top.trans Λ Γ q γ⁻¹ f)) ∈ Q) (j : ℕ) :
    Subsingleton (groupHomology (qRep Γ Pm Q hP hQ) (j + 1)) := by
  let ρ₀ : Representation Λ Γ (Pm ⧸ Q.comap Pm.subtype) := (qRep Γ Pm Q hP hQ).ρ
  have hρ : ∀ (γ : Γ) (f : Pm), ρ₀ γ (Submodule.mkQ (Q.comap Pm.subtype) f) =
      Submodule.mkQ (Q.comap Pm.subtype) ⟨Top.trans Λ Γ q γ f.1, hP γ f.1 f.2⟩ := fun _ _ => rfl
  have key : Subsingleton (groupHomology (Rep.of ρ₀) (j + 1)) := by
    refine acyc_of_proj (P := quotientOperator₂ Pm Q K hKP hKQ) ?_ ?_ ?_ j
    · intro v
      obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ v
      rw [quotientOperator_mkQ, quotientOperator_mkQ]
      exact (Submodule.Quotient.eq _).2 (k1 f.1 f.2)
    · intro γ hγ v
      obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ v
      rw [quotientOperator_mkQ, hρ, quotientOperator_mkQ]
      exact (Submodule.Quotient.mk_eq_zero _).2 (k2 γ hγ f.1 f.2)
    · intro v
      obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ v
      obtain ⟨F, hF, hs⟩ := k3 f.1 f.2
      refine ⟨F, fun γ hγ => ?_, ?_⟩
      · rw [hρ, quotientOperator_mkQ]
        exact (Submodule.Quotient.mk_eq_zero _).2 (hF γ hγ)
      · have e : ∀ γ ∈ F, ρ₀ γ (quotientOperator₂ Pm Q K hKP hKQ (ρ₀ γ⁻¹ (Submodule.mkQ (Q.comap Pm.subtype) f))) =
            Submodule.mkQ (Q.comap Pm.subtype) ⟨Top.trans Λ Γ q γ (K (Top.trans Λ Γ q γ⁻¹ f.1)),
              hP γ _ (hKP _ (hP γ⁻¹ f.1 f.2))⟩ := fun γ _ => by
          rw [hρ, quotientOperator_mkQ, hρ]
        rw [Finset.sum_congr rfl e, ← map_sum]
        refine (Submodule.Quotient.eq _).2 ?_
        show (f - ∑ γ ∈ F, _ : Pm).1 ∈ Q
        rw [Submodule.coe_sub, Submodule.coe_sum]
        exact hs
  exact key

end ArithmeticGroupCohomology.QuotientChainShortExact
end
end
section
open Topology Filter CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.QuotientChainShortExact
open ArithmeticGroupCohomology.Top ArithmeticGroupCohomology.DiagonalVanishingSplitting
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
variable {s : S × D → Γ} {q : ℕ}

def cutLinearMap (χ : S × D → Prop) (q : ℕ) : AlexanderSpanierCochain₂ S D Λ q →ₗ[Λ] AlexanderSpanierCochain₂ S D Λ q where
  toFun := cut χ
  map_add' f g := by
    funext σ x
    by_cases h : χ (σ, x 0) <;> simp [cut, h]
  map_smul' a f := by
    funext σ x
    by_cases h : χ (σ, x 0) <;> simp [cut, h]

theorem cutLinearMap_apply (χ : S × D → Prop) (f : AlexanderSpanierCochain₂ S D Λ q) : cutLinearMap (Λ := Λ) χ q f = cut χ f := rfl

theorem stab_van [ContinuousConstSMul Γ D] : Stab (Γ := Γ) (van Λ (Set.univ : Set (S × D)) q) := by
  intro γ f hf
  have hc : f ∈ van Λ (∅ : Set (S × D))ᶜ q := by simpa using hf
  exact fun p _ => eventually_tm_eq_zero hc (γ := γ⁻¹) (by simp)

theorem dif_trans (γ : Γ) (f : AlexanderSpanierCochain₂ S D Λ q) :
    dif q (Top.trans Λ Γ q γ f) = Top.trans Λ Γ (q + 1) γ (dif q f) := rfl

theorem stab_zcs_of_isSec [ContinuousConstSMul Γ D] (hs : IsSec Γ s) : Stab (Γ := Γ) (compactCocycles S D Λ q) := by
  intro γ f hf
  refine ⟨trans_mem_ccs hs hf.1 γ, ?_⟩
  show dif q (Top.trans Λ Γ q γ f) ∈ van Λ Set.univ (q + 1)
  rw [dif_trans]
  exact stab_van γ _ hf.2

theorem cut_van {χ : S × D → Prop} {f : AlexanderSpanierCochain₂ S D Λ q} {U : Set (S × D)} (hf : f ∈ van Λ U q) :
    cut χ f ∈ van Λ U q := fun p hp => vanishesNearDiagonal_cut₂ (Or.inl (hf p hp))

theorem cut_mem_ccs {χ : S × D → Prop} {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ compactCochains S D Λ q) : cut χ f ∈ compactCochains S D Λ q := by
  obtain ⟨C, hC, h⟩ := mem_compactlySupportedCochains_iff.1 hf
  exact mem_compactlySupportedCochains_iff.2 ⟨C, hC, cut_van h⟩

theorem cut_one_idem (f : AlexanderSpanierCochain₂ S D Λ q) (χ : S × D → Prop) : cut χ (cut χ f) = cut χ f := by
  funext σ x
  by_cases h : χ (σ, x 0) <;> simp [cut, h]

theorem cut_trans_cut (hs : IsSec Γ s) {γ : Γ} (hγ : γ ≠ 1) (f : AlexanderSpanierCochain₂ S D Λ q) :
    cut (fun p => s p = 1) (Top.trans Λ Γ q γ (cut (fun p => s p = 1) f)) = 0 := by
  funext σ x
  have e : s (γ⁻¹ • σ, γ⁻¹ • x 0) = γ⁻¹ * s (σ, x 0) := hs.1 γ⁻¹ (σ, x 0)
  by_cases h : s (σ, x 0) = 1
  · simp [cut, h, Top.trans, e, hγ]
  · simp [cut, h]

theorem sub_cut_van (hs : IsSec Γ s) {f : AlexanderSpanierCochain₂ S D Λ q} {C : Set (S × D)} {A : Finset Γ}
    (h : Adm s f C A) : f - cut (fun p => s p ∈ A) f ∈ van Λ Set.univ q := by
  have e3 : f - cut (fun p => s p ∈ A) f = cut (fun p => ¬ s p ∈ A) f := by
    funext σ x; by_cases h' : s (σ, x 0) ∈ A <;> simp [cut, h']
  rw [e3]
  intro p _
  by_cases hp : p ∈ C
  · refine vanishesNearDiagonal_cut₂ (Or.inr ?_)
    filter_upwards [clAt_ev hs p] with y hy
    exact not_not.2 (h.2.2 ⟨p, hp, hy⟩)
  · exact vanishesNearDiagonal_cut₂ (Or.inl (h.2.1 p hp))

theorem acyclic_compactlySupportedCochains [ContinuousConstSMul Γ D] (hs : IsSec Γ s) (hP : Stab (Γ := Γ) (compactCochains S D Λ q))
    (hQ : Stab (Γ := Γ) (van Λ (Set.univ : Set (S × D)) q)) (j : ℕ) :
    Subsingleton (groupHomology (qRep Γ (compactCochains S D Λ q) (van Λ Set.univ q) hP hQ) (j + 1)) := by
  refine acyc_q _ _ hP hQ (cutLinearMap (fun p => s p = 1) q) (fun f hf => by rw [cutLinearMap_apply]; exact cut_mem_ccs hf)
    (fun f hf => by rw [cutLinearMap_apply]; exact cut_van hf)
    ?_ ?_ ?_ j
  · intro f _
    rw [cutLinearMap_apply, cutLinearMap_apply, cut_one_idem, sub_self]
    exact Submodule.zero_mem _
  · intro γ hγ f _
    rw [cutLinearMap_apply, cutLinearMap_apply, cut_trans_cut hs hγ]
    exact Submodule.zero_mem _
  · intro f hf
    obtain ⟨C, A, h⟩ := adm_of hs hf
    refine ⟨A, fun γ hγ p _ => ?_, ?_⟩
    · rw [cutLinearMap_apply]
      by_cases hp : γ⁻¹⁻¹ • p ∈ C
      · refine vanishesNearDiagonal_cut₂ (Or.inr ?_)
        refine Filter.not_frequently.1 fun h1 => hγ ?_
        have := h.2.2 (clOf_of hs h1 hp)
        simpa using this
      · exact vanishesNearDiagonal_cut₂ (Or.inl ((adm_trans hs h γ⁻¹).2.1 p hp))
    · have e := sum_trans_cut (Λ := Λ) hs A f
      simp only [cutLinearMap_apply]
      rw [e]
      exact sub_cut_van hs h

end ArithmeticGroupCohomology.QuotientChainShortExact
end
end
section
open Topology Filter CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.QuotientChainShortExact
open ArithmeticGroupCohomology.Top ArithmeticGroupCohomology.DiagonalVanishingSplitting
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
variable {q : ℕ}

variable (Λ) in
def cU (U : Set (S × D)) (q : ℕ) : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q) where
  carrier := {c | ∃ C, Cpc C ∧ C ⊆ U ∧ c ∈ van Λ Cᶜ q}
  add_mem' := by
    rintro f g ⟨C, hC, hU, hf⟩ ⟨C', hC', hU', hg⟩
    refine ⟨C ∪ C', compactSupportSet_union₂ hC hC', Set.union_subset hU hU',
      Submodule.add_mem _ (van_anti ?_ hf) (van_anti ?_ hg)⟩
    · exact Set.compl_subset_compl.2 Set.subset_union_left
    · exact Set.compl_subset_compl.2 Set.subset_union_right
  zero_mem' := ⟨∅, compactSupportSet_empty₂, Set.empty_subset _, Submodule.zero_mem _⟩
  smul_mem' := by
    rintro a f ⟨C, hC, hU, hf⟩
    exact ⟨C, hC, hU, Submodule.smul_mem _ a hf⟩

variable (Λ) in
def compactSupportCocyclesIn (U : Set (S × D)) (q : ℕ) : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q) :=
  cU Λ U q ⊓ (van Λ (Set.univ : Set (S × D)) (q + 1)).comap (dif q)

theorem mem_fam {U : Set (S × D)} {c : AlexanderSpanierCochain₂ S D Λ q} :
    c ∈ (⨆ C ∈ {C : Set (S × D) | Cpc C ∧ C ⊆ U}, van Λ Cᶜ q) ↔ c ∈ cU Λ U q := by
  constructor
  · intro h
    have hle : (⨆ C ∈ {C : Set (S × D) | Cpc C ∧ C ⊆ U}, van Λ Cᶜ q) ≤ cU Λ U q :=
      iSup₂_le fun C hC g hg => ⟨C, hC.1, hC.2, hg⟩
    exact hle h
  · rintro ⟨C, hC, hU, h⟩
    exact (le_iSup₂_of_le (f := fun C (_ : C ∈ {C : Set (S × D) | Cpc C ∧ C ⊆ U}) => van Λ Cᶜ q)
      C ⟨hC, hU⟩ le_rfl) h

theorem zU_univ_eq_zcs : compactSupportCocyclesIn Λ (Set.univ : Set (S × D)) q = compactCocycles S D Λ q := by
  ext c
  constructor
  · rintro ⟨⟨C, hC, -, h⟩, h2⟩
    exact ⟨mem_compactlySupportedCochains_iff.2 ⟨C, hC, h⟩, h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨C, hC, h⟩ := mem_compactlySupportedCochains_iff.1 h1
    exact ⟨⟨C, hC, Set.subset_univ _, h⟩, h2⟩

theorem stab_cU_of_smul_mem [ContinuousConstSMul Γ D] {U : Set (S × D)} (hU : ∀ (γ : Γ) p, p ∈ U → γ • p ∈ U) :
    Stab (Γ := Γ) (cU Λ U q) := by
  rintro γ f ⟨C, hC, hCU, hf⟩
  refine ⟨{p | γ⁻¹ • p ∈ C}, cpc_preimage_inv_smul hC γ, fun p hp => ?_, fun p hp => eventually_tm_eq_zero hf hp⟩
  have := hU γ _ (hCU hp)
  simpa using this

theorem stab_zU_of_smul_mem [ContinuousConstSMul Γ D] {U : Set (S × D)} (hU : ∀ (γ : Γ) p, p ∈ U → γ • p ∈ U) :
    Stab (Γ := Γ) (compactSupportCocyclesIn Λ U q) := by
  intro γ f hf
  refine ⟨stab_cU_of_smul_mem hU γ f hf.1, ?_⟩
  show dif q (Top.trans Λ Γ q γ f) ∈ van Λ Set.univ (q + 1)
  rw [dif_trans]
  exact stab_van γ _ hf.2

theorem eventually_dif_cut_eq_zero {χ : S × D → Prop} {f : AlexanderSpanierCochain₂ S D Λ q} {p : S × D}
    (hd : ∀ᶠ x in 𝓝 (fun _ : Fin (q + 2) => p.2), dif q f p.1 x = 0)
    (h : VanishesNearDiagonal₂ f p ∨ ∀ᶠ y in 𝓝 p.2, (χ (p.1, y) ↔ χ p)) :
    ∀ᶠ x in 𝓝 (fun _ : Fin (q + 2) => p.2), dif q (cut χ f) p.1 x = 0 := by
  rcases h with h | h
  · have h1 : cut χ f ∈ van Λ ({p} : Set (S × D)) q := by
      rintro p' rfl
      exact vanishesNearDiagonal_cut₂ (Or.inl h)
    exact CoboundaryZigzag.dif_van h1 p rfl
  · have hall : ∀ᶠ x in 𝓝 (fun _ : Fin (q + 2) => p.2), ∀ j, (χ (p.1, x j) ↔ χ p) :=
      eventually_all.2 fun j => ((continuous_apply j).tendsto (fun _ : Fin (q + 2) => p.2)).eventually h
    filter_upwards [hd, hall] with x h1 h2
    change ∑ i : Fin (q + 2), (-1 : Λ) ^ (i : ℕ) * cut χ f p.1 (fun j => x (i.succAbove j)) = 0
    by_cases hp : χ p
    · have : ∀ i : Fin (q + 2), cut χ f p.1 (fun j => x (i.succAbove j)) = f p.1 (fun j => x (i.succAbove j)) := by
        intro i
        have := (h2 (i.succAbove 0)).2 hp
        simp [cut, this]
      simp only [this]
      exact h1
    · have : ∀ i : Fin (q + 2), cut χ f p.1 (fun j => x (i.succAbove j)) = 0 := by
        intro i
        have : ¬ χ (p.1, x (i.succAbove 0)) := fun h' => hp ((h2 _).1 h')
        simp [cut, this]
      simp [this]

end ArithmeticGroupCohomology.QuotientChainShortExact
end
end
section
open Topology Filter CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.QuotientChainShortExact
open ArithmeticGroupCohomology.Top ArithmeticGroupCohomology.DiagonalVanishingSplitting
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
variable {q : ℕ} {σ₀ : S} {V : Set D}

def chi (σ₀ : S) (V : Set D) : S × D → Prop := fun p => p.1 = σ₀ ∧ p.2 ∈ V

theorem chi_uniq (hV : Small Γ σ₀ V) {δ δ' : Γ} {p : S × D} (h : chi σ₀ V (δ⁻¹ • p))
    (h' : chi σ₀ V (δ'⁻¹ • p)) : δ = δ' := by
  have h1 : (δ'⁻¹ * δ) • σ₀ = σ₀ := by
    calc (δ'⁻¹ * δ) • σ₀ = (δ'⁻¹ * δ) • (δ⁻¹ • p).1 := by rw [h.1]
      _ = (δ'⁻¹ • p).1 := by simp [mul_smul]
      _ = σ₀ := h'.1
  have h2 : (δ'⁻¹ * δ) • (δ⁻¹ • p).2 = (δ'⁻¹ • p).2 := by simp [mul_smul]
  have e := hV.2 (δ'⁻¹ * δ) h1 ⟨(δ⁻¹ • p).2, h.2, by rw [h2]; exact h'.2⟩
  exact (inv_mul_eq_one.1 e).symm

theorem chi_off [ContinuousConstSMul Γ D] (hV : Small Γ σ₀ V) {η : Γ} (hη : η ≠ 1) {p : S × D}
    (h : chi σ₀ V (η • p)) : ∀ᶠ y in 𝓝 p.2, ¬ chi σ₀ V (p.1, y) := by
  have hg : ∀ᶠ y in 𝓝 p.2, η • y ∈ V :=
    ((continuous_const_smul η).tendsto p.2).eventually (hV.1.mem_nhds h.2)
  filter_upwards [hg] with y hy hcy
  have e1 : p.1 = σ₀ := hcy.1
  have h1 : η • σ₀ = σ₀ := by
    have := h.1
    simp only [Prod.smul_fst] at this
    rwa [e1] at this
  exact hη (hV.2 η h1 ⟨y, hcy.2, hy⟩)

theorem chi_lc [ContinuousConstSMul Γ D] (hV : Small Γ σ₀ V) {p : S × D}
    (hp : p ∈ sat Γ {p | chi σ₀ V p}) : ∀ᶠ y in 𝓝 p.2, (chi σ₀ V (p.1, y) ↔ chi σ₀ V p) := by
  obtain ⟨γ, hγ⟩ := hp
  by_cases hc : chi σ₀ V p
  · filter_upwards [hV.1.mem_nhds hc.2] with y hy
    exact ⟨fun _ => hc, fun _ => ⟨hc.1, hy⟩⟩
  · have hγ1 : γ ≠ 1 := by
      rintro rfl
      exact hc (by simpa using hγ)
    filter_upwards [chi_off hV hγ1 hγ] with y hy
    exact ⟨fun h => (hy h).elim, fun h => (hc h).elim⟩

theorem cut_chi_mem_zU [ContinuousConstSMul Γ D] (hV : Small Γ σ₀ V) {U : Set (S × D)}
    (hUW : U ⊆ sat Γ {p | chi σ₀ V p}) {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ compactSupportCocyclesIn Λ U q) :
    cut (chi σ₀ V) f ∈ compactSupportCocyclesIn Λ U q := by
  obtain ⟨⟨C, hC, hCU, h⟩, hd⟩ := hf
  refine ⟨⟨C, hC, hCU, cut_van h⟩, fun p _ => eventually_dif_cut_eq_zero (hd p trivial) ?_⟩
  by_cases hp : p ∈ C
  · exact Or.inr (chi_lc hV (hUW (hCU hp)))
  · exact Or.inl (h p hp)

theorem exists_cover [ContinuousConstSMul Γ D] (hV : Small Γ σ₀ V) {C : Set (S × D)} (hC : Cpc C)
    (hCW : C ⊆ sat Γ {p | chi σ₀ V p}) : ∃ F : Finset Γ, ∀ p ∈ C, ∃ δ ∈ F, chi σ₀ V (δ⁻¹ • p) := by
  have exists_place_above₆ : ∀ σ, ∃ F : Finset Γ, ∀ x, (σ, x) ∈ C → ∃ δ ∈ F, chi σ₀ V (δ⁻¹ • (σ, x)) := by
    intro σ
    have ho : ∀ δ : Γ, IsOpen {x : D | chi σ₀ V (δ⁻¹ • (σ, x))} := by
      intro δ
      by_cases h : δ⁻¹ • σ = σ₀
      · have e : {x : D | chi σ₀ V (δ⁻¹ • (σ, x))} = (fun x => δ⁻¹ • x) ⁻¹' V := by
          ext x
          exact ⟨fun hx => hx.2, fun hx => ⟨h, hx⟩⟩
        rw [e]
        exact hV.1.preimage (continuous_const_smul _)
      · have e : {x : D | chi σ₀ V (δ⁻¹ • (σ, x))} = ∅ := by
          ext x
          exact ⟨fun hx => h hx.1, fun hx => hx.elim⟩
        rw [e]
        exact isOpen_empty
    obtain ⟨F, hF⟩ := (hC.2 σ).elim_finite_subcover _ ho (fun x hx => by
      obtain ⟨γ, hγ⟩ := hCW hx
      exact Set.mem_iUnion.2 ⟨γ⁻¹, by simpa using hγ⟩)
    refine ⟨F, fun x hx => ?_⟩
    obtain ⟨δ, hδ, h⟩ := Set.mem_iUnion₂.1 (hF hx)
    exact ⟨δ, hδ, h⟩
  choose F hF using exists_place_above₆
  refine ⟨hC.1.toFinset.biUnion F, fun p hp => ?_⟩
  obtain ⟨δ, hδ, h⟩ := hF p.1 p.2 hp
  exact ⟨δ, Finset.mem_biUnion.2 ⟨p.1, by simpa using ⟨_, hp⟩, hδ⟩, h⟩

theorem sum_chi (hV : Small Γ σ₀ V) (F : Finset Γ) (f : AlexanderSpanierCochain₂ S D Λ q) :
    ∑ δ ∈ F, Top.trans Λ Γ q δ (cut (chi σ₀ V) (Top.trans Λ Γ q δ⁻¹ f)) =
      cut (fun p => ∃ δ ∈ F, chi σ₀ V (δ⁻¹ • p)) f := by
  funext σ x
  have ht : ∀ δ : Γ, Top.trans Λ Γ q δ (cut (chi σ₀ V) (Top.trans Λ Γ q δ⁻¹ f)) σ x =
      if chi σ₀ V (δ⁻¹ • (σ, x 0)) then f σ x else 0 := by
    intro δ
    have e2 : Top.trans Λ Γ q δ⁻¹ f (δ⁻¹ • σ) (fun i => δ⁻¹ • x i) = f σ x := by simp [Top.trans]
    show (if chi σ₀ V (δ⁻¹ • σ, δ⁻¹ • x 0) then Top.trans Λ Γ q δ⁻¹ f (δ⁻¹ • σ) (fun i => δ⁻¹ • x i)
      else 0) = _
    rw [e2]
    rfl
  simp only [Finset.sum_apply, ht, cut]
  by_cases hex : ∃ δ ∈ F, chi σ₀ V (δ⁻¹ • (σ, x 0))
  · obtain ⟨δ₀, hδ₀, hc⟩ := hex
    rw [Finset.sum_eq_single δ₀, if_pos hc, if_pos ⟨δ₀, hδ₀, hc⟩]
    · intro δ _ hne
      exact if_neg fun h => hne (chi_uniq hV h hc)
    · exact fun h => (h hδ₀).elim
  · rw [if_neg hex]
    exact Finset.sum_eq_zero fun δ hδ => if_neg fun h => hex ⟨δ, hδ, h⟩

theorem sub_cut (χ : S × D → Prop) (f : AlexanderSpanierCochain₂ S D Λ q) : f - cut χ f = cut (fun p => ¬ χ p) f := by
  funext σ x
  by_cases h' : χ (σ, x 0) <;> simp [cut, h']

theorem acyc_base [ContinuousConstSMul Γ D] (hV : Small Γ σ₀ V) {U : Set (S × D)}
    (hUW : U ⊆ sat Γ {p | chi σ₀ V p}) (hP : Stab (Γ := Γ) (compactSupportCocyclesIn Λ U q))
    (hQ : Stab (Γ := Γ) (van Λ (Set.univ : Set (S × D)) q)) (j : ℕ) :
    Subsingleton (groupHomology (qRep Γ (compactSupportCocyclesIn Λ U q) (van Λ Set.univ q) hP hQ) (j + 1)) := by
  refine acyc_q _ _ hP hQ (cutLinearMap (chi σ₀ V) q) (fun f hf => by rw [cutLinearMap_apply]; exact cut_chi_mem_zU hV hUW hf)
    (fun f hf => by rw [cutLinearMap_apply]; exact cut_van hf) ?_ ?_ ?_ j
  · intro f _
    rw [cutLinearMap_apply, cutLinearMap_apply, cut_one_idem, sub_self]
    exact Submodule.zero_mem _
  · intro γ hγ f _
    have e : cut (chi σ₀ V) (Top.trans Λ Γ q γ (cut (chi σ₀ V) f)) = 0 := by
      funext σ x
      show (if chi σ₀ V (σ, x 0) then (if chi σ₀ V (γ⁻¹ • σ, γ⁻¹ • x 0) then
        f (γ⁻¹ • σ) (fun i => γ⁻¹ • x i) else 0) else 0) = 0
      by_cases h1 : chi σ₀ V (σ, x 0)
      · by_cases h2 : chi σ₀ V (γ⁻¹ • σ, γ⁻¹ • x 0)
        · exfalso
          have h1' : chi σ₀ V ((1 : Γ)⁻¹ • (σ, x 0)) := by simpa using h1
          have h2' : chi σ₀ V (γ⁻¹ • (σ, x 0)) := h2
          exact hγ (chi_uniq hV h1' h2').symm
        · simp [h2]
      · simp [h1]
    rw [cutLinearMap_apply, cutLinearMap_apply, e]
    exact Submodule.zero_mem _
  · rintro f ⟨⟨C, hC, hCU, hf⟩, -⟩
    obtain ⟨F, hF⟩ := exists_cover hV hC (hCU.trans hUW)
    refine ⟨F, fun γ hγ p _ => ?_, ?_⟩
    · rw [cutLinearMap_apply]
      by_cases hp : γ • p ∈ C
      · refine vanishesNearDiagonal_cut₂ (Or.inr ?_)
        obtain ⟨δ, hδ, h⟩ := hF _ hp
        have hne : δ⁻¹ * γ ≠ 1 := fun e => hγ (by
          have := inv_mul_eq_one.1 e
          rwa [← this])
        refine chi_off hV hne ?_
        rw [mul_smul]
        exact h
      · refine vanishesNearDiagonal_cut₂ (Or.inl (eventually_tm_eq_zero hf (γ := γ⁻¹⁻¹) (by simpa using hp)))
    · simp only [cutLinearMap_apply]
      rw [sum_chi hV]
      rw [sub_cut]
      intro p _
      by_cases hp : p ∈ C
      · refine vanishesNearDiagonal_cut₂ (Or.inr ?_)
        obtain ⟨δ, hδ, h⟩ := hF p hp
        have hg : ∀ᶠ y in 𝓝 p.2, δ⁻¹ • y ∈ V :=
          ((continuous_const_smul δ⁻¹).tendsto p.2).eventually (hV.1.mem_nhds h.2)
        filter_upwards [hg] with y hy
        exact not_not.2 ⟨δ, hδ, h.1, hy⟩
      · exact vanishesNearDiagonal_cut₂ (Or.inl (hf p hp))

end ArithmeticGroupCohomology.QuotientChainShortExact
end
end
section
open Topology Filter CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.QuotientChainShortExact
open ArithmeticGroupCohomology.Top ArithmeticGroupCohomology.DiagonalVanishingSplitting
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
variable {s : S × D → Γ} {q : ℕ} {σ₀ : S} {V : Set D}

theorem mem_ccs_of_mem_zU {U : Set (S × D)} {c : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ compactSupportCocyclesIn Λ U q) : c ∈ compactCochains S D Λ q := by
  obtain ⟨⟨C, hC, -, h⟩, -⟩ := hc
  exact mem_compactlySupportedCochains_iff.2 ⟨C, hC, h⟩

theorem sum_cut_eq (χ : S × D → Prop) (F : Finset Γ) (g : Γ → AlexanderSpanierCochain₂ S D Λ q) :
    ∑ δ ∈ F, cut χ (g δ) = cut χ (∑ δ ∈ F, g δ) := by
  have := map_sum (cutLinearMap (Λ := Λ) χ q) g F
  exact this.symm

theorem mem_van_of_average_mem_neg [ContinuousConstSMul Γ D] (hs : IsSec Γ s) (hV : Small Γ σ₀ V) {U : Set (S × D)}
    (hUW : U ⊆ sat Γ {p | chi σ₀ V p}) {g k : AlexanderSpanierCochain₂ S D Λ q} (hk : k = cut (chi σ₀ V) g)
    (hkU : k ∈ compactSupportCocyclesIn Λ U q) (hn : avS s k ∈ neg Λ Γ Set.univ q) : k ∈ van Λ Set.univ q := by
  obtain ⟨⟨C, hC, hCU, hkC⟩, -⟩ := hkU
  have hA : Adm s k C (clOf_fin hs hC).toFinset := ⟨hC, hkC, by simp⟩
  have hav : avA s (clOf_fin hs hC).toFinset k ∈ neg Λ Γ Set.univ q := by
    have := Submodule.sub_mem _ hn (avS_sub_avA_mem_neg hs hA)
    simpa using this
  intro p _
  by_cases hp : p ∈ C
  · by_cases hc : chi σ₀ V p
    · obtain ⟨T, hT, hev⟩ := finite_average_eventually_eq_sum_translates hs hkC hA.2.2 p
      have h1T : (1 : Γ) ∈ T := (hT 1).2 (by simpa using hp)
      have hoff : ∀ γ ∈ T.erase 1, ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), tm k γ p.1 x = 0 := by
        intro γ hγ
        have hγ1 : γ⁻¹ ≠ 1 := inv_ne_one.2 (Finset.ne_of_mem_erase hγ)
        have h0 : chi σ₀ V (γ⁻¹ • (γ • p)) := by simpa using hc
        have h1 := chi_off hV hγ1 h0
        have hcont : Continuous fun x : Fin (q + 1) → D => γ • x 0 :=
          (continuous_const_smul γ).comp (continuous_apply 0)
        have h2 := (hcont.tendsto (fun _ => p.2)).eventually h1
        filter_upwards [h2] with x hx
        rw [hk]
        have hx' : ¬ chi σ₀ V (γ • p.1, γ • x 0) := hx
        simp [tm, cut, hx']
      filter_upwards [hev, hav.2 p trivial, (Filter.eventually_all_finset _).2 hoff] with x h1 h2 h3
      rw [h1, ← Finset.add_sum_erase T _ h1T, Finset.sum_eq_zero h3, add_zero] at h2
      simpa [tm] using h2
    · rw [hk]
      refine vanishesNearDiagonal_cut₂ (Or.inr ?_)
      filter_upwards [chi_lc hV (hUW (hCU hp))] with y hy h
      exact hc (hy.1 h)
  · exact hkC p hp

theorem sub_chi_van [ContinuousConstSMul Γ D] (hV : Small Γ σ₀ V) {C : Set (S × D)} {F : Finset Γ}
    {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ van Λ Cᶜ q) (hF : ∀ p ∈ C, ∃ δ ∈ F, chi σ₀ V (δ⁻¹ • p)) :
    f - cut (fun p => ∃ δ ∈ F, chi σ₀ V (δ⁻¹ • p)) f ∈ van Λ Set.univ q := by
  rw [sub_cut]
  intro p _
  by_cases hp : p ∈ C
  · refine vanishesNearDiagonal_cut₂ (Or.inr ?_)
    obtain ⟨δ, hδ, h⟩ := hF p hp
    have hg : ∀ᶠ y in 𝓝 p.2, δ⁻¹ • y ∈ V :=
      ((continuous_const_smul δ⁻¹).tendsto p.2).eventually (hV.1.mem_nhds h.2)
    filter_upwards [hg] with y hy
    exact not_not.2 ⟨δ, hδ, h.1, hy⟩
  · exact vanishesNearDiagonal_cut₂ (Or.inl (hf p hp))

theorem inj_small [ContinuousConstSMul Γ D] (hs : IsSec Γ s) (hV : Small Γ σ₀ V) {U : Set (S × D)}
    (hU : ∀ (γ : Γ) p, p ∈ U → γ • p ∈ U) (hUW : U ⊆ sat Γ {p | chi σ₀ V p}) {c : AlexanderSpanierCochain₂ S D Λ q}
    (hc : c ∈ compactSupportCocyclesIn Λ U q) (hn : avS s c ∈ neg Λ Γ Set.univ q) :
    c ∈ (Submodule.span Λ {f | ∃ γ, ∃ c' ∈ compactSupportCocyclesIn Λ U q, f = Top.trans Λ Γ q γ c' - c'}) ⊔
      van Λ Set.univ q := by
  obtain ⟨C, hC, hCU, hf⟩ := hc.1
  obtain ⟨F, hF⟩ := exists_cover hV hC (hCU.trans hUW)
  have hkz : ∀ δ : Γ, cut (chi σ₀ V) (Top.trans Λ Γ q δ⁻¹ c) ∈ compactSupportCocyclesIn Λ U q := fun δ =>
    cut_chi_mem_zU hV hUW (stab_zU_of_smul_mem hU δ⁻¹ c hc)
  have hspan : ∑ δ ∈ F, (Top.trans Λ Γ q δ (cut (chi σ₀ V) (Top.trans Λ Γ q δ⁻¹ c)) -
      cut (chi σ₀ V) (Top.trans Λ Γ q δ⁻¹ c)) ∈
      Submodule.span Λ {f | ∃ γ, ∃ c' ∈ compactSupportCocyclesIn Λ U q, f = Top.trans Λ Γ q γ c' - c'} :=
    Submodule.sum_mem _ fun δ _ => Submodule.subset_span ⟨δ, _, hkz δ, rfl⟩
  have hspan' : ∑ δ ∈ F, (Top.trans Λ Γ q δ (cut (chi σ₀ V) (Top.trans Λ Γ q δ⁻¹ c)) -
      cut (chi σ₀ V) (Top.trans Λ Γ q δ⁻¹ c)) ∈
      Submodule.span Λ {f | ∃ γ, ∃ c' ∈ compactCochains S D Λ q, f = Top.trans Λ Γ q γ c' - c'} :=
    Submodule.sum_mem _ fun δ _ => Submodule.subset_span ⟨δ, _, mem_ccs_of_mem_zU (hkz δ), rfl⟩
  have hkb : ∑ δ ∈ F, cut (chi σ₀ V) (Top.trans Λ Γ q δ⁻¹ c) ∈ compactSupportCocyclesIn Λ U q :=
    Submodule.sum_mem _ fun δ _ => hkz δ
  have hv2 := sub_chi_van hV hf hF
  have hcs := (average_mem_neg_iff_mem_span_sup_van hs (mem_ccs_of_mem_zU hc)).1 hn
  have e0 : ∑ δ ∈ F, cut (chi σ₀ V) (Top.trans Λ Γ q δ⁻¹ c) =
      c - ∑ δ ∈ F, (Top.trans Λ Γ q δ (cut (chi σ₀ V) (Top.trans Λ Γ q δ⁻¹ c)) -
        cut (chi σ₀ V) (Top.trans Λ Γ q δ⁻¹ c)) -
      (c - cut (fun p => ∃ δ ∈ F, chi σ₀ V (δ⁻¹ • p)) c) := by
    rw [Finset.sum_sub_distrib, sum_chi hV]
    abel
  have hker : ∑ δ ∈ F, cut (chi σ₀ V) (Top.trans Λ Γ q δ⁻¹ c) ∈
      (Submodule.span Λ {f | ∃ γ, ∃ c' ∈ compactCochains S D Λ q, f = Top.trans Λ Γ q γ c' - c'}) ⊔
        van Λ Set.univ q := by
    rw [e0]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ hcs (Submodule.mem_sup_left hspan'))
      (Submodule.mem_sup_right hv2)
  have hav := (average_mem_neg_iff_mem_span_sup_van hs (mem_ccs_of_mem_zU hkb)).2 hker
  have hkv := mem_van_of_average_mem_neg hs hV hUW (sum_cut_eq (chi σ₀ V) F _) hkb hav
  refine Submodule.mem_sup.2 ⟨_, hspan, _, Submodule.add_mem _ hkv hv2, ?_⟩
  rw [Finset.sum_sub_distrib, sum_chi hV]
  abel

end ArithmeticGroupCohomology.QuotientChainShortExact
end
end
section
open Topology Filter CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.QuotientChainShortExact
open ArithmeticGroupCohomology.Top ArithmeticGroupCohomology.DiagonalVanishingSplitting
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
variable {q : ℕ}

theorem van_univ_le_zU (U : Set (S × D)) : van Λ (Set.univ : Set (S × D)) q ≤ compactSupportCocyclesIn Λ U q := fun c hc =>
  ⟨⟨∅, compactSupportSet_empty₂, Set.empty_subset _, by simpa using hc⟩, CoboundaryZigzag.dif_van hc⟩

theorem compactSupportCochainsIn_mono {U U' : Set (S × D)} (h : U ⊆ U') : cU Λ U q ≤ cU Λ U' q := by
  rintro c ⟨C, hC, hCU, hc⟩
  exact ⟨C, hC, hCU.trans h, hc⟩

theorem compactSupportCocyclesIn_mono {U U' : Set (S × D)} (h : U ⊆ U') : compactSupportCocyclesIn Λ U q ≤ compactSupportCocyclesIn Λ U' q :=
  fun _ hc => ⟨compactSupportCochainsIn_mono h hc.1, hc.2⟩

theorem van_inter {C C' : Set (S × D)} {c : AlexanderSpanierCochain₂ S D Λ q} (h : c ∈ van Λ Cᶜ q) (h' : c ∈ van Λ C'ᶜ q) :
    c ∈ van Λ (C ∩ C')ᶜ q := by
  intro p hp
  by_cases h1 : p ∈ C
  · exact h' p fun h2 => hp ⟨h1, h2⟩
  · exact h p h1

theorem compactSupportSet_inter [T2Space D] {C C' : Set (S × D)} (h : Cpc C) (h' : Cpc C') : Cpc (C ∩ C') :=
  ⟨h.1.subset (Set.image_mono Set.inter_subset_left), fun σ => (h.2 σ).inter (h'.2 σ)⟩

theorem mem_zU_inter [T2Space D] {U₁ U₂ : Set (S × D)} {c : AlexanderSpanierCochain₂ S D Λ q} (h₁ : c ∈ compactSupportCocyclesIn Λ U₁ q)
    (h₂ : c ∈ compactSupportCocyclesIn Λ U₂ q) : c ∈ compactSupportCocyclesIn Λ (U₁ ∩ U₂) q := by
  obtain ⟨C, hC, hCU, hc⟩ := h₁.1
  obtain ⟨C', hC', hCU', hc'⟩ := h₂.1
  exact ⟨⟨C ∩ C', compactSupportSet_inter hC hC', Set.inter_subset_inter hCU hCU', van_inter hc hc'⟩, h₁.2⟩

theorem split_cut {n : ℕ} (hN : Nice S D Γ n) {U₁ U₂ : Set (S × D)} (h₁ : IsFibrewiseOpen U₁) (h₂ : IsFibrewiseOpen U₂)
    {z : AlexanderSpanierCochain₂ S D Λ q} (hz : z ∈ cU Λ (U₁ ∪ U₂) q) :
    ∃ C₁ C₂ z₁ z₂, Cpc C₁ ∧ Cpc C₂ ∧ C₁ ⊆ U₁ ∧ C₂ ⊆ U₂ ∧ z₁ ∈ van Λ C₁ᶜ q ∧ z₂ ∈ van Λ C₂ᶜ q ∧
      z = z₁ + z₂ := by
  have := nice_t2 hN
  have := completelyNormalSpace_of_nice hN
  obtain ⟨C, hC, hCU, hc⟩ := hz
  have hG : ∀ σ, ∃ G : Set D, IsOpen G ∧ {x | (σ, x) ∈ C} \ {x | (σ, x) ∈ U₂} ⊆ G ∧
      closure G ⊆ ({x | (σ, x) ∈ C} \ {x | (σ, x) ∈ U₁})ᶜ := by
    intro σ
    have k1 := ((hC.2 σ).diff (h₂ σ)).isClosed
    have k2 := ((hC.2 σ).diff (h₁ σ)).isClosed
    refine normal_exists_closure_subset k1 k2.isOpen_compl ?_
    rintro x ⟨hx1, hx2⟩ ⟨-, hx3⟩
    rcases hCU hx1 with h | h
    · exact hx3 h
    · exact hx2 h
  choose G hGo hG1 hG2 using hG
  refine ⟨{p | p ∈ C ∧ p.2 ∈ closure (G p.1)}, {p | p ∈ C ∧ p.2 ∉ G p.1},
    cut (fun p => p.2 ∈ G p.1) z, cut (fun p => ¬ p.2 ∈ G p.1) z,
    ⟨hC.1.subset (Set.image_mono fun p hp => hp.1), fun σ => by
      have := (hC.2 σ).inter_right (isClosed_closure (s := G σ))
      exact this⟩,
    ⟨hC.1.subset (Set.image_mono fun p hp => hp.1), fun σ => (hC.2 σ).diff (hGo σ)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro p ⟨hp1, hp2⟩
    by_contra hn
    exact hG2 p.1 hp2 ⟨hp1, hn⟩
  · rintro p ⟨hp1, hp2⟩
    by_contra hn
    exact hp2 (hG1 p.1 ⟨hp1, hn⟩)
  · intro p hp
    by_cases hpc : p ∈ C
    · refine vanishesNearDiagonal_cut₂ (Or.inr ?_)
      have hnc : p.2 ∉ closure (G p.1) := fun h => hp ⟨hpc, h⟩
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnc] with y hy hg
      exact hy (subset_closure hg)
    · exact vanishesNearDiagonal_cut₂ (Or.inl (hc p hpc))
  · intro p hp
    by_cases hpc : p ∈ C
    · refine vanishesNearDiagonal_cut₂ (Or.inr ?_)
      have hg : p.2 ∈ G p.1 := by
        by_contra hn
        exact hp ⟨hpc, hn⟩
      filter_upwards [(hGo p.1).mem_nhds hg] with y hy
      exact not_not.2 hy
    · exact vanishesNearDiagonal_cut₂ (Or.inl (hc p hpc))
  · exact cut_add _ z

theorem surj_split {n : ℕ} (hN : Nice S D Γ n) (hH : HcTop) {U₁ U₂ : Set (S × D)} (h₁ : IsFibrewiseOpen U₁)
    (h₂ : IsFibrewiseOpen U₂) (hq : n ≤ q) {z : AlexanderSpanierCochain₂ S D Λ q} (hz : z ∈ compactSupportCocyclesIn Λ (U₁ ∪ U₂) q) :
    ∃ a ∈ compactSupportCocyclesIn Λ U₁ q, z - a ∈ compactSupportCocyclesIn Λ U₂ q := by
  have := nice_t2 hN
  obtain ⟨C₁, C₂, z₁, z₂, hC₁, hC₂, hs₁, hs₂, hz₁, hz₂, e⟩ := split_cut hN h₁ h₂ hz.1
  have hd : dif q z ∈ van Λ (Set.univ : Set (S × D)) (q + 1) := hz.2
  have hw2 : dif q z₁ ∈ van Λ C₂ᶜ (q + 1) := by
    have : dif q z₁ = dif q z - dif q z₂ := by rw [e, map_add]; abel
    rw [this]
    exact Submodule.sub_mem _ (van_anti (Set.subset_univ _) hd) (CoboundaryZigzag.dif_van hz₂)
  have hw : dif q z₁ ∈ van Λ (C₁ ∩ C₂)ᶜ (q + 1) := van_inter (CoboundaryZigzag.dif_van hz₁) hw2
  have hopen : IsFibrewiseOpen (U₁ ∩ U₂) := fun σ => (h₁ σ).inter (h₂ σ)
  obtain ⟨e'⟩ := hN.cell
  have hcyc : dif q z₁ ∈ cyc (fun q => ⨆ C ∈ {C : Set (S × D) | Cpc C ∧ C ⊆ U₁ ∩ U₂}, van Λ Cᶜ q) (q + 1) := by
    refine ⟨mem_fam.2 ⟨C₁ ∩ C₂, compactSupportSet_inter hC₁ hC₂, Set.inter_subset_inter hs₁ hs₂, hw⟩, ?_⟩
    show dif (q + 1) (dif q z₁) = 0
    exact CoboundaryZigzag.dif_dif q z₁
  obtain ⟨b, hb, hbd⟩ := hH S D Λ n ⟨e'⟩ (U₁ ∩ U₂) hopen (q + 1) (by omega) hcyc
  have hb' : b ∈ cU Λ (U₁ ∩ U₂) q := mem_fam.1 hb
  refine ⟨z₁ - b, ⟨Submodule.sub_mem _ ⟨C₁, hC₁, hs₁, hz₁⟩ (compactSupportCochainsIn_mono Set.inter_subset_left hb'), ?_⟩, ?_⟩
  · show dif q (z₁ - b) ∈ van Λ Set.univ (q + 1)
    rw [map_sub, hbd, sub_self]
    exact Submodule.zero_mem _
  · have e2 : z - (z₁ - b) = z₂ + b := by rw [e]; abel
    rw [e2]
    refine ⟨Submodule.add_mem _ ⟨C₂, hC₂, hs₂, hz₂⟩ (compactSupportCochainsIn_mono Set.inter_subset_right hb'), ?_⟩
    show dif q (z₂ + b) ∈ van Λ Set.univ (q + 1)
    have e3 : dif q (z₂ + b) = dif q z := by rw [map_add, hbd, e, map_add]; abel
    rw [e3]
    exact hd

end ArithmeticGroupCohomology.QuotientChainShortExact
end
end
