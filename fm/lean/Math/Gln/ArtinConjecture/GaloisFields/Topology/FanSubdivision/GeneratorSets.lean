import Gln.ArtinConjecture.GaloisFields.Topology.InvariantFans.Defs

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.FanCommonRefinement
open Classical ArtinGalois.TFan

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Pos (A : Finset E) (x : E) : Prop :=
  ∃ w : E → ℝ, (∀ v ∈ A, 0 < w v) ∧ ∑ v ∈ A, w v • v = x

def MemClosedCone (A : Finset E) (x : E) : Prop :=
  ∃ w : E → ℝ, (∀ v ∈ A, 0 ≤ w v) ∧ ∑ v ∈ A, w v • v = x

theorem Pos.cl {A : Finset E} {x : E} (h : Pos A x) : MemClosedCone A x := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨w, fun v hv => (hw v hv).le, rfl⟩

theorem cl_zero (A : Finset E) : MemClosedCone A 0 := ⟨0, by simp, by simp⟩

theorem MemClosedCone.add {A : Finset E} {x y : E} (hx : MemClosedCone A x) (hy : MemClosedCone A y) : MemClosedCone A (x + y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a + b, fun v hv => add_nonneg (ha v hv) (hb v hv),
    by simp [add_smul, Finset.sum_add_distrib]⟩

theorem Pos.add_cl {A : Finset E} {x y : E} (hx : Pos A x) (hy : MemClosedCone A y) : Pos A (x + y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a + b, fun v hv => add_pos_of_pos_of_nonneg (ha v hv) (hb v hv),
    by simp [add_smul, Finset.sum_add_distrib]⟩

theorem MemClosedCone.smul {A : Finset E} {x : E} (hx : MemClosedCone A x) {t : ℝ} (ht : 0 ≤ t) : MemClosedCone A (t • x) := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨fun v => t * a v, fun v hv => mul_nonneg ht (ha v hv),
    by simp [Finset.smul_sum, mul_smul]⟩

theorem Pos.smul {A : Finset E} {x : E} (hx : Pos A x) {t : ℝ} (ht : 0 < t) : Pos A (t • x) := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨fun v => t * a v, fun v hv => mul_pos ht (ha v hv),
    by simp [Finset.smul_sum, mul_smul]⟩

theorem MemClosedCone.mono {A B : Finset E} {x : E} (hx : MemClosedCone A x) (h : A ⊆ B) : MemClosedCone B x := by
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨fun v => if v ∈ A then a v else 0, fun v _ => ?_, ?_⟩
  · dsimp only
    split_ifs with hv
    · exact ha v hv
    · exact le_refl 0
  · rw [← Finset.sum_subset h (fun v _ hv => by simp [hv])]
    exact Finset.sum_congr rfl fun v hv => by simp [hv]

theorem MemClosedCone.support {A : Finset E} {x : E} (hx : MemClosedCone A x) : ∃ C ⊆ A, Pos C x := by
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨A.filter (fun v => a v ≠ 0), Finset.filter_subset _ _, a, fun v hv => ?_, ?_⟩
  · obtain ⟨hv, hne⟩ := Finset.mem_filter.1 hv
    exact lt_of_le_of_ne (ha v hv) (Ne.symm hne)
  · refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hn => ?_
    have : a v = 0 := by simpa [hv] using hn
    simp [this]

theorem cl_span {A : Finset E} {x : E} (hx : MemClosedCone A x) : x ∈ Submodule.span ℝ (↑A : Set E) := by
  obtain ⟨a, -, rfl⟩ := hx
  exact Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ (Submodule.subset_span hv)

theorem map_pos {A : Finset E} {x : E} (e : E ≃L[ℝ] E) (hx : Pos A x) :
    Pos (A.image e) (e x) := by
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨fun v => a (e.symm v), ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    simpa using ha u hu
  · rw [Finset.sum_image (fun u _ v _ h => e.injective h), map_sum]
    simp

theorem pos_fixed {A : Finset E} {x : E} (e : E ≃L[ℝ] E) (h : ∀ v ∈ A, e v = v) (hx : Pos A x) :
    e x = x := by
  obtain ⟨a, -, rfl⟩ := hx
  rw [map_sum]
  exact Finset.sum_congr rfl fun v hv => by rw [map_smul, h v hv]

theorem sum_mem_cone {Ω : Set E} (hΩ : OpenCone Ω) {A : Finset E} {x : E}
    (hA : ∀ v ∈ A, v ∈ Ω) (hne : A.Nonempty) (hx : Pos A x) : x ∈ Ω := by
  obtain ⟨-, hconv, -, -, hs, -⟩ := hΩ
  obtain ⟨a, ha, rfl⟩ := hx
  have hadd : ∀ p ∈ Ω, ∀ q ∈ Ω, p + q ∈ Ω := by
    intro p hp q hq
    have h := hs _ (hconv hp hq (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) 2
      (by norm_num)
    simpa [smul_add, smul_smul] using h
  refine Finset.sum_induction_nonempty _ (fun p => p ∈ Ω) (fun p q hp hq => hadd p hp q hq) hne ?_
  exact fun v hv => hs v (hA v hv) _ (ha v hv)

structure SetFan (Ω : Set E) (𝒜 : Set (Finset E)) : Prop where
  ne : ∀ A ∈ 𝒜, A.Nonempty
  sub : ∀ A ∈ 𝒜, ∀ v ∈ A, v ∈ Ω
  li : ∀ A ∈ 𝒜, ∀ w : E → ℝ, ∑ v ∈ A, w v • v = 0 → ∀ v ∈ A, w v = 0
  down : ∀ A ∈ 𝒜, ∀ C ⊆ A, C.Nonempty → C ∈ 𝒜
  cover : ∀ x ∈ Ω, ∃! A, A ∈ 𝒜 ∧ Pos A x
  locfin : ∀ x ∈ Ω, ∃ N ∈ nhds x, {A | A ∈ 𝒜 ∧ ∃ y ∈ N, MemClosedCone A y}.Finite

theorem SetFan.pos_mem {Ω : Set E} {𝒜 : Set (Finset E)} (h : SetFan Ω 𝒜) (hΩ : OpenCone Ω)
    {A : Finset E} (hA : A ∈ 𝒜) {x : E} (hx : Pos A x) : x ∈ Ω :=
  sum_mem_cone hΩ (h.sub A hA) (h.ne A hA) hx

theorem SetFan.pos_ne {Ω : Set E} {𝒜 : Set (Finset E)} (h : SetFan Ω 𝒜) (hΩ : OpenCone Ω)
    {A : Finset E} (hA : A ∈ 𝒜) {x : E} (hx : Pos A x) : x ≠ 0 :=
  fun e => hΩ.2.2.2.1 (e ▸ h.pos_mem hΩ hA hx)

theorem SetFan.uniq {Ω : Set E} {𝒜 : Set (Finset E)} (h : SetFan Ω 𝒜) (hΩ : OpenCone Ω)
    {A B : Finset E} (hA : A ∈ 𝒜) (hB : B ∈ 𝒜) {x : E} (hxA : Pos A x) (hxB : Pos B x) : A = B :=
  (h.cover x (h.pos_mem hΩ hA hxA)).unique ⟨hA, hxA⟩ ⟨hB, hxB⟩

theorem SetFan.support {Ω : Set E} {𝒜 : Set (Finset E)} (h : SetFan Ω 𝒜) {A A' : Finset E}
    (hA : A ∈ 𝒜) (hs : A' ⊆ A) {x : E} (hx : MemClosedCone A' x) (hx0 : x ≠ 0) :
    ∃ C ∈ 𝒜, C ⊆ A' ∧ Pos C x := by
  obtain ⟨C, hC, hp⟩ := hx.support
  refine ⟨C, h.down A hA C (hC.trans hs) ?_, hC, hp⟩
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  obtain ⟨w, -, hw⟩ := hp
  subst hne
  exact hx0 (by simpa using hw.symm)

theorem SetFan.not_mem_span {Ω : Set E} {𝒜 : Set (Finset E)} (h : SetFan Ω 𝒜) {A C : Finset E}
    (hA : A ∈ 𝒜) (hC : C ⊂ A) {x : E} (hx : Pos A x) : x ∉ Submodule.span ℝ (↑C : Set E) := by
  intro hs
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hs
  obtain ⟨a, ha, hax⟩ := hx
  obtain ⟨v, hv, hvC⟩ := Finset.exists_of_ssubset hC
  have hzero := h.li A hA (fun u => a u - if u ∈ C then f u else 0) ?_ v hv
  · simp [hvC] at hzero
    linarith [ha v hv]
  · simp only [sub_smul, Finset.sum_sub_distrib, hax, ite_smul, zero_smul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hC.subset, hf,
      sub_self]

theorem sum_toFinset (g : List E) (hg : g.Nodup) (w : E → ℝ) :
    ∑ v ∈ g.toFinset, w v • v = ∑ i, w (g.get i) • g.get i := by
  have : g.toFinset = Finset.univ.image g.get := by
    ext v
    simp [List.mem_iff_get]
  rw [this, Finset.sum_image (fun i _ j _ h => List.nodup_iff_injective_get.1 hg h)]

theorem openConeOf_iff (g : List E) (hg : g.Nodup) (x : E) :
    x ∈ openConeOf g ↔ Pos g.toFinset x := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hext := (List.nodup_iff_injective_get.1 hg).extend_apply w 0
    refine ⟨Function.extend g.get w 0, fun v hv => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 (List.mem_toFinset.1 hv)
      rw [hext]
      exact hw i
    · rw [sum_toFinset g hg]
      exact Finset.sum_congr rfl fun i _ => by rw [hext]
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun i => a (g.get i), fun i => ha _ (List.mem_toFinset.2 (List.get_mem g i)),
      sum_toFinset g hg a⟩

theorem coneOf_iff (g : List E) (hg : g.Nodup) (x : E) :
    x ∈ coneOf g ↔ MemClosedCone g.toFinset x := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hext := (List.nodup_iff_injective_get.1 hg).extend_apply w 0
    refine ⟨Function.extend g.get w 0, fun v hv => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 (List.mem_toFinset.1 hv)
      rw [hext]
      exact hw i
    · rw [sum_toFinset g hg]
      exact Finset.sum_congr rfl fun i _ => by rw [hext]
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun i => a (g.get i), fun i => ha _ (List.mem_toFinset.2 (List.get_mem g i)),
      sum_toFinset g hg a⟩

theorem nodup_of_gens {Ω : Set E} {F : Set (List E)} (h : IsSimplicialFan Ω F) {g : List E} (hg : g ∈ F) :
    g.Nodup :=
  List.nodup_iff_injective_get.2 (h.gens g hg).2.1.injective

theorem setFan_of {Ω : Set E} {F : Set (List E)} (h : IsSimplicialFan Ω F) :
    SetFan Ω (List.toFinset '' F) := by
  have hne : ∀ A ∈ List.toFinset '' F, A.Nonempty := by
    rintro A ⟨g, hg, rfl⟩
    exact List.toFinset_nonempty_iff g |>.2 (h.gens g hg).1
  refine ⟨hne, ?_, ?_, ?_, ?_, ?_⟩
  · rintro A ⟨g, hg, rfl⟩ v hv
    exact (h.gens g hg).2.2 v (List.mem_toFinset.1 hv)
  · rintro A ⟨g, hg, rfl⟩ w hw v hv
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 (List.mem_toFinset.1 hv)
    rw [sum_toFinset g (nodup_of_gens h hg)] at hw
    exact Fintype.linearIndependent_iff.1 (h.gens g hg).2.1 (fun i => w (g.get i)) hw i
  · have er : ∀ A ∈ List.toFinset '' F, ∀ v ∈ A, (A.erase v).Nonempty →
        A.erase v ∈ List.toFinset '' F := by
      rintro A ⟨g, hg, rfl⟩ v hv hne'
      have hnd := nodup_of_gens h hg
      have hv' := List.mem_toFinset.1 hv
      have h2 : 2 ≤ g.length := by
        have := hne'.card_pos
        rw [Finset.card_erase_of_mem hv, List.toFinset_card_of_nodup hnd] at this
        omega
      refine ⟨g.eraseIdx (g.idxOf v), h.face g hg h2 _ (List.idxOf_lt_length_of_mem hv'), ?_⟩
      rw [← List.erase_eq_eraseIdx_of_idxOf rfl]
      ext u
      simp [hnd.mem_erase_iff]
    intro A hA
    induction A using Finset.strongInduction with
    | _ A ih =>
      intro C hC hCne
      rcases eq_or_ne C A with rfl | hne'
      · exact hA
      · obtain ⟨v, hv, hvC⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hC hne')
        have hsub : C ⊆ A.erase v := fun u hu => Finset.mem_erase.2 ⟨fun e => hvC (e ▸ hu), hC hu⟩
        exact ih _ (Finset.erase_ssubset hv) (er A hA v hv (hCne.mono hsub)) C hsub hCne
  · intro x hx
    obtain ⟨g, ⟨hg, hxg⟩, hu⟩ := h.cover x hx
    refine ⟨g.toFinset, ⟨⟨g, hg, rfl⟩, (openConeOf_iff g (nodup_of_gens h hg) x).1 hxg⟩, ?_⟩
    rintro A ⟨⟨g', hg', rfl⟩, hp⟩
    rw [hu g' ⟨hg', (openConeOf_iff g' (nodup_of_gens h hg') x).2 hp⟩]
  · intro x hx
    obtain ⟨N, hN, hf⟩ := h.locfin x hx
    refine ⟨N, hN, (hf.image List.toFinset).subset ?_⟩
    rintro A ⟨⟨g, hg, rfl⟩, y, hy, hc⟩
    exact ⟨g, ⟨hg, y, (coneOf_iff g (nodup_of_gens h hg) y).2 hc, hy⟩, rfl⟩

theorem inv_image {G : Type} [Group G] {act : G →* (E ≃L[ℝ] E)} {F : Set (List E)}
    (h : Inv act F) (γ : G) : ∀ A ∈ List.toFinset '' F, A.image (act γ) ∈ List.toFinset '' F := by
  rintro A ⟨g, hg, rfl⟩
  obtain ⟨g', hg', hp⟩ := h.1 γ g hg
  refine ⟨g', hg', ?_⟩
  rw [List.toFinset_eq_of_perm _ _ hp]
  ext v
  simp

theorem inv_regular {G : Type} [Group G] {act : G →* (E ≃L[ℝ] E)} {Ω : Set E} {F : Set (List E)}
    (hF : IsSimplicialFan Ω F) (h : Inv act F) (γ : G) :
    ∀ A ∈ List.toFinset '' F, A.image (act γ) = A → ∀ v ∈ A, act γ v = v := by
  rintro A ⟨g, hg, rfl⟩ hA v hv
  have hnd := nodup_of_gens hF hg
  refine h.2 γ g hg ?_ v (List.mem_toFinset.1 hv)
  refine List.perm_of_nodup_nodup_toFinset_eq (hnd.map (act γ).injective) hnd ?_
  conv_rhs => rw [← hA]
  ext u
  simp

end ArtinGaloisProofs.FanCommonRefinement
