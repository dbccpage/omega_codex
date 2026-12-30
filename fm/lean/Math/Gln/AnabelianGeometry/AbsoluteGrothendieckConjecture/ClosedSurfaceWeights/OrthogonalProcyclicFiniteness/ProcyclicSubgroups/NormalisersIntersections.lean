import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.DescentKey

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.SenOperatorClosedSurface.FrattiniAutomorphisms
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem mem_closure_of_mk_mem_zpowers (N : Subgroup F) [N.Normal] {x y : F}
    (h : QuotientGroup.mk' N y ∈ Subgroup.zpowers (QuotientGroup.mk' N x)) :
    y ∈ Subgroup.closure ({x} ∪ (N : Set F)) := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h
  have hn : (x ^ k)⁻¹ * y ∈ N := QuotientGroup.eq.1 (by simpa using hk)
  have : y = x ^ k * ((x ^ k)⁻¹ * y) := by group
  rw [this]
  have hx : x ∈ Subgroup.closure ({x} ∪ (N : Set F)) := Subgroup.subset_closure (Or.inl rfl)
  have hn' : (x ^ k)⁻¹ * y ∈ Subgroup.closure ({x} ∪ (N : Set F)) :=
    Subgroup.subset_closure (Or.inr hn)
  exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hx k) hn'

theorem relIndex_ne_zero_of_open_normal (hP : ProP p F) (N : Subgroup F) (hNo : IsOpen (N : Set F))
    (hNn : N.Normal) {V : Subgroup F} (hNV : N ≤ V) : N.relIndex V ≠ 0 := by
  have : Finite (F ⧸ N) := (finite_and_isPGroup_quotient p hP N hNo hNn).1
  have h1 : N.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  intro h0
  have hd := Subgroup.relIndex_dvd_index_of_le (H := N) (K := V) hNV
  rw [h0] at hd
  exact h1 (Nat.eq_zero_of_zero_dvd hd)

theorem mem_closure_of_hom_ne_one {g0 : ℕ} {a b : Fin g0 → (⊤ : Subgroup F)} (hP : ProP p F)
    (hS : SurfSys p ⊤ g0 a b) (N : Subgroup F) (hNo : IsOpen (N : Set F)) [hNn : N.Normal]
    {x g : F} (hH : ConjFixesPrimitiveElementOnHoms p x g) :
    ∀ (m : ℕ) (V : Subgroup F), N.relIndex V ≤ m → IsOpen (V : Set F) → N ≤ V → g ∈ V →
      ∀ hx : x ∈ V, ∀ χ : V.map (QuotientGroup.mk' N) →* Multiplicative (ZMod (p ^ 1)),
      χ ((QuotientGroup.mk' N).subgroupMap V ⟨x, hx⟩) ≠ 1 →
      g ∈ Subgroup.closure ({x} ∪ (N : Set F)) := by
  obtain ⟨hFin, hpQ⟩ := finite_and_isPGroup_quotient p hP N hNo hNn
  intro m
  induction m with
  | zero =>
    intro V hm hVo hNV hg hx χ hχ
    exfalso
    have := relIndex_ne_zero_of_open_normal p hP N hNo hNn hNV
    omega
  | succ m ih =>
    intro V hm hVo hNV hg hx χ hχ
    have hAbFr := ab_and_fr_of_isOpen p hP hS V hVo
    have hxN : x ∉ NN p 1 V := fun h => hχ (hom_subgroupMap_eq_one_of_mem_level_one p N hNo hAbFr.1 h χ)
    have hgW := hAbFr.2 1 x hx hxN g hg (hH V hVo hx hg hxN)
    set V'' := Subgroup.closure ({x} ∪ (NN p 1 V ∪ (N : Set F))) with hV''
    have hNV'' : N ≤ V'' := fun n hn => Subgroup.subset_closure (Or.inr (Or.inr hn))
    have hV''V : V'' ≤ V := by
      rw [Subgroup.closure_le]
      rintro y (hy | hy | hy)
      · rw [Set.mem_singleton_iff] at hy; rw [hy]; exact hx
      · exact hy.1
      · exact hNV hy
    have hgV'' : g ∈ V'' := Subgroup.closure_mono (by
      rintro y (hy | hy)
      · exact Or.inl hy
      · exact Or.inr (Or.inl hy)) hgW
    have hxV'' : x ∈ V'' := Subgroup.subset_closure (Or.inl rfl)
    by_cases hle : V ≤ V''
    · have hmain := le_zpowers_of_killed_by_zmod_homs p hpQ (V.map (QuotientGroup.mk' N)) (QuotientGroup.mk' N x)
        ⟨x, hx, rfl⟩ ((QuotientGroup.mk' N) '' (NN p 1 V ∪ (N : Set F))) ?_ ?_ ?_
      · exact mem_closure_of_mk_mem_zpowers N (hmain ⟨g, hg, rfl⟩)
      · rintro q ⟨v, hv, rfl⟩
        rcases hv with hv | hv
        · exact ⟨v, hv.1, rfl⟩
        · exact ⟨v, hNV hv, rfl⟩
      · calc V.map (QuotientGroup.mk' N) ≤ V''.map (QuotientGroup.mk' N) := Subgroup.map_mono hle
          _ = _ := by rw [hV'', MonoidHom.map_closure, Set.image_union, Set.image_singleton]
      · rintro q hq ⟨v, hv, rfl⟩ χ'
        rcases hv with hv | hv
        · exact hom_subgroupMap_eq_one_of_mem_level_one p N hNo hAbFr.1 hv χ'
        · have h1 : (⟨QuotientGroup.mk' N v, hq⟩ : V.map (QuotientGroup.mk' N)) = 1 := by
            ext; simp [(QuotientGroup.eq_one_iff v).2 hv]
          rw [h1, map_one]
    · have hne := relIndex_ne_zero_of_open_normal p hP N hNo hNn hNV
      have hmul := Subgroup.relIndex_mul_relIndex N V'' V hNV'' hV''V
      have h2 : V''.relIndex V ≠ 1 := fun h => hle (Subgroup.relIndex_eq_one.1 h)
      have hlt : N.relIndex V'' < N.relIndex V := by
        have ha : 0 < N.relIndex V'' := by
          rcases Nat.eq_zero_or_pos (N.relIndex V'') with h | h
          · rw [h, zero_mul] at hmul; exact absurd hmul.symm hne
          · exact h
        have hr : 2 ≤ V''.relIndex V := by
          rcases Nat.eq_zero_or_pos (V''.relIndex V) with h | h
          · rw [h, mul_zero] at hmul; exact absurd hmul.symm hne
          · omega
        nlinarith
      exact ih V'' (by omega) (Subgroup.isOpen_mono hNV'' hNo) hNV'' hgV'' hxV''
        (χ.comp (Subgroup.inclusion (Subgroup.map_mono hV''V))) (by
          intro h; apply hχ; exact h)

theorem mem_closure_union_or_mem_closure_union {g0 : ℕ} {a b : Fin g0 → (⊤ : Subgroup F)} (hP : ProP p F)
    (hS : SurfSys p ⊤ g0 a b) (N : Subgroup F) (hNo : IsOpen (N : Set F)) [hNn : N.Normal]
    {x g : F} (hH : ConjFixesPrimitiveElementOnHoms p x g) :
    g ∈ Subgroup.closure ({x} ∪ (N : Set F)) ∨ x ∈ Subgroup.closure ({g} ∪ (N : Set F)) := by
  classical
  obtain ⟨hFin, hpQ⟩ := finite_and_isPGroup_quotient p hP N hNo hNn
  set V := Subgroup.closure ({x} ∪ ({g} ∪ (N : Set F))) with hVdef
  have hNV : N ≤ V := fun n hn => Subgroup.subset_closure (Or.inr (Or.inr hn))
  have hxV : x ∈ V := Subgroup.subset_closure (Or.inl rfl)
  have hgV : g ∈ V := Subgroup.subset_closure (Or.inr (Or.inl rfl))
  by_cases h : ∃ χ : V.map (QuotientGroup.mk' N) →* Multiplicative (ZMod (p ^ 1)),
      χ ((QuotientGroup.mk' N).subgroupMap V ⟨x, hxV⟩) ≠ 1
  · obtain ⟨χ, hχ⟩ := h
    exact Or.inl (mem_closure_of_hom_ne_one p hP hS N hNo hH _ V le_rfl (Subgroup.isOpen_mono hNV hNo) hNV hgV
      hxV χ hχ)
  · simp only [not_exists, not_not] at h
    right
    have hmain := le_zpowers_of_killed_by_zmod_homs p hpQ (V.map (QuotientGroup.mk' N)) (QuotientGroup.mk' N g)
      ⟨g, hgV, rfl⟩ ((QuotientGroup.mk' N) '' ({x} ∪ (N : Set F))) ?_ ?_ ?_
    · exact mem_closure_of_mk_mem_zpowers N (hmain ⟨x, hxV, rfl⟩)
    · rintro q ⟨v, hv, rfl⟩
      rcases hv with hv | hv
      · rw [Set.mem_singleton_iff] at hv; rw [hv]; exact ⟨x, hxV, rfl⟩
      · exact ⟨v, hNV hv, rfl⟩
    · rw [hVdef, MonoidHom.map_closure]
      apply Subgroup.closure_mono
      rintro q ⟨v, hv, rfl⟩
      rcases hv with hv | hv | hv
      · exact Or.inr ⟨v, Or.inl hv, rfl⟩
      · rw [Set.mem_singleton_iff] at hv; rw [hv]; exact Or.inl rfl
      · exact Or.inr ⟨v, Or.inr hv, rfl⟩
    · rintro q hq ⟨v, hv, rfl⟩ χ'
      rcases hv with hv | hv
      · rw [Set.mem_singleton_iff] at hv
        have e : (⟨QuotientGroup.mk' N v, hq⟩ : V.map (QuotientGroup.mk' N)) =
            (QuotientGroup.mk' N).subgroupMap V ⟨x, hxV⟩ := by
          ext; simp [hv]
        rw [e]; exact h χ'
      · have h1 : (⟨QuotientGroup.mk' N v, hq⟩ : V.map (QuotientGroup.mk' N)) = 1 := by
          ext; simp [(QuotientGroup.eq_one_iff v).2 hv]
        rw [h1, map_one]

theorem comm_of_conjFixesPrimitiveHoms {g0 : ℕ} {a b : Fin g0 → (⊤ : Subgroup F)} (hP : ProP p F)
    (hS : SurfSys p ⊤ g0 a b) {x g : F} (hH : ConjFixesPrimitiveElementOnHoms p x g) : g * x = x * g := by
  have h1 : g * x * g⁻¹ * x⁻¹ = 1 := eq_one_of_mem_open_normal (fun N hNo hNn => by
    have := hNn
    rcases mem_closure_union_or_mem_closure_union p hP hS N hNo hH with h | h
    · exact commutator_mem_of_mem_closure N h
    · have h2 := N.inv_mem (commutator_mem_of_mem_closure N h)
      have e : (x * g * x⁻¹ * g⁻¹)⁻¹ = g * x * g⁻¹ * x⁻¹ := by group
      rwa [e] at h2)
  calc g * x = g * x * g⁻¹ * x⁻¹ * (x * g) := by group
    _ = x * g := by rw [h1, one_mul]

theorem mem_cyc_or_mem_cyc_of_comm {g0 : ℕ} {a b : Fin g0 → (⊤ : Subgroup F)} (hP : ProP p F)
    (hS : SurfSys p ⊤ g0 a b) {x y : F} (hxy : x * y = y * x) : x ∈ Cyc y ∨ y ∈ Cyc x := by
  by_contra hc
  obtain ⟨h1, h2⟩ := not_or.1 hc
  obtain ⟨N1, hN1o, hN1n, hx1⟩ := exists_open_normal_not_mem_closure h1
  obtain ⟨N2, hN2o, hN2n, hy2⟩ := exists_open_normal_not_mem_closure h2
  have := hN1n
  have := hN2n
  have hH : ConjFixesPrimitiveElementOnHoms p x y := by
    intro V _ _ _ _ lam _
    have e : y * x * y⁻¹ = x := by rw [← hxy]; group
    rw [e]
  rcases mem_closure_union_or_mem_closure_union p hP hS (N1 ⊓ N2) (hN1o.inter hN2o) hH with h | h
  · exact hy2 (Subgroup.closure_mono (Set.union_subset_union_right _ (fun n hn => hn.2)) h)
  · exact hx1 (Subgroup.closure_mono (Set.union_subset_union_right _ (fun n hn => hn.1)) h)

theorem mem_cyc_of_cyc_conj_le {g0 : ℕ} {a b : Fin g0 → (⊤ : Subgroup F)} (hP : ProP p F)
    (hS : SurfSys p ⊤ g0 a b) {c t : F} (hc : MaxCyc c) (ht : Cyc (t * c * t⁻¹) ≤ Cyc c) :
    t ∈ Cyc c := by
  have h1 : t * c * t⁻¹ ∈ Cyc c := cyc_le_cyc_iff_mem₂.1 ht
  have h2 := comm_of_conjFixesPrimitiveHoms p hP hS (conjFixesPrimitiveHoms_of_conj_mem_cyc p hP hS h1)
  rcases mem_cyc_or_mem_cyc_of_comm p hP hS h2 with h | h
  · exact h
  · exact hc.2 t (cyc_le_cyc_iff_mem₂.2 h) (mem_cyc_self₃ t)

theorem cyc_eq_of_maxCyc_of_mem₂ {g0 : ℕ} {a b : Fin g0 → (⊤ : Subgroup F)} (hP : ProP p F)
    (hS : SurfSys p ⊤ g0 a b) {c d z : F} (hc : MaxCyc c) (hd : MaxCyc d) (hz : z ≠ 1)
    (hzc : z ∈ Cyc c) (hzd : z ∈ Cyc d) : Cyc c = Cyc d := by
  have h1 := comm_of_conjFixesPrimitiveHoms p hP hS (conjFixesPrimitiveHoms_of_common_power p hP hS hz hzc hzd)
  rcases mem_cyc_or_mem_cyc_of_comm p hP hS h1 with h | h
  · have hle := cyc_le_cyc_iff_mem₂.2 h
    exact le_antisymm (hd.2 c hle) hle
  · have hle := cyc_le_cyc_iff_mem₂.2 h
    exact le_antisymm hle (hc.2 d hle)

end

theorem commutingMemProcyclic_holds : commutingMemProcyclic p := by
  intro F _ _ _ _ _ _ g a b hP hS x y hxy
  rcases mem_cyc_or_mem_cyc_of_comm p hP hS hxy with h | h
  · exact ⟨y, h, mem_cyc_self₃ y⟩
  · exact ⟨x, mem_cyc_self₃ x, h⟩

theorem maximalProcyclicSelfNormalizing_holds : maximalProcyclicSelfNormalizing p := by
  intro F _ _ _ _ _ _ g a b hP hS c t hc ht
  exact mem_cyc_of_cyc_conj_le p hP hS hc ht

theorem maximalProcyclicConjOfMeet_holds : maximalProcyclicConjOfMeet p := by
  intro F _ _ _ _ _ _ g a b hP hS c c' t z hc hc' hz hzc hzd
  exact cyc_eq_of_maxCyc_of_mem₂ p hP hS hc (maxCyc_conj₂ t hc') hz hzc hzd

theorem maximalProcyclicMalnormal_holds : maximalProcyclicMalnormal p := by
  intro F _ _ _ _ _ _ g a b hP hS c t hc ht
  rw [eq_bot_iff]
  intro z hz
  rw [Subgroup.mem_bot]
  by_contra hz1
  have heq := cyc_eq_of_maxCyc_of_mem₂ p hP hS hc (maxCyc_conj₂ t hc) hz1 hz.1 hz.2
  exact ht (mem_cyc_of_cyc_conj_le p hP hS hc (le_of_eq heq.symm))

theorem nonConjProcyclicMeetTrivial_holds : NonConjMaximalProcyclicMeetTrivial p := by
  intro F _ _ _ _ _ _ g a b hP hS c c' hc hc' hnc t
  rw [eq_bot_iff]
  intro z hz
  rw [Subgroup.mem_bot]
  by_contra hz1
  have heq := cyc_eq_of_maxCyc_of_mem₂ p hP hS hc (maxCyc_conj₂ t hc') hz1 hz.1 hz.2
  apply hnc
  have e : t⁻¹ * (t * c' * t⁻¹) * t⁻¹⁻¹ = c' := by group
  refine ⟨t⁻¹, le_antisymm ?_ ?_⟩
  · apply cyc_le_cyc_iff_mem₂.2
    have h1 : t * c' * t⁻¹ ∈ Cyc c := by rw [heq]; exact mem_cyc_self₃ _
    have h2 := conj_mem_cyc_conj₄ t⁻¹ h1
    rwa [e] at h2
  · apply cyc_le_cyc_iff_mem₂.2
    have h1 : c ∈ Cyc (t * c' * t⁻¹) := by rw [← heq]; exact mem_cyc_self₃ _
    have h2 := conj_mem_cyc_conj₄ t⁻¹ h1
    rwa [e] at h2

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic
