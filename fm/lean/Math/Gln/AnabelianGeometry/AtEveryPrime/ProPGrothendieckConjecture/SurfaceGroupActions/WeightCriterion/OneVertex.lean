import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.OneVertex
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup


noncomputable section

namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise

private theorem valuation_comap_isEquiv_comap_valuation {K K' : Type} [Field K] [Field K'] (f : K →+* K') (A : ValuationSubring K') :
    (A.comap f).valuation.IsEquiv (A.valuation.comap f) :=
  Valuation.isEquiv_iff_val_le_one.2 fun {x} => by
    rw [ValuationSubring.valuation_le_one_iff, Valuation.comap_apply, ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap]
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}

private theorem mem_fixing_iff_forall_apply_eq {S : Set X.Ω} {s : X.Au} : s ∈ X.PointwiseFixingSubgroup S ↔ ∀ z ∈ S, s z = z := _root_.mem_fixingSubgroup_iff _

private theorem smul_eq_self_iff_forall_mem_iff {V : X.ValuationRings} {s : X.Au} : s • V = V ↔ ∀ z, z ∈ V ↔ s z ∈ V := by
  refine ⟨fun h z => ?_, fun h => ?_⟩
  · conv_rhs => rw [← h]
    exact (ValuationSubring.smul_mem_pointwise_smul_iff (g := s)).symm
  · ext z
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, h]
    simp

private theorem isVertexCurve_of_uniformizer_atEveryPrime (ev : PlaceValuesAndConjugacyAtEveryPrime) (kt : CurveGroupComparisonAtEveryPrime) (hp : 2 ≤ p) {D J : Type} [Group D] [TopologicalSpace D] {L : IntermediateField (Qb p) X.Ω} {g : ℕ}
    (hg : IsFunctionFieldOfGenus (Qb p) L g) {t : X.Ω} (ht : Transcendental (Qb p) t) (htL : t ∈ L) {π : (X.Ω ≃ₐ[L] X.Ω) →* D} {b : J → Place (Qb p) L} {P : J → X.ValuationRings}
    {w : J → D} (cw : IsMarkedCurve₂ X L π b P w) (htP : ∀ c, t ∈ P c) :
    ∃ (π' : X.Au → D) (e : J → ℕ), (∀ γ s, (∀ z, s z = γ z) → π' s = π γ) ∧ ∀ B : Set (Qb p), (∀ c, X.ev (P c) t ∈ B) →
      (∀ (V : X.ValuationRings) (β : Place (Qb p) L), V.comap (algebraMap L _) = β.1 → ∀ a ∉ B, V.valuation (t - X.c a) < 1 → IsUniformiserIn X L V (t - X.c a)) → IsVertexCurve X L t B π' g P e w := by
  classical
  obtain ⟨-, ψ, hψ, hop, hV⟩ := kt p X hp L g hg
  obtain ⟨binj, ⟨S, hS, hc, hs, hk⟩, hP⟩ := cw
  have hlt : ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → t ∈ V → V.valuation (t - X.c (X.ev V t)) < 1 := fun V h h' => by
    obtain ⟨⟨e, he⟩, -⟩ := (ev p X hp).1 V h
    have := he ⟨t, h'⟩
    exact this.1 ▸ this.2
  have hPl : ∀ c, IsPlaceTrivialOnConstants ℚ_[p] (P c) := fun c => (hV _).1.2 ⟨_, (hP c).1⟩
  have he := fun c => ((hV (P c)).2 _ (hP c).1).2.2.2.2.1 (t - X.c (X.ev (P c) t)) (L.sub_mem htL (L.algebraMap_mem _))
    (fun h => ht (by rw [sub_eq_zero.1 h]; exact isAlgebraic_algebraMap _))
    ((ValuationSubring.valuation_le_one_iff _ _).1 (hlt _ (hPl c) (htP c)).le)
  choose e he using he
  let π' : X.Au → D := fun s => if h : s ∈ X.PointwiseFixingSubgroup L then π (ψ.symm ⟨s, h⟩) else 1
  have h1 : ∀ s : X.PointwiseFixingSubgroup L, π' s = π (ψ.symm s) := fun s => dif_pos s.2
  have h2 : ∀ γ, π' (ψ γ) = π γ := fun γ => by rw [h1, ψ.symm_apply_apply]
  refine ⟨π', e, fun γ s h => ?_, fun B hB hU => ⟨⟨htL, hg⟩, fun s hs s' hs' => ?_, fun N => ?_, fun d => ?_, fun V hv s hs h => ?_,
    fun s => ?_, fun c c' s hs h => ?_, fun c => ⟨⟨hPl c, htP c, hB c⟩, he c, fun s hs => ?_⟩⟩⟩
  · rw [← h2]
    congr 1
    exact AlgEquiv.ext fun z => (h z).trans (hψ γ z).symm
  · rw [h1 ⟨s, hs⟩, h1 ⟨s', hs'⟩, ← map_mul, ← map_mul]
    exact h1 (⟨s, hs⟩ * ⟨s', hs'⟩)
  · obtain ⟨T, hT, h⟩ := (hop ((N.toSubgroup.comap π).comap ψ.symm.toMonoidHom)).1 (by
      convert N.isOpen.preimage hc using 1
      ext γ
      simp)
    refine ⟨T, hT, fun s hs => ?_⟩
    have hL : s ∈ X.PointwiseFixingSubgroup L := mem_fixing_iff_forall_apply_eq.2 fun z hz => mem_fixing_iff_forall_apply_eq.1 hs z (.inr hz)
    rw [h1 ⟨s, hL⟩]
    exact h (x := ⟨s, hL⟩) (mem_fixing_iff_forall_apply_eq.2 fun z hz => mem_fixing_iff_forall_apply_eq.1 hs z (.inl hz))
  · obtain ⟨γ, rfl⟩ := hs d
    exact ⟨_, (ψ γ).2, h2 γ⟩
  · obtain ⟨β, hβ⟩ := (hV V).1.1 hv.1
    refine ((hV V).2 β hβ).2.2.2.2.2 _ (hU V β hβ _ hv.2.2 (hlt V hv.1 hv.2.1)) s (mem_fixing_iff_forall_apply_eq.2 ?_) h
    rintro z (rfl | hz)
    · rw [map_sub, mem_fixing_iff_forall_apply_eq.1 hs t (.inl rfl), mem_fixing_iff_forall_apply_eq.1 hs _ (.inr ⟨_, rfl⟩)]
    · exact mem_fixing_iff_forall_apply_eq.1 hs z (.inr hz)
  · obtain ⟨γ, rfl⟩ := ψ.surjective s
    have key : ∀ N : Subgroup (X.PointwiseFixingSubgroup L), (∀ (V : Place (Qb p) L) O δ, V ∉ S → CurveSurfaceGroup.Ine V O δ → δ ∈ N.comap ψ.toMonoidHom) ↔
        ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → (∀ b, ∀ s ∈ X.PointwiseFixingSubgroup L, s • P b ≠ V) → ∀ s : X.PointwiseFixingSubgroup L, s.1 • V = V → s ∈ N := fun N => by
      refine ⟨fun h V hv hn s hs => ?_, fun h β O δ hβ hI => ?_⟩
      · obtain ⟨β, hβ⟩ := (hV V).1.1 hv
        obtain ⟨δ, rfl⟩ := ψ.surjective s
        refine h β V δ (fun hb => ?_) ⟨hβ, fun z => by rw [← hψ]; exact smul_eq_self_iff_forall_mem_iff.1 hs z⟩
        obtain ⟨c, rfl⟩ := (hS _).1 hb
        obtain ⟨s, hs, h⟩ := (((hV (P c)).2 _ (hP c).1).2.2.2.1 V).1 hβ
        exact hn c s hs h
      · refine h O ((hV O).1.2 ⟨β, hI.1⟩) (fun c s hs h => hβ ((hS _).2 ⟨c, Subtype.ext ?_⟩)) (ψ δ)
          (smul_eq_self_iff_forall_mem_iff.2 fun z => by rw [hψ]; exact hI.2 z)
        exact ((((hV (P c)).2 _ (hP c).1).2.2.2.1 O).2 ⟨s, hs, h⟩).symm.trans hI.1
    rw [h2, hk]
    refine ⟨fun h N n o i u => h (N.comap ψ.toMonoidHom) (n.comap _) ((hop N).2 o) ?_ ((key N).2 u), fun h N n o i u => ?_⟩
    · rwa [Subgroup.index_comap_of_surjective _ ψ.surjective]
    · have hN : (N.comap ψ.symm.toMonoidHom).comap ψ.toMonoidHom = N := by
        ext x
        simp
      have := h (N.comap ψ.symm.toMonoidHom) (n.comap _) ((hop _).1 (by rw [← hN] at o; exact o))
        (by rwa [Subgroup.index_comap_of_surjective _ ψ.symm.surjective]) ((key _).1 (by rwa [hN]))
      rw [← hN]
      exact this
  · exact binj (Subtype.ext (((((hV (P c)).2 _ (hP c).1).2.2.2.1 _).2 ⟨s, hs, h⟩).symm.trans (hP c').1))
  · obtain ⟨γ, h⟩ := ψ.surjective ⟨s, hs.1⟩
    obtain rfl : (ψ γ).1 = s := congrArg Subtype.val h
    rw [h2]
    exact (hP c).2 γ ((((hV (P c)).2 _ (hP c).1).2.2.1 γ).1 hs)

theorem vertexCurveExists_of_smallDegreeCoordinate_atEveryPrime : PlaceValuesAndConjugacyAtEveryPrime → SmallDegreeCoordinate → CurveGroupComparisonAtEveryPrime → ProPGrothendieck.SurfaceActionWeightCriterion.M1 → M2 → VertexCurveExistsAtEveryPrime := by
  intro ev dg kt m1 m2 p _ X D E J _ _ _ _ _ _ _ _ _ _ _ C ι pr y u g hy ho hC hp t ht
  classical
  have hg : IsFunctionFieldOfGenus (Qb p) C.M g := ⟨_, inferInstance, inferInstance, hC.1⟩
  obtain ⟨t₀, B₀, ht₀, hd, hB, hS, hu⟩ := dg (Qb p) C.M g (Set.range C.b) hg (Set.finite_range _)
  obtain ⟨L, μ, Θ, π, b, P, tp, rfl, hb, cw⟩ := m1 p X D E J C ι pr y u g hy ho hC t₀ t ht₀ ht
  have hg' : IsFunctionFieldOfGenus (Qb p) L g := genus_transport_of_ringEquiv (fun c => ⟨c, rfl⟩) μ.toRingEquiv (fun c => μ.commutes c) hg
  obtain ⟨π', e, h1, h2⟩ := isVertexCurve_of_uniformizer_atEveryPrime ev kt hp hg' ht (μ t₀).2 cw fun c => by
    have := (hb c t₀).2 (hS _ ⟨c, rfl⟩)
    rw [← (cw.2.2 c).1] at this
    exact this
  let _ := Fintype.ofFinite J
  let f : C.M →ₐ[Qb p] X.Ω := L.val.comp μ.toAlgHom
  refine ⟨L, π', P, e, B₀ ∪ Finset.univ.image fun c => X.ev (P c) (μ t₀), ?_, ?_, m2 p X D E J C ι pr y u g hy ho hC L μ Θ π π' tp h1,
    fun B hB' => h2 B (fun c => hB' (by simp)) fun V β hβ a ha hv => ?_⟩
  · refine (Finset.card_union_le _ _).trans (add_le_add hB (Finset.card_image_le.trans ?_))
    simp
  · have e1 : (⊤ : IntermediateField (Qb p) C.M).map f = L := by
      ext z
      exact ⟨by rintro ⟨x, -, rfl⟩; exact (μ x).2, fun hz => ⟨μ.symm ⟨z, hz⟩, trivial, by simp [f]⟩⟩
    have e2 : (Qb p)⟮t₀⟯.map f = (Qb p)⟮(μ t₀ : X.Ω)⟯ := by
      rw [adjoin_map, Set.image_singleton]
      rfl
    have := relfinrank_map_map (Qb p)⟮t₀⟯ ⊤ f
    rw [e1, e2, relfinrank_top_right] at this
    exact this.le.trans hd
  · have hm : ∀ z, z ∈ V.comap f.toRingHom ↔ μ z ∈ β.1 := fun z => by rw [← hβ]; rfl
    let V₀ : Place (Qb p) C.M := ⟨V.comap f.toRingHom, fun c => (hm _).2 (by rw [μ.commutes]; exact β.2.1 c), fun h => β.2.2 (eq_top_iff.2 fun z _ => by
      have := (hm (μ.symm z)).1 (h ▸ trivial)
      rwa [μ.apply_symm_apply] at this)⟩
    have q := valuation_comap_isEquiv_comap_valuation f.toRingHom V
    have e3 : f.toRingHom (t₀ - algebraMap _ _ a) = μ t₀ - X.c a := by
      rw [map_sub]
      exact congrArg _ (f.commutes a)
    have h3 := hu V₀ a (fun h => ha (hB' (by simp [h]))) (q.lt_one_iff_lt_one.2 (by rw [Valuation.comap_apply, e3]; exact hv))
    refine ⟨L.sub_mem (μ t₀).2 (L.algebraMap_mem _), hv, fun z hz hz' => ?_⟩
    have e4 : f.toRingHom (μ.symm ⟨z, hz⟩) = z := by simp [f]
    have := (q _ _).1 (h3.2.2 (μ.symm ⟨z, hz⟩) (q.lt_one_iff_lt_one.2 (by rw [Valuation.comap_apply, e4]; exact hz')))
    rwa [Valuation.comap_apply, Valuation.comap_apply, e3, e4] at this

end ProPGrothendieck.SurfaceActionWeightCriterion
