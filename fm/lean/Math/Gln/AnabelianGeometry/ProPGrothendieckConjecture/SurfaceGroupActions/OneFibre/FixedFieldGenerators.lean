import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoveringInertiaStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Main

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M

theorem exists_finset_adjoin_eq_fixedField {k k' Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (ι : k →+* k') (T : BranchedGaloisCover k Q) (U : BranchedGaloisCover k' Q) (J : T.KK →+* U.KK) (h : T.Ext ι U J) (B : Finset U.KK)
    (hB : adjoin k' B = fx k' U.af ⊤) (hJ : ∀ z ∈ B, z ∈ J.range) :
    ∃ A : Finset T.KK, (∀ z ∈ A, J z ∈ B) ∧ adjoin k A = fx k T.af ⊤ := by
  obtain ⟨-, -, g3, g4, -⟩ := glu_holds₂ k k' Q ι T T U U J J h h
  have g5 := g4 ⊤ (by simp)
  refine ⟨B.preimage J J.injective.injOn, fun z hz => Finset.mem_preimage.1 hz, le_antisymm ?_ fun z hz => ?_⟩
  · rw [adjoin_le_iff]
    intro z hz
    have hz' : J z ∈ B := Finset.mem_preimage.1 hz
    refine (g3 _ z).1 ?_
    rw [← g5, ← hB]
    exact subset_adjoin _ _ hz'
  · have h1 := (g3 _ z).2 hz
    rw [← g5, ← hB] at h1
    refine (g3 _ z).1 (adjoin.mono _ _ _ ?_ h1)
    intro b hb
    obtain ⟨a, rfl⟩ := hJ b hb
    exact ⟨a, subset_adjoin _ _ (Finset.mem_preimage.2 hb), rfl⟩

theorem mem_adjoin_image_iff_exists {K N Ω : Type} [Field K] [Field N] [Field Ω] [Algebra K N] [Algebra K Ω] (i : N →ₐ[K] Ω) (t : Set N) (z : Ω) :
    z ∈ adjoin K (i '' t) ↔ ∃ w ∈ adjoin K t, i w = z := by
  rw [← adjoin_map]
  rfl

theorem map_mem_algebraicClosure_adjoin_image {K N Ω : Type} [Field K] [Field N] [Field Ω] [Algebra K N] [Algebra K Ω] (i : N →ₐ[K] Ω) (t : Set N)
    [Algebra.IsAlgebraic (adjoin K t) N] (z : N) : i z ∈ algebraicClosure (adjoin K (i '' t)) Ω := by
  rw [mem_algebraicClosure_iff]
  let f : adjoin K t →+* adjoin K (i '' t) :=
    ((i : N →+* Ω).comp (algebraMap _ N)).codRestrict (adjoin K (i '' t)) fun w => (mem_adjoin_image_iff_exists i t _).2 ⟨w, w.2, rfl⟩
  exact (Algebra.IsAlgebraic.isAlgebraic (R := adjoin K t) z).ringHom_of_comp_eq f (i : N →+* Ω) f.injective (by ext; rfl)

theorem isAlgebraic_algebraicClosure_adjoin_image {K N Ω : Type} [Field K] [Field N] [Field Ω] [Algebra K N] [Algebra K Ω] (i : N →ₐ[K] Ω) (t : Set N)
    [Algebra N (algebraicClosure (adjoin K (i '' t)) Ω)]
    (h : ∀ z, (algebraMap N (algebraicClosure (adjoin K (i '' t)) Ω) z : Ω) = i z) :
    Algebra.IsAlgebraic N (algebraicClosure (adjoin K (i '' t)) Ω) := by
  have hf : ∀ w : adjoin K (i '' t), ∃ v, i v = w := fun w => by
    obtain ⟨v, -, hv⟩ := (mem_adjoin_image_iff_exists i t _).1 w.2
    exact ⟨v, hv⟩
  choose g hg using hf
  have hi : Function.Injective i := (i : N →+* Ω).injective
  let f : adjoin K (i '' t) →+* N :=
    { toFun := g
      map_one' := hi (by simp [hg])
      map_mul' := fun a b => hi (by simp [hg])
      map_zero' := hi (by simp [hg])
      map_add' := fun a b => hi (by simp [hg]) }
  refine ⟨fun z => ?_⟩
  exact (Algebra.IsAlgebraic.isAlgebraic (R := adjoin K (i '' t)) z).ringHom_of_comp_eq f (RingHom.id _) f.injective
    (by ext w; exact (h _).trans (hg w))

theorem DS_of_DF_D1_D2_UP : FieldOfDefinitionStatement → D1 → D2 → AlgebraicClosureTransfer → ConstantEmbeddingProperty := by
  classical
  intro hDF hD1 hD2 hUP p _ Y E _ _ _ _ _ _ j κ W hj hj' hκ ι Z V _ i y hBc hne hFw
  obtain ⟨T, B, C, hT, hB, hF⟩ := hFw
  obtain ⟨C', hC'⟩ := hDF p Y V.Ω T hT hne B
  obtain ⟨hc, ht, -, -⟩ := hBc
  letI : Algebra W.K (Qb p) := (ι.comp (algebraMap W.K W.k)).toAlgebra
  letI : Algebra W.K V.Ω := (i.comp (algebraMap W.K W.N)).toAlgebra
  haveI : IsScalarTower W.K (Qb p) V.Ω := IsScalarTower.of_algebraMap_eq fun c => hc c
  let i' : W.N →ₐ[W.K] V.Ω := { i with commutes' := fun _ => rfl }
  have htb : IsTranscendenceBasis (Qb p) ((↑) : (i' '' Set.range W.t) → V.Ω) := by
    have : i' '' Set.range W.t = Set.range V.t := ht.symm
    rw [this]
    exact V.tb.to_subtype_range
  obtain ⟨n, Ω₁, u, hcl, hu, hC, hs⟩ := hD1 W.K (Qb p) V.Ω (i' '' Set.range W.t) (C ∪ C') htb _ rfl
  haveI : Algebra.IsAlgebraic (adjoin W.K (Set.range W.t)) W.N := W.tb.isAlgebraic_field
  let i₀ : W.N →+* algebraicClosure (adjoin W.K (i' '' Set.range W.t)) V.Ω := i.codRestrict _ (map_mem_algebraicClosure_adjoin_image i' _)
  letI := i₀.toAlgebra
  haveI := isAlgebraic_algebraicClosure_adjoin_image i' (Set.range W.t) fun _ => rfl
  haveI : IsAlgClosed (algebraicClosure (adjoin W.K (i' '' Set.range W.t)) V.Ω) :=
    IsAlgClosure.isAlgClosed (adjoin W.K (i' '' Set.range W.t))
  refine hUP p Y E j κ W hj hj' hκ _ (hD2 p Y E j κ W hj hj' hκ _ Ω₁ i₀ n u hu ?_)
  obtain ⟨T₁, J, hE, hT₁, hJ, hr⟩ := hC' Ω₁ (algebraMap Ω₁ V.Ω) fun a ha => ⟨⟨a, hC a (Finset.mem_union_right _ ha)⟩, rfl⟩
  obtain ⟨A, hA, hA'⟩ := exists_finset_adjoin_eq_fixedField _ T₁ T J hE B hB hJ
  refine ⟨T₁, A, C.preimage Subtype.val Subtype.val_injective.injOn ∪ Finset.univ.image u, hT₁, hA', fun s₁ e _ h1 h2 => ?_⟩
  obtain ⟨s, σ, e1, e2⟩ := hs s₁ (fun l => h1 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))) (by
    intro z hz
    obtain ⟨w, hw, hz'⟩ := (mem_adjoin_image_iff_exists i' _ _).1 hz
    have h3 := h2 w
    rw [(W.fix w).2 (adjoin.mono _ _ _ Set.subset_union_left hw) e] at h3
    have h4 : ((algebraMap _ Ω₁).comp i₀) w = z := Subtype.ext hz'
    rwa [h4] at h3)
  obtain ⟨τ, hτ⟩ := hF s e ⟨σ, e2⟩ (fun z hz => by
    have h3 := h1 ⟨z, hC z (Finset.mem_union_left _ hz)⟩ (Finset.mem_union_left _ (Finset.mem_preimage.2 hz))
    exact (e1 ⟨z, _⟩).trans (congrArg Subtype.val h3)) fun z => (e1 (((algebraMap _ Ω₁).comp i₀) z)).trans (congrArg Subtype.val (h2 z))
  obtain ⟨τ₀, h5, h6⟩ := hr s₁ s τ (κ e) (fun a => (e1 a).symm) ⟨hτ.1, hτ.2.1, fun _ h => absurd h (Finset.notMem_empty _)⟩
  exact ⟨τ₀, h5.1, h5.2.1, fun z hz => J.injective ((h6 z).trans (hτ.2.2 _ (hA z hz)))⟩
end ProPGrothendieck.OpenSubgroupCriterionThirdCase
