import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.GenericPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MapSubspace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Automorphisms.CountingHomomorphisms

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
theorem isOpen_map_of_range_mem_nhds {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G']
    {r : G' →* G} (c : Continuous r) (h : (r.range : Set G) ∈ nhds 1) (U : OpenSubgroup G') : IsOpen (U.1.map r : Set G) := by
  have := r.range.quotient_finite_of_isOpen (r.range.isOpen_of_mem_nhds h)
  have := U.1.quotient_finite_of_isOpen U.2
  have := U.1.finiteIndex_of_finite_quotient
  have := Subgroup.finiteIndex_of_le (le_sup_left : U.1 ≤ U.1 ⊔ r.ker)
  have : (U.1.map r).FiniteIndex := ⟨by rw [Subgroup.index_map]; exact mul_ne_zero this.1 r.range.index_ne_zero_of_finite⟩
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.isClosed.isCompact.image c).isClosed
theorem valuation_eq_one_iff_mem_and_inv_mem₄ {Ω : Type} [Field Ω] (V : ValuationSubring Ω) (x : Ω) : V.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ V ∧ x⁻¹ ∈ V := by
  rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_inv₀]
  refine ⟨fun h => ⟨by rintro rfl; simp at h, h.le, by simp [h]⟩, fun ⟨a, b, c⟩ => b.antisymm ?_⟩
  exact (inv_le_one₀ ((Valuation.pos_iff _).2 a)).1 c
theorem map_mem_nuS_of_mem_nuS {k k' K F : Type} [Field k] [Field k'] [Field K] [Algebra k K] [Field F] [Algebra k' F] {J : K →+* F}
    (hJ : ∀ x, IsAlgebraic k x → IsAlgebraic k' (J x)) {M : IntermediateField k K} {M' : IntermediateField k' F} {C C'} (P : Set ℕ) {r : ProPGrothendieck.Ge M' →* ProPGrothendieck.Ge M}
    (hc : Continuous r) (hs : Function.Surjective r) (hr : ∀ u z, J ((r u).1 z) = u.1 (J z))
    (hC : ∀ V, ProPGrothendieck.IsPlaceTrivialOnConstants k' V → ProPGrothendieck.IsPlaceTrivialOnConstants k (V.comap J) → V.comap (algebraMap M' _) ∉ C' → (V.comap J).comap (algebraMap M _) ∉ C) {u} (hu : u ∈ NuS M' C' P) : r u ∈ NuS M C P := by
  refine Subgroup.mem_sInf.2 fun U ⟨h1, h2, h3, h4⟩ => ?_
  refine Subgroup.mem_sInf.1 hu (U.comap r) ⟨h1.comap r, h2.preimage hc, by rwa [Subgroup.index_comap_of_surjective _ hs], fun V hV n s hs => ?_⟩
  have key : ∀ z, J z ∈ V → (r s).1 z - z = 0 ∨ J ((r s).1 z - z)⁻¹ ∉ V := fun z hz => by
    have := hs _ hz
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ← hr, ← map_sub, map_eq_zero, ← map_inv₀] at this
    exact this
  by_cases h : V.comap J = ⊤
  · have ht : ∀ z, J z ∈ V := fun z => (h ▸ ValuationSubring.mem_top z : z ∈ V.comap J)
    have : r s = 1 := Subtype.ext (AlgEquiv.ext fun z => sub_eq_zero.1 ((key z (ht z)).resolve_right fun h => h (ht _)))
    simp [this]
  · have q : ProPGrothendieck.IsPlaceTrivialOnConstants k (V.comap J) := ⟨h, fun x hx => hV.2 _ (hJ x hx)⟩
    refine h4 (V.comap J) q (hC V hV q n) _ fun z hz => ?_
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
    exact key z hz
theorem exists_algEquiv_lift_compatible {K F Ω Ω' : Type} [Field K] [CharZero K] [Field F] [Field Ω] [Algebra K Ω] [Algebra F Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra Ω Ω'] [Algebra F Ω'] [IsScalarTower F Ω Ω']
    [IsAlgClosed Ω'] {J : Ω →+* Ω'} (hJ : ∀ x, IsAlgebraic K x → J x = algebraMap Ω Ω' x) {t : Ω} [Algebra.IsAlgebraic K⟮t⟯ Ω] (ht : Transcendental Ω (J t))
    [Algebra.IsAlgebraic F⟮J t⟯ Ω'] (s : Ω ≃ₐ[K⟮t⟯] Ω) (a : Ω ≃ₐ[F] Ω) (e : ∀ x, IsAlgebraic K x → a x = s x) :
    ∃ u : Ω' ≃ₐ[F⟮J t⟯] Ω', (∀ z, J (s z) = u (J z)) ∧ ∀ z, u (algebraMap Ω Ω' z) = algebraMap Ω Ω' (a z) := by
  let k := algebraicClosure K Ω
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  have ha : Algebra.IsAlgebraic k⟮t⟯ Ω := ⟨fun z => (Algebra.IsAlgebraic.isAlgebraic (R := K⟮t⟯) z).tower_top_of_subalgebra_le (A := K⟮t⟯.toSubalgebra)
    (B := (k⟮t⟯.restrictScalars K).toSubalgebra) (show K⟮t⟯ ≤ k⟮t⟯.restrictScalars K from adjoin_simple_le_iff.2 (mem_adjoin_simple_self k t))⟩
  obtain ⟨J', c, e'⟩ := AbsoluteGenusZero.exists_cx_lift_of_transcendental (algebraMap k Ω) J (fun c => hJ _ (mem_algebraicClosure_iff.1 c.2)) _ rfl t ha ht
  have n := (s.restrictScalars K).restrictNormal_commutes k
  obtain ⟨τ, ⟨h1, h2⟩, -⟩ := constantExtension_map k Ω _ Ω _ J' c _ Ω _ J' c rfl s ((s.restrictScalars K).restrictNormal k) a (fun x => (n x).symm)
    fun x => (n x).trans (e _ (mem_algebraicClosure_iff.1 x.2)).symm
  have : IsScalarTower F (adjoin Ω (Set.range J)) Ω' := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic (adjoin Ω (Set.range J)) Ω' :=
    ⟨fun z => (Algebra.IsAlgebraic.isAlgebraic (R := F⟮J t⟯) z).tower_top_of_subalgebra_le (A := F⟮J t⟯.toSubalgebra) (B := ((adjoin Ω (Set.range J)).restrictScalars F).toSubalgebra)
      (show F⟮J t⟯ ≤ (adjoin Ω (Set.range J)).restrictScalars F from adjoin_simple_le_iff.2 (subset_adjoin Ω _ ⟨t, rfl⟩))⟩
  obtain ⟨f, hf⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := F) (L := adjoin Ω (Set.range J)) (M := Ω') (E := Ω')
    (((adjoin Ω (Set.range J)).val.restrictScalars F).comp ⟨τ, fun x => by
      rw [IsScalarTower.algebraMap_apply F Ω]
      exact (h2 _).trans (congrArg _ (a.commutes x))⟩)
  have h3 : ∀ z, f (J z) = J (s z) := fun z => by
    have := AlgHom.congr_fun hf (J' z)
    change f (J' z).1 = (τ (J' z)).1 at this
    rwa [h1, e', e'] at this
  have h4 : ∀ z ∈ F⟮J t⟯, f z = z := fun z hz => by
    induction hz using adjoin_induction with
    | mem y hy => obtain rfl := hy; rw [h3]; exact congrArg J (s.commutes ⟨t, mem_adjoin_simple_self K t⟩)
    | algebraMap a => exact f.commutes a
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | inv x _ hx => simp only [map_inv₀, hx]
    | mul x y _ _ hx hy => simp only [map_mul, hx, hy]
  let f' : Ω' →ₐ[F⟮J t⟯] Ω' := ⟨f, fun z => h4 z.1 z.2⟩
  refine ⟨.ofBijective f' (Algebra.IsAlgebraic.algHom_bijective f'), fun z => (h3 z).symm, fun z => ?_⟩
  have := AlgHom.congr_fun hf (algebraMap Ω _ z)
  change f (algebraMap Ω Ω' z) = (τ _).1 at this
  rw [h2] at this
  exact this
theorem open_lifting_of_lemmas (_gs : SubPadicGaloisFieldClass) (_sm : TrivialCentraliserInfiniteImageUp) (_cf : TrivialActionPreservesCusps) : TB' := by
  rintro p _ P K Ω _ _ _ _ _ L _ C - - - - hL - - - Ω' _ _ _ F J M D ⟨le, hJ, rfl, hM, aM, -⟩ ⟨S, -, hS⟩ t E ⟨ht, hE⟩ iu
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : CharZero Ω' := charZero_of_injective_algebraMap (algebraMap Ω _).injective
  have aF : Algebra.IsAlgebraic F Ω := ⟨fun z => (Algebra.IsAlgebraic.isAlgebraic (R := L) z).tower_top_of_subalgebra_le (A := L.toSubalgebra) (B := F.toSubalgebra) le⟩
  have := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one ((trdeg_eq_of_isAlgebraic_intermediateField L).trans hL) t ht
  let j : K⟮t⟯ →+* F⟮J t⟯ := (J.comp (algebraMap _ Ω)).codRestrict _ fun ⟨x, m⟩ => by
    change J x ∈ _
    induction m using adjoin_induction with
    | mem y hy => obtain rfl := hy; exact mem_adjoin_simple_self _ _
    | algebraMap a => rw [hJ _ (isAlgebraic_algebraMap a)]; exact F⟮J t⟯.algebraMap_mem (algebraMap K F a)
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have hj : Transcendental F (J t) := fun o => by
    have := isAlgebraic_adjoin_simple o.isIntegral
    have : Algebra.IsAlgebraic F (adjoin F (J '' L)) := isAlgebraic_adjoin (by
      rintro _ ⟨w, -, rfl⟩
      exact (((Algebra.IsAlgebraic.isAlgebraic w).ringHom_of_comp_eq j J j.injective rfl).restrictScalars F).isIntegral)
    exact zero_ne_one (trdeg_eq_zero.symm.trans hM)
  have := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one ((trdeg_eq_of_isAlgebraic_intermediateField _).trans hM) _ hj
  have al : ∀ x, IsAlgebraic K x → IsAlgebraic F (J x) := fun x o => hJ x o ▸ (aF.1 x).algebraMap
  let a : F⟮J t⟯ := ⟨J t, mem_adjoin_simple_self _ _⟩
  have tp : IsThreePointSet (K := F) (J t) {W | ¬ (J t * (1 - J t) ≠ 0 ∧ a * (1 - a) ∈ W ∧ (a * (1 - a))⁻¹ ∈ W)} := ⟨hj, fun V _ => not_not.trans (valuation_eq_one_iff_mem_and_inv_mem₄ V _).symm⟩
  refine ⟨_, tp, fun U => ?_⟩
  obtain ⟨r0, hc, hr⟩ := AbsoluteGenusZero.exists_continuous_restriction_hom j J fun _ => rfl
  have li := exists_algEquiv_lift_compatible (F := F) hJ (hj.extendScalars Ω)
  have eq : ∀ {s : Ω ≃ₐ[K⟮t⟯] Ω} {u}, (∀ z, J (s z) = u (J z)) → r0 u = s := fun h => AlgEquiv.ext fun z => J.injective ((hr _ z).trans (h z).symm)
  have ge : ∀ u ∈ ProPGrothendieck.Ge F⟮J t⟯, r0 u ∈ ProPGrothendieck.Ge K⟮t⟯ := fun u o x => J.injective ((hr u x).trans (o ⟨_, al _ x.2⟩))
  let r : ProPGrothendieck.Ge F⟮J t⟯ →* ProPGrothendieck.Ge K⟮t⟯ := (r0.comp (ProPGrothendieck.Ge _).subtype).codRestrict _ fun u => ge _ u.2
  have rs : Function.Surjective r := fun s => by
    obtain ⟨u, a, b⟩ := li s.1 1 fun x o => (s.2 ⟨x, o⟩).symm
    refine ⟨⟨u, fun ⟨x, o⟩ => ?_⟩, Subtype.ext (eq a)⟩
    obtain ⟨c, rfl⟩ := (IsAlgebraic.isIntegral (IsAlgebraic.tower_top Ω o)).mem_range_algebraMap_of_minpoly_splits (K := Ω) (IsAlgClosed.splits _)
    exact b c
  have : IsAlgClosure K⟮t⟯ Ω := ⟨inferInstance, inferInstance⟩
  have : IsAlgClosure F⟮J t⟯ Ω' := ⟨inferInstance, inferInstance⟩
  have h1 : ∀ᶠ u in nhds (1 : Ω ≃ₐ[K⟮t⟯] Ω), ∀ x ∈ S, u x = x := (Filter.eventually_all_finset S).2 fun x _ =>
    (stabilizer_isOpen_of_isIntegral (K := K⟮t⟯) x).mem_nhds (Subgroup.one_mem _)
  obtain ⟨_, ⟨s, m, rfl⟩, h⟩ := iu ⟨_, isOpen_map_of_range_mem_nhds hc (h1.mono fun u o => by
    obtain ⟨b, hb⟩ := hS (u.restrictScalars K) o
    obtain ⟨v, c, -⟩ := li u b hb
    exact ⟨v, eq c⟩) U⟩
  refine ⟨s, m, fun g o => ?_⟩
  obtain ⟨u, b, n⟩ := h _ (ge g o)
  obtain ⟨v, c⟩ := rs ⟨u, b⟩
  obtain rfl : r0 v.1 = u := congrArg Subtype.val c
  refine ⟨v.1, v.2, fun ⟨w, d, e⟩ => n ⟨r w, map_mem_nuS_of_mem_nuS al P ((hc.comp continuous_subtype_val).subtype_mk _) rs (fun u => hr u.1) (fun V x y z => ?_) d, ?_⟩⟩
  · rw [tp.2 V x, valuation_eq_one_iff_mem_and_inv_mem₄] at z
    rw [hE _ y, valuation_eq_one_iff_mem_and_inv_mem₄]
    rwa [← map_one J, ← map_sub, ← map_mul, ← map_inv₀, map_ne_zero] at z
  · exact (congrArg r0 e).trans (by simp only [map_mul, map_inv])
end ProPGrothendieck.HyperbolicCurves
