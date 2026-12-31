import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.TensorProductMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ConstantsQuadraticExtension

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open IntermediateField
section
variable {k k' K F : Type} [Field k] [Field k'] [Field K] [Field F] [Algebra k K] [Algebra k' F]

theorem exists_algebraMap_eq_of_isAlgClosed [IsAlgClosed k] {y : K} (hy : IsAlgebraic k y) : ∃ c, algebraMap k K c = y :=
  minpoly.mem_range_of_degree_eq_one k y (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hy.isIntegral))

theorem adjoin_image_adjoin (ι : k →+* k') (J : K →+* F) (hJ : ∀ c, J (algebraMap k K c) = algebraMap k' F (ι c)) (t : Set K) :
    adjoin k' (J '' adjoin k t) = adjoin k' (J '' t) := by
  refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono _ _ _ (Set.image_mono (subset_adjoin _ _)))
  rintro _ ⟨z, hz, rfl⟩
  induction hz using adjoin_induction with
  | mem y hy => exact subset_adjoin _ _ ⟨y, hy, rfl⟩
  | algebraMap c => rw [hJ]; exact IntermediateField.algebraMap_mem _ _
  | add y y' _ _ h h' => rw [map_add]; exact add_mem h h'
  | inv y _ h => rw [map_inv₀]; exact inv_mem h
  | mul y y' _ _ h h' => rw [map_mul]; exact mul_mem h h'

theorem isAlgebraic_adjoin_image (J : K →+* F) (h : adjoin k' (Set.range J) = ⊤) (E : IntermediateField k K) [Algebra.IsAlgebraic E K] :
    Algebra.IsAlgebraic (adjoin k' (J '' E)) F := by
  refine ⟨fun y => ?_⟩
  have hy : y ∈ adjoin k' (Set.range J) := h ▸ mem_top
  induction hy using adjoin_induction with
  | mem y hy =>
    obtain ⟨z, rfl⟩ := hy
    let f : E →+* adjoin k' (J '' E) := (J.comp E.val.toRingHom).codRestrict (adjoin k' (J '' E)) fun y => subset_adjoin _ _ ⟨y, y.2, rfl⟩
    exact (Algebra.IsAlgebraic.isAlgebraic (R := E) z).ringHom_of_comp_eq f J f.injective (by ext y; rfl)
  | algebraMap c => exact isAlgebraic_algebraMap (⟨_, IntermediateField.algebraMap_mem _ c⟩ : adjoin k' (J '' E))
  | add y y' _ _ h h' => exact h.add h'
  | inv y _ h => exact h.inv
  | mul y y' _ _ h h' => exact h.mul h'

theorem transcendental_map_constantExtension [IsAlgClosed k'] {ι : k →+* k'} {J : K →+* F} (hJ : Cx ι J) {x : K} (hx : Transcendental k x) : Transcendental k' (J x) := fun ha => by
  obtain ⟨c, hc⟩ := exists_algebraMap_eq_of_isAlgClosed ha
  have h1 : LinearIndependent k ![(1 : K), x] := by
    rw [LinearIndependent.pair_iff' one_ne_zero]
    intro a h
    exact hx (h ▸ (Algebra.algebraMap_eq_smul_one (A := K) a) ▸ isAlgebraic_algebraMap a)
  have h2 := hJ.ld 2 _ h1
  have e : (fun i => J (![(1 : K), x] i)) = ![(1 : F), J x] := by
    ext i; fin_cases i <;> simp
  rw [e, LinearIndependent.pair_iff' one_ne_zero] at h2
  exact h2 c (by rw [← hc, Algebra.algebraMap_eq_smul_one])

theorem exists_ringAut_extending {ι : k →+* k'} {J : K →+* F} (hJ : Cx ι J) (a : RingAut K) (g0 : k → k) (g : RingAut k') (s0 : Function.Surjective g0)
    (h1 : ∀ c, a (algebraMap k K c) = algebraMap k K (g0 c)) (h2 : ∀ c, ι (g0 c) = g (ι c)) :
    ∃ A : RingAut F, (∀ z, A (J z) = J (a z)) ∧ ∀ c, A (algebraMap k' F c) = algebraMap k' F (g c) := by
  let f : k →+* k :=
    { toFun := g0
      map_one' := ι.injective (by simp [h2])
      map_mul' := fun _ _ => ι.injective (by simp [h2])
      map_zero' := ι.injective (by simp [h2])
      map_add' := fun _ _ => ι.injective (by simp [h2]) }
  obtain ⟨τ, ⟨t1, t2⟩, -⟩ := constantExtension_map k k' ι K F J hJ ι K F J hJ rfl a.toRingHom (RingEquiv.ofBijective f ⟨f.injective, s0⟩) g h1 h2
  refine ⟨RingEquiv.ofBijective τ ⟨τ.injective, ?_⟩, t1, t2⟩
  rw [← RingHom.fieldRange_eq_top_iff, eq_top_iff, ← subfieldClosure_range_union_eq_top J hJ.gen, Subfield.closure_le]
  rintro _ (⟨c, rfl⟩ | ⟨z, rfl⟩)
  · exact ⟨algebraMap _ _ (g.symm c), by rw [t2]; simp⟩
  · exact ⟨J (a.symm z), by rw [t1]; simp⟩
end

theorem exists_constant_extension_trdeg_one {k k' K : Type} [Field k] [IsAlgClosed k] [Field k'] [IsAlgClosed k'] [Field K] [Algebra k K] (ι : k →+* k') :
    ∃ (F : Type) (_ : Field F) (_ : Algebra k' F) (_ : IsAlgClosed F) (J : K →+* F), (∀ c, J (algebraMap k K c) = algebraMap k' F (ι c)) ∧
      (∀ C : IntermediateField k K, Cv C ∅ → Cv (adjoin k' (J '' C)) ∅) ∧
      ∀ (a : RingAut K) (g0 : k → k) (g : RingAut k'), Function.Surjective g0 → (∀ c, a (algebraMap k K c) = algebraMap k K (g0 c)) → (∀ c, ι (g0 c) = g (ι c)) →
        ∃ A : RingAut F, (∀ z, A (J z) = J (a z)) ∧ ∀ c, A (algebraMap k' F c) = algebraMap k' F (g c) := by
  obtain ⟨U, _, _, J, hJ⟩ := exists_constant_field_extension k k' ι K
  let F := AlgebraicClosure U
  let J' : K →+* F := (algebraMap U F).comp J
  have c' : ∀ c, J' (algebraMap k K c) = algebraMap k' F (ι c) := fun c => by
    rw [IsScalarTower.algebraMap_apply k' U F, ← hJ.cst]; rfl
  refine ⟨F, inferInstance, inferInstance, inferInstance, J', c', fun C ⟨⟨t, ht⟩, hd, _, ha, _⟩ => ?_, fun a g0 g s0 h1 h2 => ?_⟩
  · have h1 : Algebra.trdeg k K = 1 := by rw [← trdeg_add_eq k C (A := K), hd, trdeg_eq_zero, add_zero]
    obtain ⟨u, hu⟩ := (trdeg_ne_zero_iff.1 (hd ▸ one_ne_zero : Algebra.trdeg k C ≠ 0)).transcendental
    have hu1 : Transcendental k (u : K) := fun h => hu (IntermediateField.isAlgebraic_iff.2 h)
    have hu2 := transcendental_map_constantExtension hJ hu1
    have hu3 : Transcendental k' (J' u) := (transcendental_algebraMap_iff (algebraMap U F).injective).2 hu2
    have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h1 k⟮(u : K)⟯ (mem_adjoin_simple_self _ _) hu1).2
    have h3 := isAlgebraic_adjoin_image J hJ.gen k⟮(u : K)⟯
    rw [adjoin_image_adjoin ι J hJ.cst, Set.image_singleton] at h3
    have : Algebra.IsAlgebraic (Algebra.adjoin k' ({J u} : Set U)) U := isAlgebraic_adjoin_iff_top.1 h3
    have h4 : Algebra.trdeg k' U = 1 := le_antisymm (by simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk k' ({J u} : Set U))
      (Cardinal.one_le_iff_ne_zero.2 (trdeg_ne_zero_iff.2 ⟨⟨_, hu2⟩⟩))
    have h5 : Algebra.trdeg k' F = 1 := by rw [← trdeg_add_eq k' U (A := F), h4, trdeg_eq_zero, add_zero]
    obtain ⟨h6, h7⟩ := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h5 (adjoin k' (J' '' C)) (subset_adjoin _ _ ⟨u, u.2, rfl⟩) hu3
    refine ⟨?_, h6, IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _, h7, Set.finite_empty⟩
    rw [← ht, adjoin_image_adjoin ι J' c']
    exact fg_adjoin_of_finite (t.finite_toSet.image _)
  · obtain ⟨A, a1, a2⟩ := exists_ringAut_extending hJ a g0 g s0 h1 h2
    refine ⟨IsAlgClosure.equivOfEquiv F F A, fun z => ?_, fun c => ?_⟩
    · exact (IsAlgClosure.equivOfEquiv_algebraMap F F A (J z)).trans (by rw [a1]; rfl)
    · rw [IsScalarTower.algebraMap_apply k' U F, IsAlgClosure.equivOfEquiv_algebraMap, a2, ← IsScalarTower.algebraMap_apply]
end ProPGrothendieck.AbsoluteGenusZero
