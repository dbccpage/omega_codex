import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.SpecialisationAtPoint

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open IntermediateField Polynomial
open scoped TensorProduct

theorem exists_finset_adjoin_eq_top_of_finite_ratFunc {k K' : Type} [Field k] [Field K'] [Algebra k K'] [Algebra (RatFunc k) K'] [IsScalarTower k (RatFunc k) K']
    [FiniteDimensional (RatFunc k) K'] : ∃ s : Finset K', adjoin k (s : Set K') = ⊤ := by
  have : Algebra.EssFiniteType k[X] (RatFunc k) := .of_isLocalization _ (nonZeroDivisors k[X])
  have : Algebra.EssFiniteType k (RatFunc k) := .comp k k[X] _
  have : Algebra.EssFiniteType k K' := .comp k (RatFunc k) _
  exact IntermediateField.fg_top k K'

theorem nonempty_algHom_of_nonconstant_map_over_extension {k k' K K' U : Type} [Field k] [IsAlgClosed k] [Field k'] [Field K'] [Algebra k K'] [Field K] [Algebra k K] [Field U]
    [Algebra k' U] [Algebra k[X] K'] [IsScalarTower k k[X] K'] [Algebra.IsAlgebraic k[X] K'] {ι : k →+* k'} {J : K →+* U} (hJ : Cx ι J)
    (g : K' →+* U) (hg : ∀ c, g (algebraMap k K' c) = algebraMap k' U (ι c)) (s : Finset K') (hs : adjoin k (s : Set K') = ⊤)
    (hx : ∀ c, g (algebraMap k[X] K' X) ≠ algebraMap k' U c) : Nonempty (K' →ₐ[k] K) := by
  classical
  let _ : Algebra k k' := ι.toAlgebra
  let _ : Algebra k U := ((algebraMap k' U).comp ι).toAlgebra
  obtain ⟨φ, i1, e1⟩ := exists_injective_tensorProduct_ringHom (F := k) (algebraMap k' U) J hJ.cst fun n z hz c hc =>
    Fintype.linearIndependent_iff.1 (hJ.ld n z hz) c (by simpa only [Algebra.smul_def] using hc)
  have hle : Subring.closure (Set.range (algebraMap k' U) ∪ Set.range J) ≤ φ.range := by
    rw [Subring.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨z, rfl⟩)
    · exact ⟨c ⊗ₜ 1, by simp [e1]⟩
    · exact ⟨1 ⊗ₜ z, by simp [e1]⟩
  have hq : ∀ u : U, ∃ r b, φ b ≠ 0 ∧ φ r = φ b * u := fun u => by
    obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 (subfieldClosure_range_union_eq_top J hJ.gen ▸ Subfield.mem_top u)
    obtain ⟨y, rfl⟩ := hle hy
    obtain ⟨z, rfl⟩ := hle hz
    by_cases h : φ z = 0
    · exact ⟨0, 1, by simp, by simp [h]⟩
    · exact ⟨y, z, h, by field_simp⟩
  choose r b hb hr using hq
  choose t ht using exists_finset_mem_range_tensorProduct_map (k := k) (A := k') (K := K)
  let x := algebraMap k[X] K' X
  let s' := insert x s
  let w := s'.biUnion fun z => t (r (g z)) ∪ t (b (g z))
  let S := Algebra.adjoin k (w : Set k')
  have : Algebra.FiniteType k S := (Subalgebra.fg_iff_finiteType _).1 ⟨_, rfl⟩
  have hinj : Function.Injective (Algebra.TensorProduct.map S.val (AlgHom.id k K)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := K) S.val.toLinearMap Subtype.val_injective
  let φ' : k' ⊗[k] K →ₐ[k] U := { φ with commutes' := fun c => (e1 _ 1).trans (by rw [map_one, mul_one]; rfl) }
  let ψ : S ⊗[k] K →ₐ[k] U := φ'.comp (Algebra.TensorProduct.map S.val (AlgHom.id k K))
  have hz : ∀ z : K', ∃ r b, z ∈ s' → ψ b ≠ 0 ∧ ψ r = ψ b * g z := fun z => by
    by_cases h : z ∈ s'
    · obtain ⟨r', er⟩ := ht (r (g z)) S fun c hc => Algebra.subset_adjoin (Finset.mem_biUnion.2 ⟨z, h, Finset.mem_union_left _ hc⟩)
      obtain ⟨b', eb⟩ := ht (b (g z)) S fun c hc => Algebra.subset_adjoin (Finset.mem_biUnion.2 ⟨z, h, Finset.mem_union_right _ hc⟩)
      have er' : ψ r' = φ (r (g z)) := congrArg φ er
      have eb' : ψ b' = φ (b (g z)) := congrArg φ eb
      exact ⟨r', b', fun _ => by rw [er', eb']; exact ⟨hb _, hr _⟩⟩
    · exact ⟨0, 0, fun h' => (h h').elim⟩
  choose r' b' hz using hz
  have hd : ψ (∏ z ∈ s', b' z) ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun z h => (hz z h).1
  have h1 : ∀ z ∈ s', ∃ a, ψ a = ψ (∏ z ∈ s', b' z) * g z := fun z h => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem b' h
    exact ⟨r' z * c, by rw [hc, map_mul, map_mul, (hz z h).2]; ring⟩
  obtain ⟨a, ha⟩ := h1 x (Finset.mem_insert_self _ _)
  have hsm : ∀ (c : S) u, ψ (c • u) = algebraMap k' U c * ψ u := fun c u => by
    rw [Algebra.smul_def, map_mul]
    congr 1
    exact (e1 c 1).trans (by rw [map_one, mul_one])
  obtain ⟨Φ, hΦ, hc⟩ := exists_specialisation_ne_zero_ne_smul a (∏ z ∈ s', b' z) (fun e => hd (by rw [e, map_zero])) fun c d hd0 e => hx (c.1 / d.1) (by
    have e' := congrArg ψ e
    rw [hsm, hsm, ha, mul_left_comm, mul_comm] at e'
    rw [map_div₀, eq_div_iff ((_root_.map_ne_zero _).2 fun h => hd0 (Subtype.ext h)), mul_comm]
    exact mul_right_cancel₀ hd e')
  exact nonempty_algHom_of_specialization ψ (i1.comp hinj) Φ { g with commutes' := hg } s hs a _ hΦ (fun z h => h1 z (Finset.mem_insert_of_mem h)) ha hc

theorem nonempty_algHom_iff_of_Cx {k k' K K' U U' : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [Field K'] [Algebra k K'] [Field K] [Algebra k K]
    [Field U] [Algebra k' U] [Field U'] [Algebra k' U'] {ι : k →+* k'} {J : K →+* U} {J' : K' →+* U'} (hJ : Cx ι J) (hJ' : Cx ι J')
    {n : ℕ} (hn : IsFunctionFieldOfGenus k K' n) : Nonempty (K' →ₐ[k] K) ↔ Nonempty (U' →ₐ[k'] U) := by
  refine ⟨fun ⟨f⟩ => ?_, fun ⟨f⟩ => ?_⟩
  · obtain ⟨τ, ⟨-, h⟩, -⟩ := constantExtension_map k k' ι K U J hJ ι K' U' J' hJ' rfl f.toRingHom (.refl k) (.refl k') f.commutes fun _ => rfl
    exact ⟨{ τ with commutes' := h }⟩
  · obtain ⟨_, _, _, -⟩ := hn
    let _ : Algebra k[X] K' := ((algebraMap (RatFunc k) K').comp (algebraMap k[X] (RatFunc k))).toAlgebra
    have : IsScalarTower k[X] (RatFunc k) K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower k k[X] K' := IsScalarTower.to₁₂₄ k k[X] (RatFunc k) K'
    have : Algebra.IsAlgebraic k[X] K' := (IsFractionRing.comap_isAlgebraic_iff (K := RatFunc k)).2 inferInstance
    obtain ⟨s, hs⟩ := exists_finset_adjoin_eq_top_of_finite_ratFunc (k := k) (K' := K')
    refine nonempty_algHom_of_nonconstant_map_over_extension hJ (f.toRingHom.comp J') (fun c => (congrArg f (hJ'.cst c)).trans (f.commutes _)) s hs fun c e => ?_
    have e' : J' (algebraMap k[X] K' X) = algebraMap k' U' c := f.injective (e.trans (f.commutes c).symm)
    have hi : Function.Injective (algebraMap k[X] K') := (algebraMap (RatFunc k) K').injective.comp (IsFractionRing.injective _ _)
    have hl : LinearIndependent k ![1, algebraMap k[X] K' X] := (LinearIndependent.pair_iff' one_ne_zero).2 fun d h => by
      rw [← Algebra.algebraMap_eq_smul_one, IsScalarTower.algebraMap_apply k k[X] K'] at h
      exact X_ne_C d (hi h).symm
    have := Fintype.linearIndependent_iff.1 (hJ'.ld 2 _ hl) ![-c, 1] (by simp [e', Algebra.smul_def]) 1
    simp at this

theorem sz_main : twoClosedFieldsSecondProperty := by
  intro k _ _ _ k' _ _ _ G _ _ _ _ _ _ ι T T' U U' J J' h h'
  obtain ⟨j, hj, -⟩ := (constantExtension_subfield k k' ι _ _ J (kex_holds k k' G ι T U J h) (fx k T.af ⊤)).2
  obtain ⟨j', hj', -⟩ := (constantExtension_subfield k k' ι _ _ J' (kex_holds k k' G ι T' U' J' h') (fx k T'.af ⊤)).2
  obtain ⟨n, hn⟩ := T'.curveCondition
  rw [(glu_holds₂ k k' G ι T T U U J J h h).2.2.2.1 ⊤ isOpen_univ, (glu_holds₂ k k' G ι T' T' U' U' J' J' h' h').2.2.2.1 ⊤ isOpen_univ]
  exact nonempty_algHom_iff_of_Cx hj hj' hn
end ProPGrothendieck.MetabelianQuotients
