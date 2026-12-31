import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ChangeOfConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.NodalFibres ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.CuspidalExtension
variable {k k' Ω : Type} [Field k] [Field k'] [Field Ω] [Algebra k Ω] [Algebra k' Ω] [Algebra k k'] [IsScalarTower k k' Ω] [Algebra.IsAlgebraic k k']

theorem geometric_group_eq_of_algebraic_constants {M : IntermediateField k Ω} {t : Finset Ω} (ht : adjoin k (t : Set Ω) = M) [Algebra.IsAlgebraic M Ω] [Algebra.IsAlgebraic (adjoin k' (t : Set Ω)) Ω] :
    ∃ (ρ : Ge (adjoin k' (t : Set Ω)) →* Ge M) (ι : Ge M →* Ge (adjoin k' (t : Set Ω))), Continuous ρ ∧ Continuous ι ∧ (∀ s x, (ρ s).1 x = s.1 x) ∧ ∀ s x, (ι s).1 x = s.1 x := by
  obtain ⟨r, rc, hr⟩ := exists_continuous_galois_hom_toRingEquiv_eq (L := M) (L' := adjoin k' (t : Set Ω)) (mem_adjoin_baseChange_of_mem ht)
  have hr1 : ∀ s x, r s x = s x := fun s x => DFunLike.congr_fun (hr s) x
  let M' := adjoin k' (t : Set Ω)
  let ρ : Ge M' →* Ge M := (r.comp (Ge M').subtype).codRestrict (Ge M) fun s =>
    (mem_Ge_iff_fixes_algebraic₂ _).2 fun x hx => by
      show r s.1 x = x
      rw [hr1]; exact (mem_Ge_iff_fixes_algebraic₂ s.1).1 s.2 x ((isAlgebraic_iff_of_algebraic_base (k := k) (k' := k') x).2 hx)
  let ι0 : Ge M →* (Ω ≃ₐ[M'] Ω) := MonoidHom.mk'
    (fun s => { s.1.toRingEquiv with commutes' := fun c => fixes_adjoin_baseChange_of_mem_Ge ht s.1 s.2 c.1 c.2 }) fun _ _ => rfl
  have ι0c : Continuous ι0 := continuous_of_continuousAt_one ι0 fun W hW => by
    rw [map_one] at hW
    obtain ⟨S, hS⟩ := (mem_nhds_one_galois_iff_exists_finset W).1 hW
    have hN : {σ : Ω ≃ₐ[M] Ω | ∀ x ∈ S, σ x = x} ∈ nhds (1 : Ω ≃ₐ[M] Ω) := (mem_nhds_one_galois_iff_exists_finset _).2 ⟨S, fun σ h => h⟩
    rw [Filter.mem_map]
    exact Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hN) fun s hs => hS _ hs
  exact ⟨ρ, ι0.codRestrict (Ge M') fun s => (mem_Ge_iff_fixes_algebraic₂ _).2 fun x hx => (mem_Ge_iff_fixes_algebraic₂ s.1).1 s.2 x ((isAlgebraic_iff_of_algebraic_base (k := k) (k' := k') x).1 hx),
    (rc.comp continuous_subtype_val).subtype_mk _, ι0c.subtype_mk _, fun s x => hr1 _ _, fun _ _ => rfl⟩

omit [Algebra k' Ω] [Algebra k k'] [IsScalarTower k k' Ω] [Algebra.IsAlgebraic k k'] in
theorem exists_conj_inertia_of_same_place [CharZero k] [IsAlgClosed Ω] {M : IntermediateField k Ω} [Algebra.IsAlgebraic M Ω] {V W : ValuationSubring Ω}
    (e : W.comap (algebraMap M Ω) = V.comap (algebraMap M Ω)) (s : Ge M) (hs : ∀ x ∈ V, V.valuation (s.1 x - x) < 1) :
    ∃ (g : Ω ≃ₐ[M] Ω) (u : Ge M), (∀ z, s.1 (g z) = g (u.1 z)) ∧ ∀ x ∈ W, W.valuation (u.1 x - x) < 1 := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : IsAlgClosure M Ω := ⟨‹_›, ‹_›⟩
  have : IsGalois M Ω := {}
  obtain ⟨g, hg⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ W V e
  refine ⟨g, ⟨g⁻¹ * s.1 * g, (mem_Ge_iff_fixes_algebraic₂ _).2 fun x hx => ?_⟩, fun z => (g.apply_symm_apply _).symm, fun x hx => ?_⟩
  · exact g.symm_apply_eq.2 ((mem_Ge_iff_fixes_algebraic₂ _).1 s.2 _ (hx.algHom (g.restrictScalars k).toAlgHom))
  · have := hs _ ((hg x).2 hx)
    have e : s.1 (g x) - g x = g ((g⁻¹ * s.1 * g) x - x) := by rw [map_sub]; exact congrArg (· - _) (g.apply_symm_apply _).symm
    rwa [e, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_inv₀, hg, map_eq_zero, ← FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂] at this

theorem exists_mc_descent_smaller_constants [CharZero k] [IsAlgClosed Ω] {Q : Type} [Group Q] [TopologicalSpace Q] {p : ℕ} {𝓘} {M : IntermediateField k Ω} {t : Finset Ω} (ht : adjoin k (t : Set Ω) = M)
    {C'} {h : Ge (adjoin k' (t : Set Ω)) →* Q} (hM : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} 𝓘 _ C' h) (cv : Cv M ∅)
    (hn : ∀ (g : Ω ≃ₐ[M] Ω) u v, (∀ z, v.1 (g z) = g (u.1 z)) → h u = 1 → h v = 1) :
    ∃ (C : _) (ι : Ge M →* Ge (adjoin k' (t : Set Ω))), SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} 𝓘 M C (h.comp ι) ∧ ∀ s x, (ι s).1 x = s.1 x := by
  obtain ⟨⟨-, -, -, ha', hC⟩, hc, hs, hk, ⟨x, y, hxy⟩, hI⟩ := hM
  obtain ⟨c1, c2, c3, ha, -⟩ := cv
  obtain ⟨ρ, ι, ρc, ιc, ρe, ιe⟩ := geometric_group_eq_of_algebraic_constants (k' := k') ht
  have e1 : ∀ s, ι (ρ s) = s := fun s => Subtype.ext (AlgEquiv.ext fun x => (ιe _ _).trans (ρe _ _))
  have e2 : ∀ s, ρ (ι s) = s := fun s => Subtype.ext (AlgEquiv.ext fun x => (ρe _ _).trans (ιe _ _))
  let M' := adjoin k' (t : Set Ω)
  let C : Set (ValuationSubring M) := {W | (∃ V, IsPlaceTrivialOnConstants k V ∧ V.comap (algebraMap M Ω) = W) ∧ ∀ V, IsPlaceTrivialOnConstants k V → V.comap (algebraMap M Ω) = W → V.comap (algebraMap M' Ω) ∈ C'}
  let φ : M →+* M' := (algebraMap M Ω).codRestrict M' fun z => mem_adjoin_baseChange_of_mem ht z.1 z.2
  have fC : C.Finite := (hC.image fun A => A.comap φ).subset fun W ⟨⟨V, a, b⟩, c⟩ => ⟨_, c V a b, b⟩
  have ke : (h.comp ι).ker = NuS M C {p} := by
    refine SetLike.ext fun s => ⟨fun o => ?_, fun o => ?_⟩
    · exact e2 s ▸ map_mem_nuS_of_base_change {p} (fun V a b => ⟨(pl_base_change_iff V).1 a, fun c => b (c.2 V ((pl_base_change_iff V).1 a) rfl)⟩) ρ ρc ρe (hk ▸ o : ι s ∈ NuS M' C' {p})
    · show ι s ∈ h.ker
      rw [hk]
      refine Subgroup.mem_sInf.2 fun U hU => ?_
      have ⟨h1, h2, h3, _⟩ := hU
      refine Subgroup.mem_sInf.1 o (U.comap ι) ⟨h1.comap ι, h2.preimage ιc, fun q a b => h3 q a (b.trans ?_), fun V hV n v hv => ?_⟩
      · rw [Subgroup.index_comap]
        exact Subgroup.relIndex_dvd_index_of_normal U _
      obtain ⟨W, a, b, c⟩ : ∃ W, IsPlaceTrivialOnConstants k W ∧ W.comap (algebraMap M Ω) = V.comap (algebraMap M Ω) ∧ W.comap (algebraMap M' Ω) ∉ C' := by
        by_contra! d
        exact n ⟨⟨V, hV, rfl⟩, d⟩
      obtain ⟨g, u, g1, g2⟩ := exists_conj_inertia_of_same_place b v hv
      have : ι u ∈ h.ker := hk ▸ Subgroup.mem_sInf.2 fun U' hU' => hU'.2.2.2 W ((pl_base_change_iff W).2 a) c _ fun z o => by rw [ιe]; exact g2 z o
      have : ι v ∈ h.ker := hn g (ι u) (ι v) (fun z => by rw [ιe, ιe, g1]) this
      rw [hk] at this
      exact Subgroup.mem_sInf.1 this U hU
  refine ⟨C, ι, ⟨⟨c1, c2, c3, ha, fC⟩, hc.comp ιc, fun q => ?_, ke, ⟨ρ x, ρ y, fun o => hxy ?_⟩, ?_⟩, ιe⟩
  · obtain ⟨s, rfl⟩ := hs q
    exact ⟨ρ s, by rw [MonoidHom.comp_apply, e1]⟩
  · rw [← ke] at o
    rw [← hk]
    have o' : ι _ ∈ h.ker := o
    simpa only [map_mul, map_inv, e1] using o'
  · rw [hI]
    refine Set.ext fun H => exists_congr fun V => and_congr (pl_base_change_iff V) (iff_of_eq (congrArg (H = ·) (Set.ext fun q =>
      ⟨fun ⟨s, a, b⟩ => ⟨ρ s, fun z o => ?_, (congrArg h (e1 s)).trans b⟩, fun ⟨s, a, b⟩ => ⟨ι s, fun z o => ?_, b⟩⟩)))
    · rw [ρe]; exact a z o
    · rw [ιe]; exact a z o

theorem exists_finite_constants_cv_adjoin [CharZero k] [IsAlgClosed k'] [IsAlgClosed Ω] (t : Finset Ω) (cv : Cv (adjoin k' (t : Set Ω)) ∅) :
    ∃ L : IntermediateField k k', FiniteDimensional k L ∧ Cv (adjoin L (t : Set Ω)) ∅ := by
  obtain ⟨-, hd, -, ha, -⟩ := cv
  have h2 : Algebra.trdeg k' Ω = 1 := by rw [← trdeg_add_eq k' (adjoin k' (t : Set Ω)) (A := Ω), hd, trdeg_eq_zero, add_zero]
  have h1 : Algebra.trdeg k Ω = 1 := by
    rw [← h2, ← trdeg_add_eq k k' (A := Ω), trdeg_eq_zero (R := k) (A := k'), zero_add]
  let f := IsScalarTower.toAlgHom k k' Ω
  let L := (adjoin k (t : Set Ω)).comap f
  have h3 : Algebra.trdeg L Ω = 1 := by
    rw [← h2, ← trdeg_add_eq L k' (A := Ω), trdeg_eq_zero (R := L) (A := k'), zero_add]
  obtain ⟨u, hu, n⟩ : ∃ u ∈ t, Transcendental k' u := by
    by_contra! d
    have := isAlgebraic_adjoin (K := k') (S := (t : Set Ω)) fun x o => (not_not.1 (d x o)).isIntegral
    exact zero_ne_one (trdeg_eq_zero.symm.trans hd)
  obtain ⟨h4, h5⟩ := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h3 (adjoin L (t : Set Ω)) (subset_adjoin _ _ hu) fun o => n (o.tower_top k')
  have := finiteDimensional_adjoin_inf_algebraicClosure h1 t
  refine ⟨L, FiniteDimensional.of_injective ((f.comp L.val).codRestrict (adjoin k (t : Set Ω) ⊓ algebraicClosure k Ω).toSubalgebra fun z =>
    ⟨z.2, mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic z.1).algHom f)⟩).toLinearMap (RingHom.injective _), ⟨t, rfl⟩, h4, bot_unique fun z hz => ?_, h5, Set.finite_empty⟩
  have a := (IntermediateField.isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 hz)).tower_top k'
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k' z.1 (IsAlgClosed.degree_eq_one_of_irreducible k' (minpoly.irreducible a.isIntegral))
  have m : ∀ y ∈ adjoin L (t : Set Ω), y ∈ adjoin k (t : Set Ω) := fun y hy => by
    induction hy using adjoin_induction with
    | mem x hx => exact subset_adjoin k _ hx
    | algebraMap c => exact c.2
    | add x y _ _ h1 h2 => exact add_mem h1 h2
    | inv x _ h1 => exact inv_mem h1
    | mul x y _ _ h1 h2 => exact mul_mem h1 h2
  exact mem_bot.2 ⟨⟨c, show algebraMap k' Ω c ∈ _ from hc ▸ m _ z.2⟩, Subtype.ext hc⟩
end ProPGrothendieck.AbsoluteGenusZero
