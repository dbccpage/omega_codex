import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.CuspsPreserved

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.CurvesBelowTowersStatements
theorem u2_fix {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (u : Ω ≃+* Ω) (h : ∀ a, u (algebraMap F Ω a) = algebraMap F Ω a) {S : Set Ω} (hS : ∀ y ∈ S, u y = y) : ∀ y ∈ adjoin F S, u y = y :=
  fun _ m => (adjoin_le_iff (T := (RingHom.eqLocusField u.toRingHom (.id Ω)).toIntermediateField h)).2 hS m
variable {K Ω Ω' : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra Ω Ω'] [IsAlgClosed Ω'] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω]
  {C : Set (ValuationSubring L)} {F : IntermediateField K Ω} {J : Ω →+* Ω'} {M : IntermediateField F Ω'} {D : Set (ValuationSubring M)} (pu : IsGenericPuncture L C F J M D)
include pu
omit [CharZero K] [IsAlgClosed Ω'] in
theorem isAlgebraic_iff_exists_algebraMap_eq₂ (y : Ω') : IsAlgebraic F y ↔ ∃ z, algebraMap Ω Ω' z = y :=
  have := hs_alg pu.1
  ⟨fun h => AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ (h.tower_top Ω), by rintro ⟨z, rfl⟩; exact (Algebra.IsAlgebraic.isAlgebraic (R := F) z).algebraMap⟩
omit [CharZero K] [IsAlgClosed Ω'] in
theorem isPlace_iff_ne_top_and_algebraMap_mem (V : ValuationSubring Ω') : IsPlaceTrivialOnConstants F V ↔ V ≠ ⊤ ∧ ∀ z, algebraMap Ω Ω' z ∈ V := by
  simp [IsPlaceTrivialOnConstants, isAlgebraic_iff_exists_algebraMap_eq₂ pu]
omit [CharZero K] [IsAlgClosed Ω'] in
theorem u2_ge : (∀ u : ProPGrothendieck.Ge M, (∀ z, u.1 (algebraMap Ω Ω' z) = algebraMap Ω Ω' z) ∧ ∀ f ∈ L, u.1 (J f) = J f) ∧
    ∀ u : Ω' ≃+* Ω', (∀ z, u (algebraMap Ω Ω' z) = algebraMap Ω Ω' z) → (∀ f ∈ L, u (J f) = J f) → ∃ g : ProPGrothendieck.Ge M, ∀ y, g.1 y = u y :=
  ⟨fun u => ⟨fun z => (hs_mem _).1 u.2 _ ((isAlgebraic_iff_exists_algebraMap_eq₂ pu _).2 ⟨z, rfl⟩), fun f m => u.1.commutes ⟨_, pu.2.2.1.ge (subset_adjoin _ _ ⟨f, m, rfl⟩)⟩⟩, fun u a b =>
    ⟨⟨.ofRingEquiv (f := u) fun y => u2_fix (F := F) u (fun c => a c) (by rintro _ ⟨f, m, rfl⟩; exact b f m) _ (pu.2.2.1.le y.2), (hs_mem _).2 fun y m => by
      obtain ⟨z, rfl⟩ := (isAlgebraic_iff_exists_algebraMap_eq₂ pu y).1 m
      exact a z⟩, fun _ => rfl⟩⟩
omit [CharZero K] [IsAlgClosed Ω'] in
theorem u2_bas (d : Algebra.trdeg K L = 1) : Algebra.trdeg (algebraicClosure K Ω) Ω = 1 ∧ Algebra.trdeg Ω Ω' = 1 ∧
    ∃ x ∈ L, Algebra.IsAlgebraic (algebraicClosure K Ω)⟮x⟯ Ω ∧ Transcendental Ω (J x) := by
  have := hs_alg pu.1
  have := pu.2.2.2.2.1
  have h1 : Algebra.trdeg (algebraicClosure K Ω) Ω = 1 := by rw [← d, hs_tr, ← trdeg_add_eq K (algebraicClosure K Ω), trdeg_eq_zero (R := K), zero_add]
  refine ⟨h1, by rw [← pu.2.2.2.1, hs_tr, ← trdeg_add_eq F Ω, trdeg_eq_zero (R := F), zero_add], ?_⟩
  obtain ⟨x, m, ht⟩ : ∃ x ∈ L, Transcendental F (J x) := by
    by_contra hn
    have : Algebra.IsAlgebraic F M := pu.2.2.1 ▸ isAlgebraic_adjoin (by
      rintro _ ⟨w, hw, rfl⟩
      exact (not_not.1 fun h => hn ⟨w, hw, h⟩ : IsAlgebraic _ _).isIntegral)
    exact zero_ne_one (trdeg_eq_zero.symm.trans pu.2.2.2.1)
  exact ⟨x, m, AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one h1 x fun o => ht ((isAlgebraic_iff_exists_algebraMap_eq₂ pu _).2 ⟨x, (pu.2.1 x ((isAlgebraic_algebraicClosure_iff_base x).1 o)).symm⟩), ht.extendScalars Ω⟩
theorem mem_inertiaClosure_of_fixes_second_copy {p : ℕ} [Fact p.Prime] (p2 : p ≠ 2) (ι : Ω →+* PadicAlgCl p) (f : L.FG) (d : Algebra.trdeg K L = 1) (c : C.Finite) (u : ProPGrothendieck.Ge M) (hu : ∀ z, u.1 (J z) = J z) :
    u ∈ primeSetResidualKernel {p} {δ : ProPGrothendieck.Ge M | ∃ V, IsPlaceTrivialOnConstants F V ∧ ¬ (V.comap J ≠ ⊤ ∧ (V.comap J).comap (algebraMap L Ω) ∈ C) ∧ ∀ y ∈ V, V.valuation (δ.1 y - y) < 1} := by
  classical
  obtain ⟨h1, h2, x, xL, ha, ht⟩ := u2_bas pu d
  let k := algebraicClosure K Ω
  have : CharZero Ω := ι.charZero
  have : CharZero k := algebraRat.charZero _
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  have jc : ∀ a : k, J a = algebraMap Ω Ω' a := fun a => pu.2.1 _ (mem_algebraicClosure_iff.1 a.2)
  obtain ⟨_, -, cv, -⟩ := exists_curve_over_closed_constants (p := p) f d c
  have := cv.2.2.2.1
  let N := adjoin Ω (J '' GeometricFunctionField L)
  have jN : ∀ z ∈ L, J z ∈ N := fun z m => subset_adjoin _ _ ⟨z, subset_adjoin _ _ m, rfl⟩
  have fN : N.FG := by
    obtain ⟨t, e⟩ := cv.1
    refine ⟨t.image J, le_antisymm (adjoin.mono _ _ _ (by rw [Finset.coe_image]; exact Set.image_mono (e ▸ subset_adjoin _ _))) (adjoin_le_iff.2 ?_)⟩
    rintro _ ⟨z, m, rfl⟩
    exact (adjoin_le_iff (T := ((adjoin Ω (t.image J : Set Ω')).toSubfield.comap J).toIntermediateField fun a : k => show J a ∈ adjoin Ω (t.image J : Set Ω') from jc a ▸ IntermediateField.algebraMap_mem _ _)).2
      (fun y o => subset_adjoin _ _ (Finset.mem_image_of_mem J o)) (e.ge m)
  obtain ⟨a1, a2⟩ := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h2 N (jN x xL) ht
  let j : L →+* N := (J.comp (algebraMap L Ω)).codRestrict N fun z => jN z z.2
  have tp : ∀ V : ValuationSubring Ω, V.comap (algebraMap L Ω) ≠ ⊤ ↔ V ≠ ⊤ := fun V =>
    not_congr ⟨fun e => valuationSubring_eq_top_of_isAlgebraic (A := L) _ fun a => e.ge (ValuationSubring.mem_top a), by rintro rfl; rfl⟩
  have f1 := u2_fin h1 cv.1 (geometricFunctionFieldInclusion L) c
  obtain ⟨G, _, _, _, _, g, g1, g2, g3⟩ := mvQ (nuS_normal₂ (C := {W | (∀ a, algebraMap k (GeometricFunctionField L) a ∈ W) ∧ W.comap (geometricFunctionFieldInclusion L) ≠ ⊤ ∧ W.comap (geometricFunctionFieldInclusion L) ∈ C}) {p})
    (by rw [NuS, Subgroup.coe_sInf]; exact isClosed_biInter fun U u => U.isClosed_of_isOpen u.2.1)
  obtain ⟨h, ⟨-, -, -, hk⟩, hh⟩ := groupInvariantUnderConstantChange_holds p k Ω G (GeometricFunctionField L) _ g p2 ⟨ι.comp (algebraMap k Ω)⟩ ⟨⟨cv.1, cv.2.1, cv.2.2.1, this, f1⟩, g1, g2, g3.trans (proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ Fact.out)⟩ Ω Ω' (algebraMap k Ω) J N _ ⟨ι⟩ jc rfl
    ⟨fN, a1, eq_bot_of_isAlgClosed_of_isAlgebraic _, a2, u2_fin h2 fN j c⟩ fun V v => ⟨fun ⟨_, a, b⟩ => ⟨(tp _).1 a, fun c => show J c ∈ V from jc c ▸ v.2 _ (isAlgebraic_algebraMap _), a, b⟩,
      fun ⟨_, _, a, b⟩ => ⟨fun c => v.2 _ (isAlgebraic_algebraMap c), a, b⟩⟩
  have le : M ≤ N.restrictScalars F := pu.2.2.1 ▸ adjoin_le_iff.2 (by rintro _ ⟨z, m, rfl⟩; exact jN z m)
  have al : ∀ y : Ω', IsAlgebraic Ω y ↔ IsAlgebraic F y := fun y => ⟨fun o => (isAlgebraic_iff_exists_algebraMap_eq₂ pu y).2 (AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ o), (·.tower_top Ω)⟩
  obtain ⟨ρ, r1, -, r0, -, r4⟩ := klR (L := M) (C := D) (M := N) al ((algebraMap M Ω').codRestrict N fun z => le z.2) fun _ => rfl
  obtain ⟨u, rfl⟩ := r4 u (u2_fix u.1.toRingEquiv ((u2_ge pu).1 u).1 (by rintro _ ⟨z, -, rfl⟩; exact hu z))
  obtain ⟨v, e1, e2⟩ := hh u
  obtain rfl : v = 1 := Subtype.ext (AlgEquiv.ext fun z => J.injective (by rw [← e1, ← r0, hu]; rfl))
  refine klA ρ r1 ?_ ((hk.trans (klP p)).le (e2.symm.trans (map_one g)))
  exact (fun δ ⟨V, a, b, e⟩ => ⟨V, ⟨a.1, fun y o => a.2 y ((al y).2 o)⟩, fun o => b ⟨fun c => a.2 _ (isAlgebraic_algebraMap c), (tp _).2 o.1, o.2⟩, fun y m => r0 δ y ▸ e y m⟩)
theorem places_over_genericPoint_conjugate (d : Algebra.trdeg K L = 1) {V W : ValuationSubring Ω'} (v : IsPlaceTrivialOnConstants F V) (w : IsPlaceTrivialOnConstants F W) (hV : ∀ f ∈ L, V.valuation (J f - algebraMap Ω Ω' f) < 1)
    (hW : ∀ f ∈ L, W.valuation (J f - algebraMap Ω Ω' f) < 1) : ∃ u : ProPGrothendieck.Ge M, ∀ y, u.1 y ∈ W ↔ y ∈ V := by
  obtain ⟨h1, h2, x, xL, ha, ht⟩ := u2_bas pu d
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  rw [isPlace_iff_ne_top_and_algebraMap_mem pu] at v w
  have n : Transcendental Ω (J x - algebraMap Ω Ω' x) := fun o => ht (by simpa using o.add (isAlgebraic_algebraMap x))
  have n0 : J x - algebraMap Ω Ω' x ≠ 0 := fun o => n (o ▸ isAlgebraic_zero)
  generalize hπ : J x - algebraMap Ω Ω' x = π at n n0
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h2 _ (mem_adjoin_simple_self _ _) n).2
  have : CharZero Ω⟮π⟯ := algebraRat.charZero _
  have := (isGalois_and_compactSpace_of_isAlgClosed Ω⟮π⟯ Ω').1
  have k : ∀ V : ValuationSubring Ω', V.valuation π < 1 → (AdjoinSimple.gen Ω π - (0 : ℕ))⁻¹ ∉ V.comap (algebraMap _ Ω') := fun V l => by
    rw [Nat.cast_zero, sub_zero]; exact ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V _).1 l).resolve_left n0
  obtain ⟨g, hg⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := Ω⟮π⟯) V W ((existsUnique_place_at_natCast n rfl (u := AdjoinSimple.gen Ω π) rfl 0).unique ⟨v.2, k V (hπ ▸ hV x xL)⟩ ⟨w.2, k W (hπ ▸ hW x xL)⟩)
  have g1 : ∀ z, g (algebraMap Ω Ω' z) = algebraMap Ω Ω' z := fun z => g.commutes (algebraMap Ω _ z)
  obtain ⟨r, -, hr⟩ := AbsoluteGenusZero.exists_continuous_restriction_hom (M := (algebraicClosure K Ω)⟮x⟯) ((J.comp (algebraMap _ Ω)).codRestrict Ω⟮π⟯ fun z =>
    (adjoin_simple_le_iff (K := (Ω⟮π⟯.toSubfield.comap J).toIntermediateField fun a : algebraicClosure K Ω => show J a ∈ Ω⟮π⟯ from pu.2.1 _ (mem_algebraicClosure_iff.1 a.2) ▸ IntermediateField.algebraMap_mem _ _)).2
      (show J x ∈ Ω⟮π⟯ by rw [sub_eq_iff_eq_add.1 hπ]; exact add_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _)) z.2) J fun _ => rfl
  have tp : W.comap J = ⊤ := valuationSubring_eq_top_of_isAlgebraic (A := L) _ fun a => by simpa using add_mem ((W.valuation_le_one_iff _).1 (hW a a.2).le) (w.2 a)
  obtain ⟨u, hu⟩ := (u2_ge pu).2 g g1 fun f m => by
    have a : W.valuation (g (J f) - algebraMap Ω Ω' f) < 1 := by
      rw [← g1, ← map_sub, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_inv₀, hg, map_eq_zero]; exact (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V _).1 (hV f m)
    have := W.valuation.map_sub_lt a (hW f m)
    rw [sub_sub_sub_cancel_right, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂] at this
    refine sub_eq_zero.1 (this.resolve_right fun o => o ?_)
    rw [← hr, ← map_sub, ← map_inv₀]
    exact tp.ge trivial
  exact ⟨u, fun y => hu y ▸ hg y⟩
end ProPGrothendieck.HyperbolicCurves
