import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.TowerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.GeometricAutomorphism.FiniteModel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.Tripod.Places
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.TripodAutomorphisms.SixMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part07

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
variable {K A Ω : Type} [Field K] [CharZero K] [Field A] [CharZero A] [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsAlgClosed Ω]
theorem actsByInnerAutomorphism_iff_change_constants {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] {M : IntermediateField A Ω} [Algebra.IsAlgebraic M Ω] {C : Set (ValuationSubring L)} {D : Set (ValuationSubring M)}
    (al : ∀ x : Ω, IsAlgebraic K x ↔ IsAlgebraic A x) (m3 : ∀ x ∈ M, x ∈ L) (m4 : L ≤ adjoin K M) (m7 : ∀ V, ProPGrothendieck.IsPlaceTrivialOnConstants K V → (V.comap (algebraMap M Ω) ∈ D ↔ V.comap (algebraMap L Ω) ∈ C)) (P : Set ℕ) :
    ((∃ x y : ProPGrothendieck.Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C P) → ∃ x y : ProPGrothendieck.Ge M, x * y * x⁻¹ * y⁻¹ ∉ NuS M D P) ∧
      ∀ (s : Ω ≃ₐ[L] Ω) (r : Ω ≃ₐ[M] Ω), (∀ x, r x = s x) → (ActsByInnerAutomorphism P L C s ↔ ActsByInnerAutomorphism P M D r) := by
  have := compactSpace_Ge L
  have := compactSpace_Ge M
  have nL := Ge_normal₃ L
  obtain ⟨ρ, r1, r2, r0, r3, r4⟩ := klR (L := M) (C := D) (M := L) al ((algebraMap M Ω).codRestrict L fun x => m3 x x.2) fun _ => rfl
  replace r3 : ρ ⁻¹' klJ M D = klJ L C := r3.trans (Set.ext fun u => exists_congr fun V => and_congr_right fun v => and_congr_left' (not_congr (m7 V v)))
  have r5 : Function.Surjective ρ := fun g => r4 g fun x m => (adjoin_le_iff.2 fun z w => g.1.commutes ⟨z, w⟩ : adjoin K (M : Set Ω) ≤
    (RingHom.eqLocusField (g.1 : Ω →+* Ω) (.id Ω)).toIntermediateField fun c : K => (hs_mem _).1 g.2 _ ((al _).1 (isAlgebraic_algebraMap c))) (m4 m)
  have nu : ∀ u, ρ u ∈ NuS M D P ↔ u ∈ NuS L C P := fun u => by
    rw [klE, klE]
    exact ⟨klB ρ r1 r2 (by rw [ρ.range_eq_top.2 r5]; exact isOpen_univ) (fun x _ => r5 x) (fun _ u g => klS g.1 rfl u) r3.le le_rfl, klA ρ r1 r3.ge⟩
  refine ⟨fun ⟨x, y, ab⟩ => ⟨ρ x, ρ y, fun o => ab ((nu _).1 (by simpa using o))⟩, fun s r e => ?_⟩
  have k : ∀ t u : ProPGrothendieck.Ge L, (t.1 * s * u.1 * (t.1 * s)⁻¹ * u.1⁻¹ ∈ (NuS L C P).map (ProPGrothendieck.Ge L).subtype ↔
      (ρ t).1 * r * (ρ u).1 * ((ρ t).1 * r)⁻¹ * (ρ u).1⁻¹ ∈ (NuS M D P).map (ProPGrothendieck.Ge M).subtype) := fun t u => by
    let n : ProPGrothendieck.Ge L := ⟨_, mul_mem (nL.conj_mem _ u.2 (t.1 * s)) (inv_mem u.2)⟩
    have n3 : n.1 * u.1 * (t.1 * s) = t.1 * s * u.1 := by simp only [n]; group
    have : (ρ n).1 * (ρ u).1 * ((ρ t).1 * r) = (ρ t).1 * r * (ρ u).1 := AlgEquiv.ext fun x => by
      simpa only [AlgEquiv.mul_apply, r0, e] using DFunLike.congr_fun n3 x
    rw [← this, mul_inv_cancel_right, mul_inv_cancel_right]
    exact (Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge L).subtype_injective (x := n)).trans ((nu n).symm.trans (Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge M).subtype_injective).symm)
  refine ⟨fun ⟨t, a, b⟩ => ⟨_, (ρ ⟨t, a⟩).2, fun u c => ?_⟩, fun ⟨t, a, b⟩ => ?_⟩
  · obtain ⟨w, q⟩ := r5 ⟨u, c⟩
    obtain rfl : (ρ w).1 = u := congrArg Subtype.val q
    exact (k ⟨t, a⟩ w).1 (b _ w.2)
  · obtain ⟨w, q⟩ := r5 ⟨t, a⟩
    obtain rfl : (ρ w).1 = t := congrArg Subtype.val q
    exact ⟨_, w.2, fun u c => (k w ⟨u, c⟩).2 (b _ (ρ _).2)⟩
omit [CharZero K] [IsAlgClosed Ω] in
theorem isThreePointSet_of_transcendental {t : Ω} (n : Transcendental K t) : IsThreePointSet (K := K) t (tripodPlaces K t) := ⟨n, fun V v => ⟨valuation_mul_one_sub_eq_one_of_notMem_tripodPlaces n v, fun o w =>
  w.2.elim (· (mem_and_inv_mem_of_valuation_eq_one₂ (valuation_mul_one_sub_eq_one_iff.1 o).1).2) (·.elim (· ((inv_inv t).symm ▸ (mem_and_inv_mem_of_valuation_eq_one₂ (valuation_mul_one_sub_eq_one_iff.1 o).1).1 :)) (· (mem_and_inv_mem_of_valuation_eq_one₂ (valuation_mul_one_sub_eq_one_iff.1 o).2).2))⟩⟩
theorem actsByInnerAutomorphism_tripod_iff [Algebra A K] [IsScalarTower A K Ω] [Algebra.IsAlgebraic A K] {t : Ω} (n : Transcendental A t) [Algebra.IsAlgebraic K⟮t⟯ Ω] [Algebra.IsAlgebraic A⟮t⟯ Ω] (P : Set ℕ)
    (s : Ω ≃ₐ[K⟮t⟯] Ω) (r : Ω ≃ₐ[A⟮t⟯] Ω) (e : ∀ x, r x = s x) : ActsByInnerAutomorphism P _ (tripodPlaces K t) s ↔ ActsByInnerAutomorphism P _ (tripodPlaces A t) r := by
  have h : A⟮t⟯ ≤ K⟮t⟯.restrictScalars A := adjoin_simple_le_iff.2 (mem_adjoin_simple_self K t)
  have n' : Transcendental K t := fun o => n (o.restrictScalars A)
  refine (actsByInnerAutomorphism_iff_change_constants (isAlgebraic_iff_of_constantExtension A K) (fun x o => h o) (adjoin.mono _ _ _ (subset_adjoin A _)) (fun V v => not_iff_not.1 ?_) P).2 s r e
  exact ((isThreePointSet_of_transcendental n).2 V ⟨v.1, fun x o => v.2 x (o.tower_top K)⟩).trans ((isThreePointSet_of_transcendental n').2 V v).symm
omit [CharZero A] in
theorem exists_curve_model_over_subfield {p : ℕ} [Fact p.Prime] [Algebra A K] [IsScalarTower A K Ω] [Algebra.IsAlgebraic A K] (sp : IsSubPadic p A) {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω]
    {C : Set (ValuationSubring L)} (f : L.FG) (d : Algebra.trdeg K L = 1) (c : C.Finite) {t : Ω} (t1 : t ∈ L) [Algebra.IsAlgebraic A⟮t⟯ Ω] :
    ∃ (B : Type) (_ : Field B) (_ : Algebra A B) (_ : Algebra B Ω) (_ : IsScalarTower A B Ω) (M : IntermediateField B Ω) (D : Set (ValuationSubring M)), Algebra.IsAlgebraic A B ∧ IsSubPadic p B ∧ Cv M D ∧ t ∈ M ∧
      (∀ x ∈ M, x ∈ L) ∧ L ≤ adjoin K M ∧ ∀ V, ProPGrothendieck.IsPlaceTrivialOnConstants K V → (V.comap (algebraMap M Ω) ∈ D ↔ V.comap (algebraMap L Ω) ∈ C) := by
  have tr : Algebra.trdeg A Ω = 1 := by rw [← trdeg_add_eq A K, trdeg_eq_zero, zero_add, ← hs_tr L, d]
  obtain ⟨M₀, D, m1, m2, m3, m4, m5, -, m7⟩ := fg_mod (k := A) f d c t1
  have aM := hs_alg m2
  obtain ⟨F, _, _, sF, ⟨ι⟩⟩ := OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p A M₀ sp (fg_top_iff.2 (essFiniteType_iff.2 m1))
  obtain ⟨B, le, al, a⟩ : ∃ B ≤ M₀, Algebra.IsAlgebraic A B ∧ ∀ x ∈ M₀, IsAlgebraic A x → x ∈ B := ⟨M₀ ⊓ algebraicClosure A Ω, inf_le_left,
    ⟨fun x => isAlgebraic_iff.2 (mem_algebraicClosure_iff.1 x.2.2)⟩, fun x u v => ⟨u, mem_algebraicClosure_iff.2 v⟩⟩
  have sB : IsSubPadic p B := ⟨F, _, _, sF, ⟨ι.comp (inclusion le : B →+* M₀)⟩⟩
  obtain ⟨M, rfl⟩ : ∃ M : IntermediateField B Ω, M.restrictScalars A = M₀ := ⟨extendScalars le, rfl⟩
  have aM' : Algebra.IsAlgebraic M Ω := aM
  have : Algebra.EssFiniteType A M := essFiniteType_iff.2 m1
  exact ⟨B, _, _, _, inferInstance, M, D, al, sB, ⟨essFiniteType_iff.1 (.of_comp A B M), by rw [hs_tr, ← tr, ← trdeg_add_eq A B, trdeg_eq_zero (R := A), zero_add],
    bot_unique fun x u => ⟨⟨x, a _ x.2 ((isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 u)).restrictScalars A)⟩, rfl⟩, aM', m5⟩, m2 (mem_adjoin_simple_self A t), m3, m4, m7⟩
theorem hasInfiniteOuterImage_of_tripod (ft : FT) {p : ℕ} [Fact p.Prime] {P : Set ℕ} {k : Type} [Field k] [Algebra k K] [Algebra.IsAlgebraic k K] (sp : IsSubPadic p k) {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω]
    {C : Set (ValuationSubring L)} (p2 : p ≠ 2) (hP : P = {p} ∨ P = Set.univ) (f : L.FG) (d : Algebra.trdeg K L = 1) (c : C.Finite) (na : ∃ x y : ProPGrothendieck.Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p})
    {t : Ω} (t1 : t ∈ L) (t2 : Transcendental K t) (i : HasInfiniteOuterImage₂ P K⟮t⟯ (tripodPlaces K t)) : HasInfiniteOuterImage₂ P L C := fun U => by
  by_contra! ni
  obtain ⟨_, _⟩ : ∃ _ : Algebra k Ω, IsScalarTower k K Ω := let _ : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra; ⟨_, .of_algebraMap_eq fun _ => rfl⟩
  have : CharZero k := (algebraMap k K).charZero
  have tK := (hs_tr L).symm.trans d
  have tr : Algebra.trdeg k Ω = 1 := by rw [← trdeg_add_eq k K, trdeg_eq_zero, zero_add, tK]
  have t4 : Transcendental k t := fun o => t2 (o.tower_top K)
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem tr _ (mem_adjoin_simple_self k t) t4).2
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem tK _ (mem_adjoin_simple_self K t) t2).2
  obtain ⟨A, _, _, _, _, M, D, _, sA, cv, m2, m3, m4, m7⟩ := exists_curve_model_over_subfield sp f d c t1
  have := cv.2.2.2.1
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap k A).injective
  have ak : ∀ x : Ω, IsAlgebraic K x ↔ IsAlgebraic A x := fun x => (isAlgebraic_iff_of_constantExtension k K x).trans (isAlgebraic_iff_of_constantExtension k A x).symm
  have t3 : Transcendental A t := fun o => t2 ((ak t).2 o)
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem ((hs_tr M).symm.trans cv.2.1) _ (mem_adjoin_simple_self A t) t3).2
  obtain ⟨B, hB⟩ := hs_fin (U.isOpen.mem_nhds U.one_mem)
  obtain ⟨W, o, w⟩ := klO (L := K⟮t⟯) (fg_sup f (fg_adjoin_of_finite B.finite_toSet))
  obtain ⟨s, m, e⟩ := i ⟨W, o⟩
  have fL : ∀ x ∈ L, s x = x := fun x h => w s m x ((le_sup_left : L ≤ _) h)
  have tM : A⟮t⟯ ≤ M := adjoin_simple_le_iff.2 m2
  have tL : k⟮t⟯ ≤ L.restrictScalars k := adjoin_simple_le_iff.2 t1
  obtain ⟨s1, e1⟩ : ∃ r : Ω ≃ₐ[L] Ω, ∀ x, r x = s x := ⟨hsU s fL, fun _ => rfl⟩
  obtain ⟨s2, e2⟩ : ∃ r : Ω ≃ₐ[M] Ω, ∀ x, r x = s x := ⟨.ofRingEquiv (f := s.toRingEquiv) fun z => fL z (m3 z z.2), fun _ => rfl⟩
  obtain ⟨s3, e3⟩ : ∃ r : Ω ≃ₐ[A⟮t⟯] Ω, ∀ x, r x = s x := ⟨.ofRingEquiv (f := s.toRingEquiv) fun z => fL z (m3 z (tM z.2)), fun _ => rfl⟩
  obtain ⟨s4, e4⟩ : ∃ r : Ω ≃ₐ[k⟮t⟯] Ω, ∀ x, r x = s x := ⟨.ofRingEquiv (f := s.toRingEquiv) fun z => fL z (tL z.2), fun _ => rfl⟩
  have i1 : ActsByInnerAutomorphism P L C s1 := ni _ (hB _ fun x h => (e1 x).trans (w s m x ((le_sup_right : adjoin K (B : Set Ω) ≤ _) (subset_adjoin _ _ h))))
  have i2 := (ft p P A Ω M D s2 p2 hP ⟨A, _, Algebra.id A, inferInstance, sA⟩ cv ((actsByInnerAutomorphism_iff_change_constants ak m3 m4 m7 _).1 na) (((actsByInnerAutomorphism_iff_change_constants ak m3 m4 m7 P).2 s1 s2 fun x => (e2 x).trans (e1 x).symm).1 i1)).1 t _
    s3 (isThreePointSet_of_transcendental t3) fun x _ => (e3 x).trans (e2 x).symm
  obtain ⟨g, g1, g2⟩ := (actsByInnerAutomorphism_tripod_iff t4 P s s4 e4).2 ((actsByInnerAutomorphism_tripod_iff t4 P s3 s4 fun x => (e4 x).trans (e3 x).symm).1 i2)
  obtain ⟨u, u1, u2⟩ := e g g1
  exact u2 (g2 u u1)
end ProPGrothendieck.HyperbolicCurves
