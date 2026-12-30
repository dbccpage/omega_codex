import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.LinearMapsModInner
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LargestQuotientMain
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.AlgebraicSubextensionFinite
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeQuotientExamples.PuncturedLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ConstantsQuadraticExtension

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
section
variable {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω]
theorem exists_finite_separating_place (f : L.FG) (d : Algebra.trdeg K L = 1) (c : ValuationSubring L) : ∃ B : Finset L, ∀ V W : ValuationSubring Ω, IsPlaceTrivialOnConstants K V → IsPlaceTrivialOnConstants K W → W.comap (algebraMap L Ω) = c →
    (∀ x ∈ B, x.1 ∈ V ↔ x.1 ∈ W) → V.comap (algebraMap L Ω) = c := by
  classical
  by_cases h : ∃ W : ValuationSubring Ω, IsPlaceTrivialOnConstants K W ∧ W.comap (algebraMap L Ω) = c
  swap
  · exact ⟨∅, fun _ W _ a b => (h ⟨W, a, b⟩).elim⟩
  obtain ⟨U, u, e⟩ := h
  obtain ⟨x, hx⟩ : ∃ x : L, x.1 ∉ U := by_contra fun n => u.1 (valuationSubring_eq_top_of_isAlgebraic (A := L) U fun a => by_contra fun o => n ⟨a, o⟩)
  have n : Transcendental K x.1⁻¹ := fun a => hx (u.2 _ (IsAlgebraic.inv_iff.1 a))
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem ((klT (L := L)).symm.trans d) _ (mem_adjoin_simple_self K _) n).2
  have g := existsUnique_place_at_natCast n rfl (u := AdjoinSimple.gen K x.1⁻¹) rfl 0
  have T := klF (adjoin_simple_le_iff.2 (inv_mem x.2)) f (Set.Subsingleton.finite (fun _ a _ b => g.unique a b))
  have : ∀ b : ValuationSubring L, ∃ y : L, (y ∈ b ↔ y ∈ c) → b = c := fun b => by_contra fun o =>
    o ⟨0, fun _ => ValuationSubring.ext _ _ fun y => by_contra fun k => o ⟨y, fun l => (k l).elim⟩⟩
  choose y hy using this
  refine ⟨insert x (T.toFinset.image y), fun V W v _ a b => hy _ ((b _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem y ((T.mem_toFinset (a := V.comap (algebraMap L Ω))).2 ⟨fun z => v.2 _ (isAlgebraic_algebraMap z), fun o => hx ?_⟩)))).trans (by rw [← a]; rfl))⟩
  have k : x.1 ∈ V := by
    rw [Nat.cast_zero, sub_zero] at o
    exact inv_inv x.1 ▸ o
  exact (show x ∈ U.comap (algebraMap L Ω) from e.symm ▸ a ▸ (b x (Finset.mem_insert_self _ _)).1 k)
theorem exists_finite_detecting_comap_mem (f : L.FG) (d : Algebra.trdeg K L = 1) {C : Set (ValuationSubring L)} (c : C.Finite) : ∃ B : Finset Ω, adjoin K (B : Set Ω) = L ∧
    ∀ V W : ValuationSubring Ω, IsPlaceTrivialOnConstants K V → IsPlaceTrivialOnConstants K W → W.comap (algebraMap L Ω) ∈ C → (∀ x ∈ B, x ∈ V ↔ x ∈ W) → V.comap (algebraMap L Ω) ∈ C := by
  classical
  choose B hB using exists_finite_separating_place f d
  obtain ⟨A, hA⟩ := f
  refine ⟨A ∪ (c.toFinset.biUnion B).image Subtype.val, le_antisymm (adjoin_le_iff.2 fun x m => ?_) (hA.ge.trans (adjoin.mono _ _ _ (Finset.coe_subset.2 Finset.subset_union_left))), fun V W v w a b => ?_⟩
  · rcases Finset.mem_union.1 m with m | m
    · exact hA.le (subset_adjoin _ _ m)
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 m
      exact y.2
  · rwa [hB _ V W v w rfl fun x m => b _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨_, c.mem_toFinset.2 a, m⟩)))]
theorem exists_model_over_finite_extension (k : Type) [Field k] [Algebra k K] [Algebra.IsAlgebraic k K] [Algebra k Ω] [IsScalarTower k K Ω] (f : L.FG) (d : Algebra.trdeg K L = 1) {C : Set (ValuationSubring L)} (c : C.Finite) :
    ∃ (A : IntermediateField k Ω) (M : IntermediateField A Ω) (D : _), Module.Finite k A ∧ Cv M D ∧ adjoin K (M : Set Ω) = L ∧
      ∀ V : ValuationSubring Ω, IsPlaceTrivialOnConstants K V → (V.comap (algebraMap M Ω) ∈ D ↔ V.comap (algebraMap L Ω) ∈ C) := by
  obtain ⟨B, hB, hC⟩ := exists_finite_detecting_comap_mem f d c
  obtain ⟨A, le, al, a⟩ : ∃ A ≤ adjoin k (B : Set Ω), Algebra.IsAlgebraic k A ∧ ∀ x ∈ adjoin k (B : Set Ω), IsAlgebraic k x → x ∈ A := ⟨adjoin k (B : Set Ω) ⊓ algebraicClosure k Ω, inf_le_left,
    ⟨fun x => isAlgebraic_iff.2 (mem_algebraicClosure_iff.1 x.2.2)⟩, fun x u v => ⟨u, mem_algebraicClosure_iff.2 v⟩⟩
  obtain ⟨M, m⟩ : ∃ M : IntermediateField A Ω, M.restrictScalars k = adjoin k (B : Set Ω) := ⟨extendScalars le, rfl⟩
  have bm : ∀ x ∈ B, x ∈ M := fun x o => m.ge (subset_adjoin _ _ o)
  have ml : ∀ x ∈ M, x ∈ L := fun x o => (m.le.trans (adjoin_le_iff.2 fun y o => hB.le (subset_adjoin _ _ o) : _ ≤ L.restrictScalars k)) o
  have : Algebra.EssFiniteType k M := essFiniteType_iff.2 (show (M.restrictScalars k).FG from ⟨B, m.symm⟩)
  obtain ⟨x, xb, ht⟩ : ∃ x ∈ B, Transcendental K x := by
    by_contra! hn
    have : Algebra.IsAlgebraic K L := hB ▸ isAlgebraic_adjoin fun y o => (not_not.1 (hn y o) : IsAlgebraic _ _).isIntegral
    exact zero_ne_one (trdeg_eq_zero.symm.trans d)
  have t1 : Algebra.trdeg A Ω = 1 := by
    have e1 := trdeg_add_eq k A (A := Ω)
    have e2 := trdeg_add_eq k K (A := Ω)
    rw [trdeg_eq_zero (R := k), zero_add] at e1 e2
    rw [e1, ← e2, ← klT (L := L), d]
  obtain ⟨t2, t3⟩ := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem t1 M (bm x xb) fun o => ht ((o.restrictScalars k).tower_top K)
  let i : M →+* L := (algebraMap M Ω).codRestrict L fun x => ml x x.2
  refine ⟨A, M, (·.comap i) '' {b ∈ C | ∃ W : ValuationSubring Ω, IsPlaceTrivialOnConstants K W ∧ W.comap (algebraMap L Ω) = b}, finite_of_isAlgebraic_of_essFiniteType k A M, ⟨essFiniteType_iff.1 (.of_comp k A M), t2,
    bot_unique fun x u => ⟨⟨x, a _ (m.le x.2) ((isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 u)).restrictScalars k)⟩, rfl⟩, t3, (c.subset fun _ o => o.1).image _⟩,
    le_antisymm (adjoin_le_iff.2 ml) (hB.ge.trans (adjoin.mono _ _ _ bm)), fun V v => ⟨?_, fun o => ⟨_, ⟨o, V, v, rfl⟩, rfl⟩⟩⟩
  rintro ⟨_, ⟨o, W, w, rfl⟩, e⟩
  exact hC V W v w o fun x b => (SetLike.ext_iff.1 e ⟨x, bm x b⟩).symm
end
theorem modelOverFiniteExtension_of_reduction (gs : ProPGrothendieck.HyperbolicCurves.SubPadicGaloisFieldClass) (sm : ProPGrothendieck.HyperbolicCurves.TrivialCentraliserInfiniteImageUp) (xpg : ProPGrothendieck.HyperbolicCurves.XPg) : ProPGrothendieck.HyperbolicCurves.XSg := by
  intro p _ P k K Ω _ _ _ _ _ _ _ _ _ L _ C p2 pP sp f d c na hy
  let : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K Ω := .of_algebraMap_eq fun _ => rfl
  obtain ⟨A, M, D, fin, cv, eL, hD⟩ := exists_model_over_finite_extension k f d c
  have := cv.2.2.2.1
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have al : ∀ x : Ω, IsAlgebraic K x ↔ IsAlgebraic A x := fun x => ⟨fun o => (o.restrictScalars k).tower_top A, fun o => (o.restrictScalars k).tower_top K⟩
  have pl : ∀ V : ValuationSubring Ω, IsPlaceTrivialOnConstants K V ↔ IsPlaceTrivialOnConstants A V := fun V => by simp only [IsPlaceTrivialOnConstants, al]
  let i : M →+* L := (algebraMap M Ω).codRestrict L fun x => eL.le (subset_adjoin _ _ x.2)
  have fx : ∀ s : Ω ≃ₐ[M] Ω, (∀ a, s (algebraMap K Ω a) = algebraMap K Ω a) → ∀ x ∈ L, s x = x := fun s o x m =>
    (eL.ge.trans (adjoin_le_iff.2 fun y n => s.commutes ⟨y, n⟩ : _ ≤ (RingHom.eqLocusField s.toRingEquiv.toRingHom (.id Ω)).toIntermediateField o)) m
  obtain ⟨ρ, r1, r2, r0, -, r4⟩ := klR (L := M) (C := D) al i fun _ => rfl
  have r5 : Function.Surjective ρ := fun s => r4 s (fx s.1 fun a => (mem_Ge_iff_fixes_algebraic M _).1 s.2 _ ((al _).1 (isAlgebraic_algebraMap a)))
  have := compactSpace_Ge M
  have := compactSpace_Ge L
  have nu : ∀ {C D}, (∀ V : ValuationSubring Ω, IsPlaceTrivialOnConstants K V → (V.comap (algebraMap M Ω) ∈ D ↔ V.comap (algebraMap L Ω) ∈ C)) → ∀ t, ρ t ∈ MaxProPUnramifiedKernel M D p ↔ t ∈ NuS L C {p} := fun {C D} h t => by
    have r3 : ρ ⁻¹' klJ M D = klJ L C := Set.ext fun t => exists_congr fun V => by
      simp only [← pl, r0]
      exact and_congr_right fun v => and_congr_left' (h V v).not
    rw [klP, klE]
    exact ⟨klB ρ r1 r2 (by rw [ρ.range_eq_top.2 r5]; exact isOpen_univ) (fun x _ => r5 x) (fun _ u g => klS g.1 rfl u) r3.le le_rfl, klA ρ r1 r3.ge⟩
  obtain ⟨-, pm⟩ := xpg p A Ω M D p2 (vs_holds₂ p k A (fg_top_iff.2 inferInstance) sp) cv
    (let ⟨x, y, h⟩ := na; ⟨ρ x, ρ y, fun o => h ((nu hD _).1 (by simpa using o))⟩)
    (hy.imp (And.imp_right fun ⟨u, a, b, e⟩ => ⟨u, mt (al u).2 a, r5.forall.2 fun s m => (r0 s u).trans (b s ((nu hD s).1 m)), fun V v n => e V ((pl V).2 v) (mt (hD V ((pl V).2 v)).2 n)⟩)
      (Or.imp_left (And.imp_right fun n e => n (Subgroup.ext fun t => (nu hD t).symm.trans ((SetLike.ext_iff.1 e _).trans (nu (fun _ _ => Iff.rfl) t))))))
  have : IsScalarTower k M Ω := .of_algebraMap_eq fun _ => rfl
  let π : (Ω ≃ₐ[M] Ω) →* (K ≃ₐ[k] K) := (AlgEquiv.restrictNormalHom K).comp (.mk' (fun s => s.restrictScalars k) fun _ _ => rfl)
  let r : (Ω ≃ₐ[L] Ω) →* Ω ≃ₐ[M] Ω := .mk' (fun g => .ofRingEquiv (f := g.toRingEquiv) fun x => g.commutes (i x)) fun _ _ => rfl
  have er : ∀ t, (ρ t).1 = r t.1 := fun t => AlgEquiv.ext (r0 t)
  have kr : π.ker ≤ r.range := fun s m => ⟨.ofRingEquiv (f := s.toRingEquiv) fun x => fx s (fun a =>
    (AlgEquiv.restrictNormal_commutes (s.restrictScalars k) K a).symm.trans (congrArg _ (AlgEquiv.ext_iff.1 (show π s = 1 from m) a))) x x.2, rfl⟩
  have z := Subgroup.relIndex_eq_zero_of_le_right kr ((pm π.ker ⊤).2 (Group.isSolvable_of_isSolvable_injective (QuotientGroup.kerLift_injective π)))
  rw [← Subgroup.index_comap] at z
  intro U
  by_contra! n
  have := isGalois_of_isAlgClosed_of_charZero L
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  refine Subgroup.index_ne_zero_of_finite (H := U.toSubgroup) (Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.index_dvd_of_le fun s m => ?_))
  obtain ⟨t, tm, h⟩ := n s m
  rw [Subgroup.mem_comap, ← inv_mul_cancel_left t s, map_mul, map_inv]
  refine mul_mem (Subgroup.mem_sup_left (inv_mem (er ⟨t, tm⟩ ▸ (ρ ⟨t, tm⟩).2))) (Subgroup.mem_sup_right (Subgroup.subset_closure fun u o => ?_))
  obtain ⟨v, e⟩ := r5 ⟨u, o⟩
  obtain ⟨w, a, b⟩ := h v.1 v.2
  refine ⟨ρ w, (nu hD w).2 (Subgroup.mem_sInf.2 fun N ⟨n1, n2, n3, n4⟩ => Subgroup.mem_sInf.1 a N ⟨n1, n2, fun q x y => n3 q x y ▸ pP, n4⟩), ?_⟩
  rw [show u = r v.1 from (congrArg Subtype.val e).symm.trans (er v), Subgroup.coe_subtype, er, show w.1 = _ from b]
  simp only [map_mul, map_inv]
end ProPGrothendieck.HyperbolicCurves
