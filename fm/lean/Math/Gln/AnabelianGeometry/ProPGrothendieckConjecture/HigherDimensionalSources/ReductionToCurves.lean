import Gln.AnabelianGeometry.ProPGrothendieckConjecture.TopPowerWeightStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.NearCanonicalTheorem
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LevelMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources

noncomputable section
namespace ProPGrothendieck.HigherDimensionalSources
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
variable (Q) in
def IsTopFGTorsionFreeGroupCondition : Prop := (∃ s : Finset Q, (Subgroup.closure (s : Set Q)).topologicalClosure = ⊤) ∧ (∀ d : Q, IsOfFinOrder d → d = 1) ∧ ∃ x y : Q, x * y ≠ y * x
theorem exists_noncommutative_pGroup : ∃ (P : Type) (_ : Group P) (_ : Finite P), IsPGroup p P ∧ ∃ x y : P, x * y ≠ y * x := by
  classical
  refine ⟨RegularWreathProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod p)), inferInstance, inferInstance,
    IsPGroup.of_card (n := p + 1) (by simp [RegularWreathProduct.card, pow_succ]), ⟨Pi.mulSingle 1 (.ofAdd 1), 1⟩, ⟨1, .ofAdd 1⟩, fun e => ?_⟩
  simpa [Pi.mulSingle_apply] using congrFun (congrArg RegularWreathProduct.left e) 1
variable {p} [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
theorem gq_of_sf (h2 : p ≠ 2) (hP : ProP p Q) {g : ℕ} {a b : Fin g → Q} (h : IsProPSurfaceGroup p a b) : IsTopFGTorsionFreeGroupCondition Q := by
  classical
  obtain ⟨P, _, _, c, x, y, n⟩ := exists_noncommutative_pGroup p
  have := h.1
  obtain ⟨t, ⟨-, t2, -⟩, -⟩ := h.2.2 P c (fun i => if (i : ℕ) = 0 then x else y) 1 (by simp [rel])
  exact ⟨ClosedSurfaceTowers.CompleteCurveRecognition.as_fg hP (isProPSurfaceGroup_surfaceSystem_top h), tf_holds₂ p Q (tp a) (tp b) ⟨h2, hP, isProPSurfaceGroup_surfaceSystem_top h⟩, a ⟨0, by omega⟩, a ⟨1, by omega⟩, fun e => n (by
    simpa [show ∀ i, t (a i) = _ from congrFun t2] using congrArg t e)⟩
theorem gq_of_fe (h2 : p ≠ 2) (hP : ProP p Q) {r : ℕ} {a : Fin r → Q} (h : IsFreeProPOn₃ p a) : IsTopFGTorsionFreeGroupCondition Q := by
  classical
  obtain ⟨P, _, _, c, x, y, n⟩ := exists_noncommutative_pGroup p
  have := h.1
  obtain ⟨t, ⟨-, t2⟩, -⟩ := h.2 P c fun i => if (i : ℕ) = 0 then x else y
  obtain ⟨s1, s2, -⟩ := FreeGroupTowers.allFreeProPSchreier_holds p Q r ⟨h2, hP, h.1, tp a, fun P _ _ c α => by
    obtain ⟨u, ⟨u1, u2⟩, u3⟩ := h.2 P c α
    refine ⟨u.comp (⊤ : Subgroup Q).subtype, ⟨u1.comp_continuous continuous_subtype_val, congrFun u2⟩, fun v ⟨v1, v2⟩ => ?_⟩
    rw [← u3 (v.comp ((MonoidHom.id Q).codRestrict ⊤ fun _ => trivial)) ⟨v1.comp_continuous (continuous_id.subtype_mk _), funext v2⟩]
    rfl⟩
  exact ⟨s2, s1, a ⟨0, by omega⟩, a ⟨1, by omega⟩, fun e => n (by simpa [show ∀ i, t (a i) = _ from congrFun t2] using congrArg t e)⟩
end

theorem varietyExtensionTheorem_of_curve_case (st : ST) (fr : FrattiniOfOpenIsOpen) (S : ∀ (p : ℕ) [Fact p.Prime] (K Q E : Type) [Field K] [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E],
    (Q →* E) → (E → ℤ_[p]) → Prop)
    (hS : ∀ (p : ℕ) [Fact p.Prime] (K Q E : Type) [Field K] [CharZero K] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
      [TotallyDisconnectedSpace Q] [T2Space Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] (j : Q →* E) (χ : E → ℤ_[p]), p ≠ 2 →
      (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → S p K Q E j χ → IsSubPadic p K ∧ IsTopFGTorsionFreeGroupCondition Q ∧ ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
        (L : IntermediateField K Ω) C (φ : (Ω ≃ₐ[L] Ω) →* E), Cv L C → Continuous j → Function.Injective j → j.range.Normal → Continuous φ →
        j.range ⊔ φ.range = ⊤ → j.range.comap φ = Ge L → IsOpen (φ.range : Set E) → (∀ s ∈ MaxProPUnramifiedKernel L C p, φ s.1 = 1) →
        (∀ s, χ (φ s) = (cyclotomicCharacter Ω p s.toRingEquiv : ℤ_[p]ˣ)) → ∃ M ≤ L, Algebra.trdeg K M = 1 ∧ ∃ (D : Set (ValuationSubring M))
          (i : (Ω ≃ₐ[M] Ω) →* E), D.Finite ∧ Function.Surjective i ∧ j.range.comap i = Ge M ∧ i.ker = (MaxProPUnramifiedKernel M D p).map (Ge M).subtype ∧
          ∀ (s : Ω ≃ₐ[L] Ω) (t : Ω ≃ₐ[M] Ω), (∀ x, t x = s x) → i t = φ s) : VarietyExtensionTheorem S := by
  classical
  intro p _ K Ω Q E _ _ _ _ _ L _ A _ _ _ _ _ _ _ _ _ j π φ h2 hP j1 j2 jk hA hb f1 f2 f3 f4 hs
  have : T2Space Q := .of_injective_continuous j2 j1
  obtain ⟨sp, ⟨⟨s, fg⟩, tf, x, y, na⟩, cur⟩ := hS p K Q E j _ h2 hP hs
  have je := j1.isClosedEmbedding j2
  have on : ∀ σ, ∃ g ∈ φ.range, π g = σ := fun σ => by
    obtain ⟨s, rfl⟩ := restrictToConstants_surjective₂ L hb σ
    exact ⟨_, ⟨s, rfl⟩, AlgEquiv.ext fun c => Subtype.ext (f3 s c)⟩
  obtain ⟨H, h1, h3⟩ := fr p Q s (φ.range.comap j) hP fg (f2.preimage j1)
  rw [je.isInducing.nhds_eq_comap, map_one] at h1
  obtain ⟨H', k1, k2⟩ := h1
  have ind : ∀ n, HasVarietySource π φ.range (n + 1) → HasVarietySource π φ.range 1 := fun n => by
    induction n with
    | zero => exact id
    | succ n ih =>
      refine fun h => ih (st K _ E π _ H' n k1 (fun Z z1 z2 z3 g hg => ?_) h)
      obtain ⟨g, rfl⟩ := jk.le hg.2
      refine h3 (Z.comap j) (fun _ h => (z1 h).1) (z2.preimage j1) (fun d hd => ?_) hg.1
      obtain ⟨z, a, b⟩ := z3 (j d) ⟨hd, jk.ge ⟨d, rfl⟩⟩
      obtain ⟨z, rfl⟩ := jk.le (z1 a).2
      exact ⟨z, a, k2 (by simpa using b)⟩
  have : Algebra.EssFiniteType K L := essFiniteType_iff.2 ⟨A, hA.symm⟩
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 ((finTrdeg_iff_trdeg (K := K) (L := L)).1 inferInstance)
  obtain _ | n := n
  · have : Algebra.IsAlgebraic K L := trdeg_eq_zero_iff.1 (by simpa using hn)
    have : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.trans K L Ω
    have := Subgroup.quotient_finite_of_isOpen (φ.range.comap j) (f2.preimage j1)
    obtain ⟨m, m0, -, u, hu⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := φ.range.comap j) Subgroup.index_ne_zero_of_finite x
    obtain rfl : u = 1 := AlgEquiv.ext fun z => by
      rw [← f3 u ⟨z, mem_algebraicClosure_iff.2 (Algebra.IsAlgebraic.isAlgebraic z)⟩, hu, show π (j _) = 1 from jk.ge ⟨_, rfl⟩]; rfl
    exact (na (by simp [tf x (isOfFinOrder_iff_pow_eq_one.2 ⟨m, m0, j2 (by rw [← hu, map_one, map_one])⟩)])).elim
  obtain ⟨Ω0, _, _, _, L0, a0, A0, e, ψ, g1, g2, g3, g4, g5, g6⟩ := ind n ⟨Ω, _, _, inferInstance, L, inferInstance, A, .refl, φ, hA, hn, f1, rfl,
    fun s x y h => Subtype.ext (h.trans (f3 s x).symm), f4⟩
  have : CharZero Ω0 := charZero_of_injective_algebraMap (algebraMap K Ω0).injective
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have g7 : ∀ s c, (e.symm (π (ψ s) c) : Ω0) = s (e.symm c) := fun s c => by
    rw [← e.apply_symm_apply c, ← g5 s _ (restrictToConstants L0 s (e.symm c)) rfl, e.symm_apply_apply, e.symm_apply_apply]; rfl
  have l4 : ∀ σ : algebraicClosure K Ω0 ≃ₐ[K] algebraicClosure K Ω0, ∃ s : Ω0 ≃ₐ[L0] Ω0, ∀ c : algebraicClosure K Ω0, s (c : Ω0) = (σ c : Ω0) := fun σ => by
    obtain ⟨g, hg, h⟩ := on ((e.symm.trans σ).trans e)
    obtain ⟨s, rfl⟩ := g4.ge hg
    exact ⟨s, fun c => by simpa [h] using (g7 s (e c)).symm⟩
  have cv : Cv L0 ∅ := ⟨⟨A0, g1.symm⟩, by simpa using g2, bot_unique fun z hz => by
    have : IsGalois K (algebraicClosure K Ω0) := {}
    obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K)
      (⟨z, mem_algebraicClosure_iff.2 (isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 hz))⟩ : algebraicClosure K Ω0)).2 fun σ => by
        obtain ⟨s, h⟩ := l4 σ
        exact Subtype.ext ((h _).symm.trans (s.commutes z))
    exact ⟨c, Subtype.ext (congrArg Subtype.val hc :)⟩, a0, Set.finite_empty⟩
  have ge : j.range.comap ψ = Ge L0 := SetLike.ext fun s => by
    rw [Subgroup.mem_comap, ← jk, MonoidHom.mem_ker, hs_mem]
    exact ⟨fun h z hz => by simpa [h] using (g7 s (e ⟨z, mem_algebraicClosure_iff.2 hz⟩)).symm,
      fun h => AlgEquiv.ext fun c => e.symm.injective (Subtype.ext ((g7 s c).trans (h _ (mem_algebraicClosure_iff.1 (e.symm c).2))))⟩
  obtain ⟨C, hC, hV⟩ := exists_finite_places_integral_outside L0 cv A0 (g1 ▸ subset_adjoin K _)
  have cv1 : Cv L0 C := ⟨cv.1, cv.2.1, cv.2.2.1, a0, hC⟩
  obtain ⟨r, hr⟩ := exists_geometricGroup_hom_of_comap_range_eq j2 ge
  have rc : Continuous r := je.isEmbedding.continuous_iff.2 ((g3.comp continuous_subtype_val).congr fun s => (hr s).symm)
  obtain ⟨M, hM, m1, D, i, i0, i1, i2, i3, i4⟩ := cur Ω0 L0 C ψ cv1 j1 j2 (jk ▸ inferInstance) g3 (top_unique fun g _ => by
      obtain ⟨u, hu, h⟩ := on (π g)
      simpa using Subgroup.mul_mem_sup (jk.le (show g * u⁻¹ ∈ π.ker by simp [MonoidHom.mem_ker, h])) (g4.ge hu)) ge (g4 ▸ f2) (fun s hs => by
      suffices r s = 1 by rw [← hr, this, map_one]
      by_contra hne
      obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := r s)) (Ne.symm hne)
      obtain ⟨n, he⟩ := hP U.toOpenSubgroup
      refine hU (Subgroup.mem_sInf.1 hs (U.toSubgroup.comap r) ⟨inferInstance, U.isOpen.preimage rc, exists_eq_pow_of_dvd_prime_pow (e := n) Fact.out ?_, fun V v c u m => ?_⟩) rfl
      · rw [Subgroup.index_comap, ← he]; exact Subgroup.relIndex_dvd_index_of_normal _ _
      · rw [Subgroup.mem_comap, j2 ((hr u).trans ((g6 V (fun c => v.2 _ (isAlgebraic_algebraMap c)) (hV V v c) u m).trans (map_one j).symm))]
        exact one_mem _)
    fun s => congrArg Units.val (CurvesBelowTowersStatements.chi_eq p ((algebraMap _ Ω0).comp e.symm.toRingEquiv.toRingHom) (π (ψ s)).toRingEquiv s.toRingEquiv (g7 s)).symm
  obtain ⟨c1, c2, c3, c4, -⟩ := Cv_of_le_of_trdeg_eq_one cv hM m1
  have ic : Continuous i := continuous_of_continuousAt_one _ fun U hU => by
    rw [map_one, ← map_one ψ] at hU
    obtain ⟨B, hB⟩ := hs_fin (g3.continuousAt hU)
    refine Filter.mem_map.2 (Filter.mem_of_superset ((isOpen_fixing_finset (B ∪ A0)).mem_nhds fun _ _ => rfl) fun t ht => ?_)
    have h := hB (hsU t (M := L0) (g1 ▸ hs_fix t fun z hz => ht z (Finset.mem_union_right _ hz))) fun z hz => ht z (Finset.mem_union_left _ hz)
    exact Set.mem_preimage.2 ((i4 (hsU t _) t fun _ => rfl).symm ▸ Set.mem_preimage.1 h :)
  have ov : ∀ (t : Ω0 ≃ₐ[M] Ω0) (x y : algebraicClosure K Ω0), (y : Ω0) = t x → e y = π (i t) (e x) := fun t x y h => by
    obtain ⟨s, hs⟩ := exists_mul_inv_inclusion_mem_geometricGroup hM l4 t
    have h1 : π (i (t * (galoisInclusionHom₂ hM s)⁻¹)) = 1 := jk.ge (i2.ge hs)
    rw [map_mul, map_inv, i4 s (galoisInclusionHom₂ hM s) fun _ => rfl, map_mul, map_inv, mul_inv_eq_one] at h1
    rw [h1]
    refine g5 s x y (h.trans ?_)
    rw [← (hs_mem _).1 hs _ (isAlgebraic_algEquiv_apply₂ s (mem_algebraicClosure_iff.1 x.2))]
    exact congrArg t (s.symm_apply_apply x).symm
  obtain ⟨x', hx⟩ := i1 (j x)
  obtain ⟨y', hy⟩ := i1 (j y)
  exact ⟨Ω0, _, _, inferInstance, M, D, i, e, ⟨c1, c2, c3, c4, i0⟩, ic, i1, i3, ov, hv_holds p K Ω Ω0 E L M D A e φ i h2 sp hA ⟨c1, c2, c3, c4, i0⟩ ic i1 i3
    ⟨x', i2.le ⟨x, hx.symm⟩, y', i2.le ⟨y, hy.symm⟩, fun h => na (j2 (by simpa [hx, hy] using h))⟩ f1 f2 f4
    fun s t h x y e1 => by rw [ov t x y e1, ← h, f3]⟩

theorem surfaceExtensionSubPadic_of_frattini (st : ST) (fr : FrattiniOfOpenIsOpen) : SurfaceExtensionSubPadic := varietyExtensionTheorem_of_curve_case st fr _ fun p _ K Q E _ _ _ _ _ _ _ _ _ _ _ _ j _ h2 hP ⟨sp, g, a, b, h, c⟩ =>
  ⟨sp, gq_of_sf h2 (fun N o _ => hP ⟨N, o⟩) h, fun Ω _ _ _ L C φ v j1 j2 j3 f1 e1 e2 f2 f3 x =>
    (subPadicExtensionIsCurveGroup_holds p K Ω Q E L C g a b j φ h2 v h hP j1 j2 j3 f1 e1 e2 f2 f3 ⟨sp, fun s => x s ▸ c (φ s)⟩).exists.imp
      fun _ ⟨m, n, i, o⟩ => ⟨m, n, ∅, i, Set.finite_empty, o⟩⟩
theorem free_subPadic_variety_case_of_frattini (st : ST) (fr : FrattiniOfOpenIsOpen) : FreeSubPadicVarietyExtension := varietyExtensionTheorem_of_curve_case st fr _ fun p _ K Q E _ _ _ _ _ _ _ _ _ _ _ _ j _ h2 hP ⟨sp, r, a, h, c⟩ =>
  ⟨sp, gq_of_fe h2 (fun N o _ => hP ⟨N, o⟩) h, fun Ω _ _ _ L C φ v j1 j2 j3 f1 e1 e2 f2 f3 x =>
    (FreeGroupTowers.padicSubfield_and_subPadic_topPowerCriterion.2 p K Ω Q E L C r a j φ h2 v h hP j1 j2 j3 f1 e1 e2 f2 f3 sp fun N => let ⟨O, w, U, o1, o2, o3, o4, o5⟩ := c N
      ⟨O, w, U.comap φ f1, o1, o2, o3, o4, fun s m _ => x s ▸ o5 (φ s) m⟩).exists⟩
end ProPGrothendieck.HigherDimensionalSources
