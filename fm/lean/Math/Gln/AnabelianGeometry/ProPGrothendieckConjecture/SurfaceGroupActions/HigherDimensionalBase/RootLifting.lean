import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.CurvePlacesDefs

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Polynomial
section
variable {k Ω L : Type} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] [Field L] {d : ℕ} {t : Fin d → Ω} (l : CoordinateIntegralClosure k t →+* L)
theorem mem_range_of_monic_root (n : ℕ) : ∀ f : (CoordinateIntegralClosure k t)[X], f.Monic → f.natDegree = n → ∀ z, f.eval₂ l z = 0 → z ∈ l.range := by
  induction n with
  | zero => intro f m e z h; rw [eq_one_of_monic_natDegree_zero m e, eval₂_one] at h; exact absurd h one_ne_zero
  | succ n ih =>
    intro f m e z h
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_aeval_eq_zero Ω f (by rw [degree_eq_natDegree m.ne_zero, e]; exact_mod_cast n.succ_ne_zero)
    have hi : a ∈ CoordinateIntegralClosure k t := isIntegral_trans (R := Algebra.adjoin k (Set.range t)) (A := integralClosure (Algebra.adjoin k (Set.range t)) Ω) a ⟨f, m, ha⟩
    have hr : f.IsRoot ⟨a, hi⟩ := Subtype.ext ((aeval_algebraMap_apply_eq_algebraMap_eval (A := Ω) (⟨a, hi⟩ : CoordinateIntegralClosure k t) f).symm.trans ha)
    obtain ⟨g, rfl⟩ := dvd_iff_isRoot.2 hr
    have mg := (monic_X_sub_C _).of_mul_monic_left m
    rw [(monic_X_sub_C _).natDegree_mul mg, natDegree_X_sub_C] at e
    rw [eval₂_mul, mul_eq_zero, eval₂_sub, eval₂_X, eval₂_C, sub_eq_zero] at h
    exact h.elim (fun h => ⟨_, h.symm⟩) (ih g mg (by omega) z)
theorem mem_range_of_isIntegral_of_algebraMap_mem {S : Type} [CommRing S] [Algebra S L] (h : ∀ s, algebraMap S L s ∈ l.range) {z : L} (hz : IsIntegral S z) : z ∈ l.range := by
  obtain ⟨f, m, e⟩ := hz
  obtain ⟨g, g1, -, g2⟩ := lifts_and_natDegree_eq_and_monic (f := l) ((lifts_iff_coeff_lifts (f.map (algebraMap S L))).2 fun n => by rw [coeff_map]; exact h _) (m.map _)
  exact mem_range_of_monic_root l _ g g2 rfl z (by rw [← eval_map, g1, eval_map, e])
end
theorem exists_ne_zero_isIntegral_mul_algebraicClosure (D : Type) [CommRing D] [IsDomain D] : Function.Injective (algebraMap D (AlgebraicClosure (FractionRing D))) ∧
    ∀ z : AlgebraicClosure (FractionRing D), ∃ y : D, y ≠ 0 ∧ IsIntegral D (algebraMap D _ y * z) :=
  ⟨(algebraMap (FractionRing D) (AlgebraicClosure (FractionRing D))).injective.comp (IsFractionRing.injective D _), fun z => by
    simpa only [Algebra.smul_def] using ((IsFractionRing.isAlgebraic_iff D (FractionRing D) _).2 (Algebra.IsAlgebraic.isAlgebraic z)).exists_integral_multiple⟩
theorem root_lifting_holds : LF := by
  intro k _ _ _ _ d Ω _ _ _ t _ P i ⟨hP, hL⟩
  let L := AlgebraicClosure (FractionRing (CoordinateIntegralClosure k t ⧸ P))
  let l : CoordinateIntegralClosure k t →ₐ[k] L := (IsScalarTower.toAlgHom k (CoordinateIntegralClosure k t ⧸ P) L).comp (Ideal.Quotient.mkₐ k P)
  have inj : Function.Injective (algebraMap (CoordinateIntegralClosure k t ⧸ P) L) := (exists_ne_zero_isIntegral_mul_algebraicClosure _).1
  have k0 : ∀ a, l a = 0 ↔ a ∈ P := fun a => (map_eq_zero_iff _ inj).trans Ideal.Quotient.eq_zero_iff_mem
  have fr : ∀ z : L, ∃ a b, l b ≠ 0 ∧ z * l b = l a := fun z => by
    obtain ⟨y, y0, hy⟩ := (exists_ne_zero_isIntegral_mul_algebraicClosure _).2 z
    obtain ⟨a, ha⟩ := mem_range_of_isIntegral_of_algebraMap_mem l.toRingHom (fun s => by obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s; exact ⟨b, rfl⟩) hy
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨a, b, (map_ne_zero_iff _ inj).2 y0, by rw [mul_comm]; exact ha.symm⟩
  let R := Algebra.adjoin k (Set.range t)
  let S := Algebra.adjoin k (Set.range ![l (tA k t i)])
  let j : R →+* CoordinateIntegralClosure k t := algebraMap R (integralClosure R Ω)
  have hj : ∀ r : R, l (j r) ∈ S := by
    rintro ⟨r, hr⟩
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      by_cases e : m = i
      · subst e; exact Algebra.subset_adjoin ⟨0, rfl⟩
      · obtain ⟨a, ha⟩ := (hL m).2 e
        have := (k0 _).2 ha
        rw [map_sub, AlgHom.commutes, sub_eq_zero] at this
        exact (show l (j ⟨t m, _⟩) = _ from this) ▸ S.algebraMap_mem a
    | algebraMap c => exact (show l (algebraMap k (CoordinateIntegralClosure k t) c) ∈ S from (l.commutes c).symm ▸ S.algebraMap_mem c)
    | add x y hx hy a b => exact (map_add (l.toRingHom.comp j) ⟨x, hx⟩ ⟨y, hy⟩).symm ▸ add_mem a b
    | mul x y hx hy a b => exact (map_mul (l.toRingHom.comp j) ⟨x, hx⟩ ⟨y, hy⟩).symm ▸ mul_mem a b
  have hi : ∀ a, IsIntegral S (l a) := fun a =>
    (integralClosure.isIntegral (R := R) (A := Ω) a).map_of_comp_eq ((l.toRingHom.comp j).codRestrict S hj) (show integralClosure R Ω →+* L from l.toRingHom) rfl
  have le : S ≤ l.range := Algebra.adjoin_le (by rintro _ ⟨m, rfl⟩; exact ⟨tA k t i, by simp⟩)
  refine ⟨L, inferInstance, inferInstance, inferInstance, l, Ideal.ext k0, isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2 ⟨?_, ⟨fun z => ?_⟩⟩,
    le_antisymm (by rintro _ ⟨a, rfl⟩; exact hi a) fun z hz => mem_range_of_isIntegral_of_algebraMap_mem l.toRingHom (S := S) (fun s => le s.2) hz, fr⟩
  · refine algebraicIndependent_iff_transcendental.2 fun a => ?_
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible a.isIntegral))
    exact (hL i).1 ⟨c, (k0 _).1 (by rw [map_sub, AlgHom.commutes, hc, sub_self])⟩ rfl
  · obtain ⟨a, b, b0, e⟩ := fr z
    rw [(eq_mul_inv_iff_mul_eq₀ b0).2 e]
    exact (hi a).isAlgebraic.mul (hi b).isAlgebraic.inv
end ProPGrothendieck.SurfaceActionLimitTower.M
