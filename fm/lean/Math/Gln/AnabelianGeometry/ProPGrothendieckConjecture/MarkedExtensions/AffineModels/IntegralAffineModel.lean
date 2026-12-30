import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.DenseActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusLifts.FrobeniusLift.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusLifts.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.M
open ProPGrothendieck.MeasureValuedCocycles IntermediateField Polynomial
theorem exists_valuationSubring_isInertiaMap_of_principal (D : Type) {Ω : Type} [CommRing D] [IsDomain D] [IsPrincipalIdealRing D] [Field Ω] [Algebra D Ω] [FaithfulSMul D Ω] [Algebra.IsAlgebraic D Ω] (B : Subring Ω) [IsIntegrallyClosedIn B Ω]
    (hD : ∀ d, algebraMap D Ω d ∈ B) (s : Ω →+* Ω) (hs : ∀ y ∈ B, s y ∈ B) (m : Ideal B) (hm : m ≠ ⊤) (h : ∀ y z : B, z.1 = s y → z - y ∈ m) : ∃ O : ValuationSubring Ω, B ≤ O.toSubring ∧ IsInertiaMap O s := by
  obtain ⟨O, a, b⟩ := Ideal.image_subset_nonunits_valuationSubring m hm
  have k : ∀ y ∈ B, O.valuation (s y - y) < 1 := fun y o => b ⟨_, h ⟨y, o⟩ ⟨_, hs y o⟩ rfl, rfl⟩
  have sm : ∀ u y, y ∈ O → O.valuation u < 1 → O.valuation (u * y) < 1 := fun u y o w => by
    rw [map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff y).2 o)).trans_lt w
  refine ⟨O, a, fun y hy => ?_⟩
  obtain ⟨u, u1, u2, u3⟩ : ∃ u ∈ B, ¬ O.valuation u < 1 ∧ u * y ∈ B := by
    obtain ⟨P, P0, hP⟩ := Algebra.IsAlgebraic.isAlgebraic (R := D) y
    let _ : NormalizedGCDMonoid D := Classical.arbitrary _
    have pr := P.isPrimitive_primPart
    replace hP := (eval_map_algebraMap _ y).trans (aeval_primPart_eq_zero P0 hP)
    generalize P.primPart = P at pr hP
    have hc : ∀ i, (P.map (algebraMap D Ω)).coeff i ∈ B := fun i => by rw [coeff_map]; exact hD _
    have hk : ∀ k, (divX^[k] (P.map (algebraMap D Ω))).eval y ∈ B := fun k => by_contra fun n =>
      let ⟨V, v, w⟩ := B.exists_le_valuationSubring_of_isIntegrallyClosedIn n
      w (FinitelyGeneratedFields.eval_divX_iterate_mem_of_root₂ _ y hP V (fun i => v (hc i)) k)
    by_contra hn
    have h1 : ∀ k, O.valuation ((divX^[k] (P.map (algebraMap D Ω))).eval y) < 1 := by
      rintro (_ | k)
      · simp [hP]
      · by_contra h
        exact hn ⟨_, hk _, h, by rw [FinitelyGeneratedFields.eval_divX_iterate_succ_mul]; exact sub_mem (hk _) (hc _)⟩
    let I := (IsLocalRing.maximalIdeal O).comap ((algebraMap D Ω).codRestrict O fun d => a (hD d))
    refine Ideal.IsPrime.ne_top' (I.eq_top_of_isUnit_mem (Submodule.IsPrincipal.generator_mem I) (pr _ ((C_dvd_iff_dvd_coeff _ _).2 fun i =>
      (Submodule.IsPrincipal.mem_iff_generator_dvd I).1 ((O.valuation_lt_one_iff _).2 ?_))))
    have := O.valuation.map_sub_lt (h1 i) (sm _ y hy (h1 (i + 1)))
    rwa [FinitelyGeneratedFields.eval_divX_iterate_succ_mul, sub_sub_cancel, coeff_map] at this
  replace u2 := ((O.valuation_le_one_iff u).2 (a u1)).eq_of_not_lt u2
  have v : O.valuation (s u) = 1 := (Valuation.map_eq_of_sub_lt _ (u2 ▸ k u u1)).trans u2
  rw [← one_mul (O.valuation _), ← v, ← map_mul, v, show s u * (s y - y) = s (u * y) - u * y - (s u - u) * y by rw [map_mul]; ring]
  exact Valuation.map_sub_lt _ (k _ u3) (sm _ y hy (k u u1))
theorem exists_integral_affine_model_isInertiaMap {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (T : Ω) [Algebra.IsAlgebraic k⟮T⟯ Ω] (c : Finset Ω) : ∃ A : Finset Ω, k⟮T⟯ = adjoin k A ∧ ∀ R, R = Algebra.adjoin k (A : Set Ω) →
    ∀ m : Ideal (integralClosure R Ω), m ≠ ⊤ → ∀ s : Ω ≃ₐ[k⟮T⟯] Ω, (∀ y z : integralClosure R Ω, z.1 = s y → z - y ∈ m) → ∃ O : ValuationSubring Ω, (c : Set Ω) ⊆ O ∧ IsInertiaMap O s := by
  classical
  have : Algebra.IsAlgebraic (Algebra.adjoin k {T}) Ω := isAlgebraic_adjoin_iff_top.1 ‹_›
  have : IsPrincipalIdealRing (Algebra.adjoin k {T}) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact .of_surjective _ (aeval T).rangeRestrict_surjective
  choose b b0 hb using fun y : Ω => (Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin k {T}) y).exists_integral_multiple
  have e : k⟮T⟯ = adjoin k (insert T (c.image fun y => (b y).1⁻¹) : Finset Ω) := le_antisymm (adjoin.mono _ _ _ (by simp)) (adjoin_le_iff.2 fun y o => by
    rcases Finset.mem_insert.1 o with rfl | o
    · exact mem_adjoin_simple_self _ _
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 o
      exact inv_mem (algebra_adjoin_le_adjoin _ _ (b z).2))
  refine ⟨_, e, fun R hR m hm s h => ?_⟩
  have l : Algebra.adjoin k {T} ≤ R := hR ▸ Algebra.adjoin_mono (by simp)
  have r : ∀ y ∈ R, y ∈ integralClosure R Ω := fun y o => (integralClosure R Ω).algebraMap_mem ⟨y, o⟩
  have : IsIntegrallyClosedIn (integralClosure R Ω).toSubring Ω := inferInstanceAs (IsIntegrallyClosedIn (integralClosure R Ω) Ω)
  obtain ⟨O, a, o⟩ := exists_valuationSubring_isInertiaMap_of_principal (Algebra.adjoin k {T}) (integralClosure R Ω).toSubring (fun d => r _ (l d.2)) (s : Ω →+* Ω) (fun y u => IsIntegral.map_of_comp_eq (RingHom.id R) (s : Ω →+* Ω)
    (RingHom.ext fun x => (s.commutes ⟨x, e.ge (algebra_adjoin_le_adjoin _ _ (hR.le x.2))⟩).symm) u) m hm h
  refine ⟨O, fun y u => a ?_, o⟩
  rw [← inv_mul_cancel_left₀ (a := (b y).1) (fun z => b0 y (Subtype.ext z)) y]
  exact mul_mem (r _ (hR.ge (Algebra.subset_adjoin (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ u)))))
    (IsIntegral.map_of_comp_eq (Subalgebra.inclusion l).toRingHom (RingHom.id Ω) rfl (hb y))
theorem mk_of (mm : ProPGrothendieck.MarkedExtensions₂.M.MM) : ProPGrothendieck.MarkedExtensions₂.M.DenseExampleInPositiveCharacteristic := by
  intro p hp g p2 hg
  obtain ⟨l, hl, K, Ω, F, E, _, _, _, _, _, _, _, _, _, _, _, _, M, t, c, ne, tr, tp, gd, f, f1, f2⟩ := mm p g p2 hg
  refine ⟨l, hl, ne, fun H => ?_⟩
  let _ : Algebra (ZMod l) Ω := ((algebraMap K Ω).comp (algebraMap (ZMod l) K)).toAlgebra
  have : IsScalarTower (ZMod l) K Ω := .of_algebraMap_eq fun _ => rfl
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have r : ∀ z, z ∈ (ZMod l)⟮algebraMap K Ω t⟯ ↔ ∃ x, algebraMap K Ω x = z := fun z => by
    rw [← Set.image_singleton, ← IsScalarTower.coe_toAlgHom' (ZMod l), ← adjoin_map, tp, ← AlgHom.fieldRange_eq_map, AlgHom.mem_fieldRange]
  have : Algebra.IsAlgebraic (ZMod l)⟮algebraMap K Ω t⟯ Ω := ⟨fun z => (Algebra.IsAlgebraic.isAlgebraic (R := K) z).ringHom_of_comp_eq
    ((algebraMap K Ω).codRestrict _ fun x => (r _).2 ⟨x, rfl⟩) (RingHom.id _) (RingHom.injective _) rfl⟩
  let ρ : (Ω ≃ₐ[K] Ω) ≃* (Ω ≃ₐ[(ZMod l)⟮algebraMap K Ω t⟯] Ω) :=
    { toFun s := .ofRingEquiv (f := s.toRingEquiv) fun ⟨z, o⟩ => by
        obtain ⟨x, rfl⟩ := (r z).1 o
        exact s.commutes x
      invFun s := .ofRingEquiv (f := s.toRingEquiv) fun x => s.commutes ⟨_, (r _).2 ⟨x, rfl⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl }
  obtain ⟨A, a1, a2⟩ := exists_integral_affine_model_isInertiaMap (k := ZMod l) (algebraMap K Ω t) c
  refine H Ω _ A _ ⟨_, F, E, cy p K Ω, M, by omega, cyclotomicCharacter.continuous p K Ω⟩ ⟨ρ, B.kf_cont ρ.toMonoidHom fun z => stabilizer_isOpen_of_isIntegral (K := K) z,
    B.kf_cont ρ.symm.toMonoidHom fun z => stabilizer_isOpen_of_isIntegral (K := (ZMod l)⟮algebraMap K Ω t⟯) z⟩ a1 rfl (fun _ => rfl) (fun m hm x h => ?_) ?_ ⟨f, f1, fun P h => f2 P ?_⟩
  · obtain ⟨O, o1, o2⟩ := a2 _ rfl m hm.ne_top (ρ x) h
    obtain ⟨e, e1, e2⟩ := gd O o1 x o2
    exact ⟨e, e1, fun q => mul_inv_eq_iff_eq_mul.1 (e2 q).symm⟩
  · have : Algebra.IsAlgebraic (Algebra.adjoin (ZMod l) {t}) K := isAlgebraic_adjoin_iff_top.1 ⟨fun z => isAlgebraic_algebraMap (⟨z, tp.ge mem_top⟩ : (ZMod l)⟮t⟯)⟩
    obtain ⟨-, ⟨s, q, q1, h⟩, k⟩ := B.kf_holds (ZMod l) K Ω ∅ _ ⟨{t}, by simpa using tp⟩ (le_antisymm (by simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk (ZMod l) ({t} : Set K))
      (Cardinal.one_le_iff_ne_zero.2 (trdeg_ne_zero_iff.2 ⟨t, tr⟩))) Set.finite_empty rfl
    have := charP_of_injective_algebraMap (algebraMap (ZMod l) Ω).injective l
    have e := B.cy_eq_of_map_isOfFinOrder_eq_pow p (fun z => ne ((Nat.prime_dvd_prime_iff_eq hl.out hp.out).1 ((CharP.cast_eq_zero_iff Ω l p).1 z))) s q (k s q q1 h).2.1
    refine ⟨s, fun o => ?_⟩
    obtain ⟨n, n0, w⟩ := isOfFinOrder_iff_pow_eq_one.1 o
    replace w : (cy p K Ω s : ℤ_[p]) ^ n = 1 := by simpa using congrArg Units.val w
    rw [e] at w
    exact (Nat.one_lt_pow n0.ne' q1).ne' (by exact_mod_cast w)
  · rintro κ ⟨_, ⟨e, rfl, e2⟩, e3⟩
    exact h e (fun y => (B.kf_alg.1 (mem_algebraicClosure_iff.2 y.2)).elim (fun z => show M.π e y = y by rw [z, map_zero]) (e3 _)) κ e2
end ProPGrothendieck.MarkedExtensions₂.M
