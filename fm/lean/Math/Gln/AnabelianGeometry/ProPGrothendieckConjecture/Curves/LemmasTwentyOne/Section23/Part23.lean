import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section23.Part24

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open IntermediateField AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.W ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.L0 (Qb)
theorem w5_of (w2 : ProPGrothendieck.CurveTowers.U.W.W2) : ProPGrothendieck.CurveTowers.U.W.W5 := by
  classical
  intro p hp Y T t t' e ab ok U le m y y0 ym
  obtain ⟨h1, h2, h3⟩ := w2 p Y T t t' e ab ok U le
  obtain ⟨o1, o2, o3⟩ := ok
  obtain ⟨a1, ⟨-, a2, a3⟩, a4, -, -, a5⟩ := o3 U le
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  obtain ⟨_, _, _, _, -⟩ := ((towerGaloisCorrespondence_holds (Qb p) Y.Q T).2.1 _ U.isOpen).1
  have gl : IsGalois (fx (Qb p) T.af U) T.KK := by
    let _ : Algebra (fx (Qb p) T.af ⊤) (fx (Qb p) T.af U) := (inclusion (tower_fixedField_top_le T U)).toRingHom.toAlgebra
    have : IsScalarTower (fx (Qb p) T.af ⊤) (fx (Qb p) T.af U) T.KK := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have := tower_isGalois_fixedField_top T
    exact IsGalois.tower_top_of_isGalois (fx (Qb p) T.af ⊤) _ _
  obtain ⟨l1, l2⟩ := level_places_extend_and_restrict T U.toSubgroup U.isOpen
  have mem := tower_mem_fixedField_iff T U.toSubgroup
  have sb : ∀ γ : T.KK ≃ₐ[fx (Qb p) T.af U] T.KK, ∃ d ∈ U.toSubgroup, T.af d = γ.toRingEquiv := fun γ => exists_mem_closed_subgroup_eq_of_fixes T.lin.2 U.toSubgroup U.isClosed γ.toRingEquiv fun z hz => γ.commutes ⟨z, (mem z).2 hz⟩
  have mv1 : ∀ d V V', mv T d V = V' ↔ ∀ z, T.af d z ∈ V' ↔ z ∈ V := fun d V V' => SetLike.ext_iff.trans ((T.af d).surjective.forall.trans (forall_congr' fun z => by
    rw [show T.af d z ∈ mv T d V ↔ z ∈ V from iff_of_eq (congrArg (· ∈ V) ((T.af d).symm_apply_apply z))]
    exact Iff.comm))
  generalize fx (Qb p) T.af U = L at *
  have cw : ∀ V V', PlaceRelationOverLayer T U V V' ↔ V.comap (L.val : L →+* T.KK) = V'.comap (L.val : L →+* T.KK) := fun V V' => ⟨fun ⟨d, a, b⟩ => SetLike.ext fun z =>
    ((mv1 _ _ _).1 b z.1).symm.trans (iff_of_eq (congrArg (· ∈ V') ((mem _).1 z.2 d a))), fun h => by
    obtain ⟨γ, b⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := L) V V' h
    obtain ⟨d, a, c⟩ := sb γ
    exact ⟨d, a, (mv1 _ _ _).2 (c ▸ b)⟩⟩
  have pl : ∀ O : Place (Qb p) T.KK, IsPlaceTrivialOnConstants (Qb p) O.1 := fun O => ⟨O.2.2, fun _ o => let ⟨c, e⟩ := AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ o; e ▸ O.2.1 c⟩
  have n0 : p ^ m ≠ 0 := NeZero.ne _
  obtain ⟨f, hf⟩ : ∃ f : L, f.1 = y ^ p ^ m := ⟨⟨_, ym⟩, rfl⟩
  have f0 : f ≠ 0 := fun h => pow_ne_zero _ y0 (by rw [← hf, h]; rfl)
  have ur : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → ∀ P : Place (Qb p) L, V.comap (L.val : L →+* T.KK) = P.1 → ((p : ℤ) ^ m ∣ FunctionFieldAdelesRiemannRoch.ord P f ↔ IsUnramifiedAtPlace T y V) := fun V v P hP => by
    have ve : ∀ a : L, a ≠ 0 → (V.valuation (a ^ p ^ m).1 = V.valuation f.1 ↔ FunctionFieldAdelesRiemannRoch.ord P f = p ^ m * FunctionFieldAdelesRiemannRoch.ord P a) := fun a a0 => by
      rw [← Nat.cast_pow, ← FunctionFieldAdelesRiemannRoch.ord_pow, le_antisymm_iff, le_antisymm_iff]
      exact and_congr ((valuation_map_le_iff_of_comap_eq _ hP _ _).trans (FunctionFieldAdelesRiemannRoch.val_le_iff P (pow_ne_zero _ a0) f0)) ((valuation_map_le_iff_of_comap_eq _ hP _ _).trans (FunctionFieldAdelesRiemannRoch.val_le_iff P f0 (pow_ne_zero _ a0)))
    refine ⟨fun ⟨j, h⟩ d o => ?_, fun h => ?_⟩
    · have dU := ((h3 d).1 V v).1.1 (o.symm ▸ (cw _ _).2 rfl)
      obtain ⟨a, a0, rfl⟩ := FunctionFieldAdelesRiemannRoch.exists_ord_eq P j
      obtain ⟨c, c1, c2⟩ := FourPuncturedLine.exists_rootOfUnity_mul_of_pow_eq₂ n0 (show T.af d y ^ p ^ m = y ^ p ^ m by rw [← map_pow, (mem _).1 ym d dU])
      obtain ⟨c, rfl⟩ := AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ (k := Qb p) (IsAlgebraic.of_pow n0.bot_lt (c1 ▸ isAlgebraic_one))
      by_contra n
      refine FourPuncturedLine.G.valuation_pow_ne_one_of_eigenvalue_ne_one T (O := ⟨V, fun c => v.2 _ (isAlgebraic_algebraMap c), v.1⟩) (fun z => ((mv1 _ _ _).1 o z).symm) (y := y / a.1) (ζ := c) (by rintro rfl; simp [n] at c2)
        (by rw [map_div₀, c2, (mem _).1 a.2 d dU, Algebra.smul_def, mul_div_assoc]) n0 ?_
      show V.valuation _ = 1
      rw [div_pow, map_div₀, ← hf, ← (ve a a0).2 h]
      exact div_self ((map_ne_zero _).2 (pow_ne_zero _ fun z => a0 (Subtype.ext z)))
    obtain ⟨a, b⟩ := exists_valuation_eq_of_fixed_by_stabilizer (V := V) L n0 y0 ym fun σ o => by
      obtain ⟨d, -, c⟩ := sb σ
      simpa [c] using h d ((mv1 _ _ _).2 (c ▸ o))
    exact ⟨_, (ve a (by rintro rfl; exact y0 (by simpa using b.symm))).1 (by rw [hf, map_pow, ← b, ← map_pow]; rfl)⟩
  have tr : Transcendental (Qb p) (e.x U) := fun o => a4 (o1.2 _ o)
  have eq : e.y U ^ 2 = e.x U ^ 3 + algebraMap _ _ (e.f U).b * e.x U ^ 2 + algebraMap _ _ (e.f U).c * e.x U := by simpa [Cubic.toPoly, Cubic.map, El.f] using a3
  have dx : e.D (e.x U) = 2 * e.y U := (mul_div_cancel₀ _ two_ne_zero).symm
  have on : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → ¬ PlaceRelationOverLayer T U e.O V → (e.f U).discr ≠ 0 ∧ e.w U V ^ 2 = e.u U V ^ 3 + (e.f U).b * e.u U V ^ 2 + (e.f U).c * e.u U V := fun V v n =>
    ((h1 _ _).2 ⟨V, v, n, rfl, rfl⟩).2.imp_right fun h => by simpa [Cubic.toPoly, El.f] using h
  have xL : e.x U ∈ L := a1 ▸ subset_adjoin _ _ (.inl rfl)
  have yL : e.y U ∈ L := a1 ▸ subset_adjoin _ _ (.inr rfl)
  have loc : ∀ W, IsPlaceTrivialOnConstants (Qb p) W → ∀ P : Place (Qb p) L, W.comap (L.val : L →+* T.KK) = P.1 → ∃ σ τ, e.D f.1 / f.1 - FunctionFieldAdelesRiemannRoch.ord P f * σ ∈ W ∧ ∀ V, IsPlaceTrivialOnConstants (Qb p) V → e.φ U V + τ - (if PlaceRelationOverLayer T U V W then σ else 0) ∈ W := fun W w P hP => by
    by_cases c : PlaceRelationOverLayer T U e.O W
    · obtain ⟨σ, s1, s2⟩ := exists_logDeriv_sub_ord_mul_mem_at_infinity e.D hP a1 eq dx tr fun m => a4 (((cw _ _).1 c).ge (show (⟨_, xL⟩ : L) ∈ _ from m))
      refine ⟨σ, σ, s1 f f0, fun V v => ?_⟩
      rw [El.φ, cw, cw, (cw _ _).1 c, eq_comm]
      split_ifs
      exacts [by simp, by simpa using s2 _ _]
    obtain ⟨σ, s1, s2, s3⟩ := slope_mem_at_finite_point e.D hP a1 eq dx tr (fun z => (on W w c).1 (by rw [← z]; simp [Cubic.discr, El.f]; ring)) (on W w c).2 (a5 W w c).1 (a5 W w c).2
    refine ⟨σ, 0, s1 f f0, fun V v => ?_⟩
    rw [El.φ, add_zero]
    split_ifs with i j j
    · exact (c ((cw _ _).2 (((cw _ _).1 i).trans ((cw _ _).1 j)))).elim
    · simp
    · rwa [((h2 V W v w i c).1 j).1, ((h2 V W v w i c).1 j).2]
    · simpa using s3 _ _ (on V v i).2 (mt (h2 V W v w i c).2 j)
  choose up hu using l1
  obtain ⟨n, P, p1, p2⟩ : ∃ (n : ℕ) (P : Fin n → Place (Qb p) L), Function.Injective P ∧ ∀ Q, FunctionFieldAdelesRiemannRoch.ord Q f ≠ 0 → ∃ i, P i = Q :=
    ⟨_, fun i => ((FunctionFieldAdelesRiemannRoch.ord_finite f).toFinset.equivFin.symm i).1, Subtype.val_injective.comp (Equiv.injective _), fun Q o => ⟨_, congrArg Subtype.val ((FunctionFieldAdelesRiemannRoch.ord_finite f).toFinset.equivFin.symm_apply_apply ⟨Q, by simpa using o⟩)⟩⟩
  have sz : ∑ i, FunctionFieldAdelesRiemannRoch.ord (P i) f = 0 := by
    rw [← FunctionFieldAdelesRiemannRoch.sum_ord (k := Qb p) f, finsum_eq_sum_of_support_subset (s := Finset.univ.image P) _ fun Q o => by simpa using p2 Q o, Finset.sum_image p1.injOn]
  have cp : ∀ Q Q', PlaceRelationOverLayer T U (up Q).1 (up Q').1 ↔ Q = Q' := fun Q Q' => by rw [cw, hu, hu]; exact Subtype.val_inj
  refine ⟨n, fun i => (up (P i)).1, fun i => FunctionFieldAdelesRiemannRoch.ord (P i) f, sz, ?_, fun i => ⟨pl _, ur _ (pl _) _ (hu _), fun j h => p1 ((cp _ _).1 h)⟩, fun W w => ?_⟩
  · have e1 : p ^ m * e.D y / y = e.D f.1 / f.1 := by
      rw [hf, e.D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, ← mul_pow_sub_one n0 y, Nat.cast_pow]
      field_simp
    have gL : e.D f.1 / f.1 - ∑ i, (FunctionFieldAdelesRiemannRoch.ord (P i) f : T.KK) * e.φ U (up (P i)).1 ∈ L := sub_mem (div_mem ((mem _).2 fun d a => by rw [← o2, (mem _).1 f.2 d a]) f.2) (sum_mem fun i _ => mul_mem (_root_.intCast_mem _ _) (by
      rw [El.φ]
      split_ifs
      exacts [zero_mem _, div_mem (add_mem yL (L.algebraMap_mem _)) (sub_mem xL (L.algebraMap_mem _))]))
    obtain ⟨c, h⟩ := FunctionFieldAdelesRiemannRoch.exists_const_of_ord_nonneg (k := Qb p) (f := (⟨_, gL⟩ : L)) fun Q => (FunctionFieldAdelesRiemannRoch.mem_iff_ord Q _).1 ((hu Q).le (by
      obtain ⟨σ, τ, s1, s2⟩ := loc _ (pl (up Q)) Q (hu Q)
      have s3 : ∑ i, (FunctionFieldAdelesRiemannRoch.ord (P i) f : T.KK) * (if P i = Q then σ else 0) = FunctionFieldAdelesRiemannRoch.ord Q f * σ := by
        by_cases o : FunctionFieldAdelesRiemannRoch.ord Q f = 0
        · rw [o, Int.cast_zero, zero_mul]
          exact Finset.sum_eq_zero fun i _ => by split_ifs with h <;> simp [h, o]
        obtain ⟨j, rfl⟩ := p2 Q o
        simp [p1.eq_iff]
      have := sub_mem s1 (sum_mem (t := Finset.univ) fun i _ => mul_mem (_root_.intCast_mem _ (FunctionFieldAdelesRiemannRoch.ord (P i) f)) (s2 _ (pl (up (P i)))))
      simp only [cp, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, s3, ← Finset.sum_mul, ← Int.cast_sum, sz, Int.cast_zero, zero_mul, add_zero, sub_sub_sub_cancel_right] at this
      exact this))
    exact ⟨c, e1 ▸ congrArg Subtype.val h⟩
  obtain ⟨Q, hQ⟩ := l2 ⟨W, fun c => w.2 _ (isAlgebraic_algebraMap c), w.1⟩
  by_cases o : FunctionFieldAdelesRiemannRoch.ord Q f = 0
  · exact .inl ((ur W w Q hQ).1 (o ▸ dvd_zero _))
  · exact .inr ((p2 Q o).imp fun i h => (cw _ _).2 (by rw [hu, h]; exact hQ.symm))
end ProPGrothendieck.CurveTowers.U
