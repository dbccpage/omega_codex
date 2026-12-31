import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.AdelicHecke
section

open NumberField IsDedekindDomain Matrix

namespace AutomorphyLiftingStatement

theorem conj_int {R F : Type} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
    (hi : Function.Injective (algebraMap R F)) {n : ℕ} (ϖ : R) (x : GL (Fin (n + 1)) F)
    (hx : x.val = diagonal fun i => if i = 0 then algebraMap R F ϖ else 1)
    (M : GL (Fin (n + 1)) R) (hM : ∀ j, j ≠ 0 → ϖ ∣ M 0 j) :
    ∃ N : GL (Fin (n + 1)) R, x * GeneralLinearGroup.map (algebraMap R F) N =
      GeneralLinearGroup.map (algebraMap R F) M * x := by
  classical
  choose! c hc using hM
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j =>
    if i = 0 then (if j = 0 then M 0 0 else c j) else (if j = 0 then M i 0 * ϖ else M i j)
  have key : x.val * N.map (algebraMap R F) = M.val.map (algebraMap R F) * x := by
    ext i j
    rw [hx, diagonal_mul, mul_diagonal]
    by_cases h1 : i = 0 <;> by_cases h2 : j = 0
    · simp [N, h1, h2, mul_comm]
    · simp [N, h1, h2, hc j h2]
    · simp [N, h1, h2]
    · simp [N, h1, h2]
  have hdet : N.det = M.val.det := by
    apply hi
    have := congrArg det key
    rw [det_mul, det_mul, mul_comm] at this
    have h0 : x.val.det ≠ 0 := x.det_ne_zero
    rw [RingHom.map_det, RingHom.map_det]
    exact mul_right_cancel₀ h0 this
  have hu : IsUnit N := (isUnit_iff_isUnit_det _).2 (hdet ▸ (isUnit_iff_isUnit_det _).1 M.isUnit)
  exact ⟨hu.unit, Units.ext key⟩

theorem card_le {R F k G : Type} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [Field k]
    [Finite k] [Group G] (hi : Function.Injective (algebraMap R F)) (π : R →+* k) (ϖ : R)
    (hπ : ∀ r, π r = 0 → ϖ ∣ r) {n : ℕ} (ι : GL (Fin (n + 1)) F →* G) (x : GL (Fin (n + 1)) F)
    (hx : x.val = diagonal fun i => if i = 0 then algebraMap R F ϖ else 1)
    (K : Subgroup G) (hK : ∀ g, g ∈ K ↔ ∃ M : GL (Fin (n + 1)) R,
      ι (GeneralLinearGroup.map (algebraMap R F) M) = g) (J : Finset G)
    (h1 : ∀ j ∈ J, ∃ u ∈ K, ∃ v ∈ K, j = u * ι x * v)
    (h2 : ∀ u ∈ K, ∀ v ∈ K, ∃! j, j ∈ J ∧ j⁻¹ * (u * ι x * v) ∈ K) :
    J.card ≤ (Nat.card k ^ (n + 1) - 1) / (Nat.card k - 1) := by
  classical
  choose! u hu v hv huv using h1
  have hu' := fun j hj => (hK (u j)).1 (hu j hj)
  choose! U hU using hu'
  let row : G → Fin (n + 1) → k := fun j => (((U j)⁻¹).val.map π) 0
  have hrow : ∀ j j', row j ᵥ* (U j').val.map π = (((U j)⁻¹ * U j').val.map π) 0 := fun j j' => by
    rw [Units.val_mul, Matrix.map_mul]; rfl
  have hone : ∀ j, row j ᵥ* (U j).val.map π = Pi.single 0 1 := fun j => by
    rw [hrow, inv_mul_cancel]; ext i; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  let f : J × kˣ → {y : Fin (n + 1) → k // y ≠ 0} := fun p => ⟨(p.2 : k) • row p.1, fun h => by
    have := hone p.1
    rw [(smul_eq_zero.1 h).resolve_left p.2.ne_zero, zero_vecMul] at this
    simpa using congrFun this 0⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨j, hj⟩, a⟩ ⟨⟨j', hj'⟩, a'⟩ h
    have h3 : (a : k) • row j = (a' : k) • row j' := congrArg Subtype.val h
    have h4 := congrArg (· ᵥ* (U j').val.map π) h3
    simp only [smul_vecMul, hone j', hrow j j'] at h4
    obtain ⟨N, hN⟩ := conj_int hi ϖ x hx ((U j)⁻¹ * U j') fun i hi0 => hπ _ (by
      have := congrFun h4 i
      rw [Pi.smul_apply, Pi.smul_apply, Pi.single_eq_of_ne hi0, smul_zero, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left a.ne_zero)
    have h5 := congrArg ι hN
    simp only [map_mul, map_inv, hU j hj, hU j' hj'] at h5
    have h6 : j⁻¹ * (u j' * ι x * v j') ∈ K := by
      have : j⁻¹ * (u j' * ι x * v j') =
          (v j)⁻¹ * ι (GeneralLinearGroup.map (algebraMap R F) N) * v j' := by
        conv_lhs => rw [huv j hj]
        rw [← eq_inv_mul_iff_mul_eq] at h5
        rw [h5]; group
      rw [this]
      exact K.mul_mem (K.mul_mem (K.inv_mem (hv j hj)) ((hK _).2 ⟨N, rfl⟩)) (hv j' hj')
    have h7 : j = j' := (h2 _ (hu j' hj') _ (hv j' hj')).unique ⟨hj, h6⟩
      ⟨hj', by rw [← huv j' hj', inv_mul_cancel]; exact K.one_mem⟩
    subst h7
    have h8 := congrFun h4 0
    rw [← hrow, hone] at h8
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h8
    rw [Units.ext h8]
  have h9 := Nat.card_le_card_of_injective f hf
  have := Fintype.ofFinite k
  rw [Nat.card_prod, Nat.card_units, Nat.card_eq_fintype_card (α := {y // y ≠ 0}),
    Fintype.card_subtype_compl] at h9
  have hk : 1 < Nat.card k := Finite.one_lt_card
  rw [Nat.le_div_iff_mul_le (by omega)]
  simpa using h9

variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))

theorem exp_lt : WithZero.exp (-1 : ℤ) < 1 := by
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num

theorem exists_unif : ∃ p : w.adicCompletion E, Valued.v p = WithZero.exp (-1 : ℤ) :=
  w.valuedAdicCompletion_surjective E _

theorem approx_int (x : w.adicCompletion E) (hx : Valued.v x ≤ 1) :
    ∃ a : 𝓞 E, Valued.v (algebraMap E (w.adicCompletion E) a - x) < 1 := by
  obtain ⟨p, hp⟩ := exists_unif w
  have hn := Valued.locally_const (x := p) (by rw [hp]; exact WithZero.exp_ne_zero)
  have hc : Continuous fun y : w.adicCompletion E => y - x + p := by fun_prop
  obtain ⟨c, hc⟩ := (HeightOneSpectrum.denseRange_algebraMap E w).mem_nhds
    ((hc.tendsto' x p (by simp)) hn)
  have hc' : Valued.v (algebraMap E (w.adicCompletion E) c - x + p) = Valued.v p := hc
  have h1 : Valued.v (algebraMap E (w.adicCompletion E) c - x) < 1 := by
    rw [← add_sub_cancel_right (algebraMap E (w.adicCompletion E) c - x) p]
    exact Valuation.map_sub_lt _ (hc' ▸ hp ▸ exp_lt) (hp ▸ exp_lt)
  have hv : ∀ e : E, Valued.v (algebraMap E (w.adicCompletion E) e) = w.valuation E e :=
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w
  have h2 : w.valuation E c ≤ 1 := by
    rw [← hv, ← sub_add_cancel (algebraMap E (w.adicCompletion E) c) x]
    exact Valuation.map_add_le _ h1.le hx
  obtain ⟨a, ha⟩ := w.exists_valuation_sub_lt_of_integer h2 1
  refine ⟨a, ?_⟩
  rw [← sub_add_sub_cancel _ (algebraMap E (w.adicCompletion E) c)]
  refine Valuation.map_add_lt _ ?_ h1
  rw [← map_sub, hv]; exact ha

theorem nonunit_iff (r : w.adicCompletionIntegers E) :
    IsLocalRing.residue _ r = 0 ↔ Valued.v (r : w.adicCompletion E) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
  exact ⟨fun h => lt_of_le_of_ne r.2 h, fun h => h.ne⟩

theorem card_res : Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) =
    Ideal.absNorm w.asIdeal := by
  let f : 𝓞 E →+* IsLocalRing.ResidueField (w.adicCompletionIntegers E) :=
    (IsLocalRing.residue _).comp (algebraMap _ _)
  have hs : Function.Surjective f := fun y => by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨a, ha⟩ := approx_int w x x.2
    refine ⟨a, sub_eq_zero.1 ?_⟩
    rw [RingHom.comp_apply, ← map_sub, nonunit_iff]
    exact ha
  have hk : RingHom.ker f = w.asIdeal := by
    ext a
    rw [RingHom.mem_ker, RingHom.comp_apply, nonunit_iff,
      ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := E),
      ← HeightOneSpectrum.valuedAdicCompletion_eq_valuation]
    rfl
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, ← hk]
  exact (Nat.card_congr (RingHom.quotientKerEquivOfSurjective hs).toEquiv).symm

theorem unif_dvd {ϖ r : w.adicCompletionIntegers E}
    (h : Valued.v (ϖ : w.adicCompletion E) = WithZero.exp (-1 : ℤ))
    (hr : Valued.v (r : w.adicCompletion E) < 1) : ϖ ∣ r := by
  refine (HeightOneSpectrum.adicCompletionIntegers.integers E w).dvd_of_le ?_
  change Valued.v (r : w.adicCompletion E) ≤ Valued.v (ϖ : w.adicCompletion E)
  rw [h]
  by_cases h0 : Valued.v (r : w.adicCompletion E) = 0
  · simp [h0]
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hr
  rw [← WithZero.exp_log h0, WithZero.exp_le_exp]; omega

theorem unif_irr {ϖ : w.adicCompletionIntegers E}
    (h : Valued.v (ϖ : w.adicCompletion E) = WithZero.exp (-1 : ℤ)) : Irreducible ϖ := by
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
  ext r
  rw [← IsLocalRing.residue_eq_zero_iff, nonunit_iff, Ideal.mem_span_singleton]
  refine ⟨unif_dvd w h, ?_⟩
  rintro ⟨c, rfl⟩
  rw [MulMemClass.coe_mul, map_mul, h]
  exact (mul_le_of_le_one_right' c.2).trans_lt exp_lt

end AutomorphyLiftingStatement
end
section

open NumberField IsDedekindDomain WithZero

namespace AutomorphyLiftingStatement

set_option linter.unusedSectionVars false

variable {E : Type} [Field E] [NumberField E]

noncomputable def vl (w : HeightOneSpectrum (𝓞 E)) :
    (FiniteAdeleRing (𝓞 E) E)ˣ →* WithZero (Multiplicative ℤ) where
  toFun y := Valued.v ((y : FiniteAdeleRing (𝓞 E) E) w)
  map_one' := map_one (Valued.v : Valuation (w.adicCompletion E) _)
  map_mul' x y := map_mul (Valued.v : Valuation (w.adicCompletion E) _) (x.val w) (y.val w)

theorem adelicValuation_ne_zero (w : HeightOneSpectrum (𝓞 E)) (y) : vl w y ≠ 0 :=
  (IsUnit.map (vl w) (Group.isUnit y)).ne_zero

theorem adelicValuation_unitEmbedding (w : HeightOneSpectrum (𝓞 E)) (a : Eˣ) :
    vl w (FiniteAdeleRing.unitEmbedding (𝓞 E) E a) = w.valuation E a :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _

theorem exists_unit (f : ∀ w : HeightOneSpectrum (𝓞 E), w.adicCompletion E) (h0 : ∀ w, f w ≠ 0)
    (h1 : ∀ᶠ w in Filter.cofinite, Valued.v (f w) = 1) :
    ∃ y : (FiniteAdeleRing (𝓞 E) E)ˣ, ∀ w, (y : FiniteAdeleRing (𝓞 E) E) w = f w := by
  let a : FiniteAdeleRing (𝓞 E) E := ⟨f, h1.mono fun w hw => hw.le⟩
  have : IsUnit a := FiniteAdeleRing.isUnit_iff.2 ⟨h0, h1⟩
  exact ⟨this.unit, fun _ => rfl⟩

variable [IsCMField E]

theorem exists_at (w : Pl E) (a : w.adicCompletion E) (ha : a ≠ 0) : ∃ y, IsIdeleSupportedAt w a y := by
  classical
  obtain ⟨y, hy⟩ := exists_unit (E := E) (Function.update (fun _ => 1) w a) (fun v => by
    by_cases h : v = w
    · subst h; simpa using ha
    · simp [h]) ((Set.finite_singleton w).subset fun v hv => by
    by_contra h
    exact hv (by simp [Function.update_of_ne h]))
  exact ⟨y, by simp [hy], fun v hv => by simp [hy, hv]⟩

theorem exists_unif_at (w : Pl E) : ∃ ϖ y, Valued.v ϖ = exp (-1 : ℤ) ∧ IsIdeleSupportedAt w ϖ y := by
  obtain ⟨p, hp⟩ := exists_unif w
  obtain ⟨y, hy⟩ := exists_at w p (by rintro rfl; simp at hp; exact exp_ne_zero hp.symm)
  exact ⟨p, y, hp, hy⟩

theorem valuation_eq_exp_neg_count₂ {w : Pl E} {ϖ y} (h : Valued.v ϖ = exp (-1 : ℤ)) (hy : IsIdeleSupportedAt w ϖ y) (v : Pl E) :
    vl v y = exp (-(FractionalIdeal.count E v (w.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 E)) E))) := by
  by_cases hv : v = w
  · subst hv; rw [FractionalIdeal.count_self, ← h, ← hy.1]; rfl
  · rw [FractionalIdeal.count_maximal_coprime E v (Ne.symm hv)]
    change Valued.v (y.val v) = _
    rw [hy.2 v hv]; simp

theorem cPl_cPl (w : Pl E) : conjPlace E (conjPlace E w) = w := by
  ext a
  have : IsCMField.ringOfIntegersComplexConj E (IsCMField.ringOfIntegersComplexConj E a) = a :=
    RingOfIntegers.ext (by simp)
  simp [conjPlace, HeightOneSpectrum.comap, this]

theorem adelicValuation_conj (C : AdConj E) (w : Pl E) (y) : vl w (C.u y) = vl (conjPlace E w) y := by
  conv_lhs => rw [← cPl_cPl w]
  exact C.val _ _

theorem u_u (C : AdConj E) (y) : C.u (C.u y) = y := Units.ext (C.invol _)

theorem mem_U1 {C : AdConj E} {y} : y ∈ U1 C ↔ y * C.u y = 1 := Iff.rfl

theorem delta_mem (C : AdConj E) (y) : y * (C.u y)⁻¹ ∈ U1 C := by
  rw [mem_U1, map_mul, map_inv, u_u]; simp [mul_assoc]

theorem top_of (T : Subgroup (Ad E)ˣ) (h1 : ∀ y, (∀ w, vl w y = 1) → y ∈ T)
    (h2 : ∀ w ϖ y, Valued.v ϖ = exp (-1 : ℤ) → IsIdeleSupportedAt w ϖ y → y ∈ T) (y : (Ad E)ˣ) : y ∈ T := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Finset (Pl E), ∀ w ∉ s, vl w y = 1 := by
    have := (FiniteAdeleRing.isUnit_iff.1 y.isUnit).2
    exact ⟨this.toFinset, fun w hw => by by_contra h; exact hw (this.mem_toFinset.2 h)⟩
  induction s using Finset.induction generalizing y with
  | empty => exact h1 y fun w => hs w (by simp)
  | insert v s hv ih =>
    obtain ⟨ϖ, z, hϖ, hz⟩ := exists_unif_at v
    have := ih (y * z ^ log (vl v y)) fun w hw => by
      rw [map_mul, map_zpow, valuation_eq_exp_neg_count₂ hϖ hz]
      by_cases h : w = v
      · subst h
        rw [FractionalIdeal.count_self, ← exp_zsmul]
        conv_lhs => rw [← exp_log (adelicValuation_ne_zero w y), ← exp_add]
        simp
      · rw [FractionalIdeal.count_maximal_coprime E w (Ne.symm h), hs w (by simp [h, hw])]; simp
    exact (T.mul_mem_cancel_right (T.zpow_mem (h2 v ϖ z hϖ hz) _)).1 this

theorem h90 (C : AdConj E) {x} (hx : x ∈ U1 C) :
    ∃ y, ∀ w, vl w (x * (y * (C.u y)⁻¹)⁻¹) = 1 := by
  classical
  have hxx : ∀ w, vl (conjPlace E w) x = (vl w x)⁻¹ := fun w => by
    have := congrArg (vl w) (mem_U1.1 hx)
    rw [map_mul, adelicValuation_conj, map_one] at this
    exact eq_inv_of_mul_eq_one_right this
  obtain ⟨y, hy⟩ := exists_unit (E := E) (fun w => if vl w x < 1 then x.val w else 1) (fun w => by
    split_ifs
    · exact (FiniteAdeleRing.isUnit_iff.1 x.isUnit).1 w
    · exact one_ne_zero) ((FiniteAdeleRing.isUnit_iff.1 x.isUnit).2.mono fun w hw => by
    split_ifs
    · exact hw
    · exact map_one _)
  have hv : ∀ w, vl w y = if vl w x < 1 then vl w x else 1 := fun w => by
    change Valued.v (y.val w) = _
    rw [hy]; split_ifs
    · rfl
    · exact map_one _
  refine ⟨y, fun w => ?_⟩
  simp only [map_mul, map_inv, adelicValuation_conj, hv, hxx]
  have h0 := adelicValuation_ne_zero w x
  have h0' := zero_lt_iff.2 h0
  rcases lt_trichotomy (vl w x) 1 with h | h | h
  · simp [h, inv_lt_one₀ h0', h.not_gt, h0]
  · simp [h]
  · simp [h, inv_lt_one₀ h0', h.not_gt, h0]

theorem exists_bad : ∃ B : Finset (Pl E), ∀ w ∉ B, (Ideal.absNorm w.asIdeal).Prime →
    conjPlace E w ≠ w := by
  obtain ⟨x, hx⟩ : ∃ x : 𝓞 E, x - IsCMField.ringOfIntegersComplexConj E x ≠ 0 := by
    by_contra! h
    refine IsCMField.complexConj_ne_one E (AlgEquiv.ext fun e => ?_)
    have h' : ∀ a : 𝓞 E, IsCMField.complexConj E (algebraMap _ E a) = algebraMap _ E a := fun a =>
      (congrArg (algebraMap (𝓞 E) E) (sub_eq_zero.1 (h a))).symm
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) e
    simp [h']
  have hf := Ideal.finite_factors (I := Ideal.span {x - IsCMField.ringOfIntegersComplexConj E x})
    (by simpa using hx)
  refine ⟨hf.toFinset, fun w hw hp hc => hw (hf.mem_toFinset.2 ?_)⟩
  rw [Set.mem_ofPred_eq, Ideal.dvd_span_singleton]
  have := Fact.mk hp
  have h1 : (1 : 𝓞 E ⧸ w.asIdeal) ≠ 0 := by
    have := w.isPrime; exact one_ne_zero
  obtain ⟨n, hn⟩ := mem_multiples_of_prime_card (G := 𝓞 E ⧸ w.asIdeal) (p := Ideal.absNorm w.asIdeal)
    (g' := Ideal.Quotient.mk _ x) rfl h1
  have h2 : x - n ∈ w.asIdeal := by
    rw [← Ideal.Quotient.eq, ← hn]; simp
  have h3 : x - n ∈ (conjPlace E w).asIdeal := by rw [hc]; exact h2
  have h4 : IsCMField.ringOfIntegersComplexConj E x - n ∈ w.asIdeal := by
    simpa [conjPlace, HeightOneSpectrum.comap] using h3
  simpa using w.asIdeal.sub_mem h2 h4

theorem val_span (v : Pl E) {x : 𝓞 E} (hx : x ≠ 0) : v.valuation E (algebraMap _ E x) =
    exp (-(FractionalIdeal.count E v ((Ideal.span {x} : Ideal (𝓞 E)) :
      FractionalIdeal (nonZeroDivisors (𝓞 E)) E))) := by
  rw [FractionalIdeal.count_coe E v (by simpa using hx), ← v.intValuation_if_neg hx]
  exact v.valuation_of_algebraMap x

theorem lemma61 (H : ClassCheb) : ExistsSplitUniformiserPlaces := by
  classical
  intro E _ _ _ C B
  obtain ⟨B₀, hB₀⟩ := exists_bad (E := E)
  choose f hf1 hf2 hf3 using H E (B₀ ∪ B ∪ B.image (conjPlace E))
  simp only [Finset.mem_union, not_or, Finset.mem_image, not_exists, not_and] at hf1
  refine ⟨Finset.univ.image f, ⟨f 1, by simp⟩, fun w hw => ?_, fun x hx => ?_⟩
  · obtain ⟨κ, -, rfl⟩ := Finset.mem_image.1 hw
    exact ⟨hB₀ _ (hf1 κ).1.1 (hf2 κ), (hf1 κ).1.2, fun h => (hf1 κ).2 _ h (cPl_cPl _)⟩
  set Z := Subgroup.closure {z | ∃ w ∈ Finset.univ.image f, ∃ ϖ y,
    Valued.v ϖ = WithZero.exp (-1 : ℤ) ∧ IsIdeleSupportedAt w ϖ y ∧ z = y * (C.u y)⁻¹} with hZ
  let e := FiniteAdeleRing.unitEmbedding (𝓞 E) E
  let cE : Eˣ →* Eˣ := Units.map (IsCMField.complexConj E).toRingEquiv.toRingHom.toMonoidHom
  have hue : ∀ a, C.u (e a) = e (cE a) := fun a => Units.ext (C.ext a)
  let S : Subgroup (Ad E)ˣ :=
    { carrier := {x | ∃ a : Eˣ, a * cE a = 1 ∧ ∃ k ∈ U1 C, (∀ w, vl w k = 1) ∧ ∃ h ∈ Z,
        x = e a * h * k}
      one_mem' := ⟨1, by simp, 1, one_mem _, by simp, 1, one_mem _, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, k, hk, hk', h, hh, rfl⟩ ⟨a', ha', k', hk2, hk2', h', hh', rfl⟩
        refine ⟨a * a', by rw [map_mul, mul_mul_mul_comm, ha, ha', one_mul], k * k',
          mul_mem hk hk2, fun w => by rw [map_mul, hk', hk2', one_mul], h * h', mul_mem hh hh', ?_⟩
        rw [map_mul, mul_mul_mul_comm, mul_mul_mul_comm (e a)]
      inv_mem' := by
        rintro _ ⟨a, ha, k, hk, hk', h, hh, rfl⟩
        exact ⟨a⁻¹, by rw [map_inv, ← mul_inv, ha, inv_one], k⁻¹, inv_mem hk,
          fun w => by rw [map_inv, hk', inv_one], h⁻¹, inv_mem hh, by rw [map_inv, mul_inv, mul_inv]⟩ }
  let δ : (Ad E)ˣ →* (Ad E)ˣ := MonoidHom.id _ * (C.u)⁻¹
  have hδ : ∀ y, δ y = y * (C.u y)⁻¹ := fun _ => rfl
  have hSk : ∀ k ∈ U1 C, (∀ w, vl w k = 1) → k ∈ S := fun k h1 h2 =>
    ⟨1, by simp, k, h1, h2, 1, one_mem _, by simp⟩
  have h1 : ∀ y, (∀ w, vl w y = 1) → y ∈ S.comap δ := fun y hy =>
    hSk _ (delta_mem C y) fun w => by simp [hδ, adelicValuation_conj, hy]
  have h2 : ∀ a, e a ∈ S.comap δ := fun a =>
    ⟨a * (cE a)⁻¹, by
      have : cE (cE a) = a := Units.ext (IsCMField.complexConj_apply_apply E _)
      rw [map_mul, map_inv, this]; simp [mul_assoc], 1, one_mem _, by simp, 1, one_mem _,
      by simp [hδ, hue]⟩
  have h3 : ∀ y, y ∈ S.comap δ := top_of _ h1 fun w ϖ y hϖ hy => by
    set κ := ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩ with hκ
    obtain ⟨a, b, ha, hb, hab⟩ := ClassGroup.mk0_eq_mk0_iff.1 ((hf3 κ).trans hκ)
    obtain ⟨ϖ', z, hϖ', hz⟩ := exists_unif_at (f κ)
    have hzS : z ∈ S.comap δ := ⟨1, by simp, 1, one_mem _, by simp, _,
      Subgroup.subset_closure ⟨f κ, by simp, ϖ', z, hϖ', hz, rfl⟩, by simp [hδ]⟩
    let a' : Eˣ := Units.mk0 (algebraMap _ E a) (by simpa using ha)
    let b' : Eˣ := Units.mk0 (algebraMap _ E b) (by simpa using hb)
    have h4 : e b' * y * (e a' * z)⁻¹ ∈ S.comap δ := h1 _ fun v => by
      have hc := congrArg (fun I : Ideal (𝓞 E) =>
        FractionalIdeal.count E v (I : FractionalIdeal (nonZeroDivisors (𝓞 E)) E)) hab
      simp only [FractionalIdeal.coeIdeal_mul] at hc
      rw [FractionalIdeal.count_mul E v (FractionalIdeal.coeIdeal_ne_zero.2 (by simpa using ha))
        (by simpa using (f κ).ne_bot),
        FractionalIdeal.count_mul E v (FractionalIdeal.coeIdeal_ne_zero.2 (by simpa using hb))
        (by simpa using w.ne_bot)] at hc
      rw [map_mul, map_inv, map_mul, map_mul, adelicValuation_unitEmbedding, adelicValuation_unitEmbedding, valuation_eq_exp_neg_count₂ hϖ hy, valuation_eq_exp_neg_count₂ hϖ' hz]
      change v.valuation E (algebraMap _ E b) * _ * (v.valuation E (algebraMap _ E a) * _)⁻¹ = 1
      rw [val_span v ha, val_span v hb, ← exp_add, ← exp_add, ← neg_add, ← neg_add, hc,
        mul_inv_cancel₀ exp_ne_zero]
    exact ((S.comap δ).mul_mem_cancel_left (h2 b')).1
      (((S.comap δ).mul_mem_cancel_right (inv_mem (mul_mem (h2 a') hzS))).1 h4)
  obtain ⟨y, hy⟩ := h90 C hx
  have h5 : x ∈ S := (S.mul_mem_cancel_right (inv_mem (h3 y))).1
    (hSk _ (mul_mem hx (inv_mem (delta_mem C y))) hy)
  obtain ⟨a, ha, k, hk, hk', h, hh, rfl⟩ := h5
  exact ⟨a, congrArg Units.val ha, k, hk, hk', h, hh, rfl⟩

end AutomorphyLiftingStatement
end
section

open NumberField IsDedekindDomain WithZero
open scoped WithZeroTopology

namespace AutomorphyLiftingStatement

variable {E : Type} [Field E] [NumberField E]

theorem exists_phi (c : E →+* E) (v w : HeightOneSpectrum (𝓞 E))
    (h : ∀ e, w.valuation E (c e) = v.valuation E e) :
    ∃ φ : v.adicCompletion E →+* w.adicCompletion E, Continuous φ ∧
      (∀ e : E, φ (algebraMap E _ e) = algebraMap E _ (c e)) ∧ ∀ x, Valued.v (φ x) = Valued.v x := by
  let f : WithVal (v.valuation E) →+* w.adicCompletion E :=
    ((algebraMap E _).comp c).comp (WithVal.equiv _).toRingHom
  have hv : ∀ (u : HeightOneSpectrum (𝓞 E)) (e : E),
      Valued.v (algebraMap E (u.adicCompletion E) e) = u.valuation E e := fun u =>
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' u
  have hf : Continuous f := by
    refine continuous_of_continuousAt_zero f fun s hs => ?_
    rw [map_zero] at hs
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 hs
    have hc : Continuous (Valued.v : WithVal (v.valuation E) → _) :=
      Valued.continuous_valuation_of_surjective (.of_comp (g := (WithVal.equiv _).symm)
        (v.valuation_surjective E))
    have := (hc.tendsto' 0 0 (map_zero _))
      (WithZeroTopology.Iio_mem_nhds_zero (γ := MonoidWithZeroHom.ValueGroup₀.embedding γ.val) (by simp))
    refine Filter.mem_map.2 (Filter.mem_of_superset (Filter.mem_map.1 this) fun x hx => hγ ?_)
    rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
    exact ((hv w _).trans (h _)).trans_lt hx
  let φ := (UniformSpace.Completion.extensionHom f hf).comp
    (HeightOneSpectrum.adicCompletion.equiv E v).toRingHom
  have h1 : Continuous φ := UniformSpace.Completion.continuous_extension.comp
    (HeightOneSpectrum.adicCompletion.continuous_toCompletion E v)
  have h2 : ∀ e : E, φ (algebraMap E _ e) = algebraMap E _ (c e) := fun e =>
    UniformSpace.Completion.extensionHom_coe f hf ((WithVal.equiv _).symm e)
  refine ⟨φ, h1, h2, fun x => ?_⟩
  refine (HeightOneSpectrum.denseRange_algebraMap E v).induction_on x (isClosed_eq
    ((Valued.continuous_valuation_of_surjective (w.valuedAdicCompletion_surjective E)).comp h1)
    (Valued.continuous_valuation_of_surjective (v.valuedAdicCompletion_surjective E))) fun e => ?_
  rw [h2, hv, hv, h]

variable [IsCMField E]

theorem val_cPl (w : Pl E) (e : E) :
    w.valuation E (IsCMField.complexConj E e) = (conjPlace E w).valuation E e := by
  have H : ∀ r : 𝓞 E, w.valuation E (IsCMField.complexConj E (algebraMap _ E r)) =
      (conjPlace E w).valuation E (algebraMap _ E r) := fun r => by
    let σ := (IsCMField.ringOfIntegersComplexConj E).toRingEquiv
    change w.valuation E (σ r) = (conjPlace E w).valuation E r
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap]
    have key : ∀ n : ℕ, w.intValuation (σ r) ≤ exp (-(n : ℤ)) ↔
        (conjPlace E w).intValuation r ≤ exp (-(n : ℤ)) := fun n => by
      rw [HeightOneSpectrum.intValuation_le_pow_iff_mem,
        HeightOneSpectrum.intValuation_le_pow_iff_mem, ← Ideal.mem_comap, ← Ideal.map_symm,
        Ideal.map_pow, Ideal.map_symm]
      rfl
    by_cases hr : r = 0
    · simp [hr]
    have h1 := w.intValuation_if_neg (r := σ r) (by simpa using hr)
    have h2 := (conjPlace E w).intValuation_if_neg hr
    exact le_antisymm (h2.ge.trans' ((key _).2 h2.le)) (h1.ge.trans' ((key _).1 h1.le))
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) e
  simp only [map_div₀, H]

theorem adConjExists : AdConjExists := by
  intro E _ _ _
  choose φ h1 h2 h3 using exists_phi (E := E) (IsCMField.complexConj E).toRingEquiv.toRingHom
  have hi : Function.Injective (conjPlace E) := Function.LeftInverse.injective cPl_cPl
  let c : Ad E →+* Ad E :=
    { toFun := fun x => ⟨fun w => φ (conjPlace E w) w (val_cPl w) (x (conjPlace E w)),
        (hi.tendsto_cofinite.eventually x.2).mono fun w hw => (h3 _ _ _ _).le.trans hw⟩
      map_one' := FiniteAdeleRing.ext _ fun w => map_one (φ (conjPlace E w) w (val_cPl w))
      map_zero' := FiniteAdeleRing.ext _ fun w => map_zero (φ (conjPlace E w) w (val_cPl w))
      map_mul' := fun x y => FiniteAdeleRing.ext _ fun w => map_mul (φ (conjPlace E w) w (val_cPl w)) _ _
      map_add' := fun x y => FiniteAdeleRing.ext _ fun w => map_add (φ (conjPlace E w) w (val_cPl w)) _ _ }
  have hcc : ∀ x, c (c x) = x := fun x => FiniteAdeleRing.ext _ fun w => by
    have : ∀ u v h h', u = w → φ v w h (φ u v h' (x u)) = x w := by
      rintro u v h h' rfl
      refine (HeightOneSpectrum.denseRange_algebraMap E u).induction_on (x u)
        (isClosed_eq ((h1 _ _ _).comp (h1 _ _ _)) continuous_id) fun e => ?_
      rw [h2, h2]
      exact congrArg _ (IsCMField.complexConj_apply_apply E e)
    exact this _ _ _ _ (cPl_cPl w)
  refine ⟨⟨RingEquiv.ofRingHom c c (RingHom.ext hcc) (RingHom.ext hcc), hcc,
    fun a => FiniteAdeleRing.ext _ fun w => h2 _ _ _ a, fun x w => ?_⟩⟩
  refine (h3 _ _ (val_cPl _) (x (conjPlace E (conjPlace E w)))).trans ?_
  rw [cPl_cPl]

end AutomorphyLiftingStatement
end
section

open NumberField IsDedekindDomain WithZero Matrix

namespace AutomorphyLiftingStatement

set_option linter.unusedSectionVars false

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem val_span' (v : Pl E) {a : E} (ha : a ≠ 0) : v.valuation E a =
    exp (-(FractionalIdeal.count E v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 E)) a))) := by
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) a
  have hy0 := nonZeroDivisors.ne_zero hy
  have hx : x ≠ 0 := by rintro rfl; simp at ha
  rw [map_div₀, val_span v hx, val_span v hy0, ← FractionalIdeal.spanSingleton_div_spanSingleton,
    ← FractionalIdeal.coeIdeal_span_singleton, ← FractionalIdeal.coeIdeal_span_singleton,
    div_eq_mul_inv (_ : FractionalIdeal _ E), FractionalIdeal.count_mul E v
      (FractionalIdeal.coeIdeal_ne_zero.2 (by simpa using hx))
      (inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.2 (by simpa using hy0))),
    FractionalIdeal.count_inv, ← exp_sub]
  congr 1; ring

theorem idele_fin : ∃ X : Finset (Ad E)ˣ, ∀ y, ∃ z ∈ X, ∃ a : Eˣ,
    ∀ v, vl v (y * (FiniteAdeleRing.unitEmbedding (𝓞 E) E a * z)⁻¹) = 1 := by
  classical
  let T : Subgroup (Ad E)ˣ :=
    { carrier := {y | ∃ I : (FractionalIdeal (nonZeroDivisors (𝓞 E)) E)ˣ,
        ∀ v, vl v y = exp (-(FractionalIdeal.count E v I.val))}
      one_mem' := ⟨1, fun v => by simp [FractionalIdeal.count_one]⟩
      mul_mem' := by
        rintro y z ⟨I, hI⟩ ⟨J, hJ⟩
        exact ⟨I * J, fun v => by rw [map_mul, hI, hJ, Units.val_mul,
          FractionalIdeal.count_mul E v I.ne_zero J.ne_zero, neg_add, exp_add]⟩
      inv_mem' := by
        rintro y ⟨I, hI⟩
        exact ⟨I⁻¹, fun v => by rw [map_inv, hI, Units.val_inv_eq_inv_val,
          FractionalIdeal.count_inv, ← WithZero.exp_neg]⟩ }
  have hT := top_of T (fun y hy => ⟨1, fun v => by simp [hy, FractionalIdeal.count_one]⟩)
    fun w ϖ y h1 h2 => ⟨Units.mk0 _ (FractionalIdeal.coeIdeal_ne_zero.2 w.ne_bot), valuation_eq_exp_neg_count₂ h1 h2⟩
  choose I hI using hT
  let Q := (FractionalIdeal (nonZeroDivisors (𝓞 E)) E)ˣ ⧸ (toPrincipalIdeal (𝓞 E) E).range
  have : Finite Q := Finite.of_equiv _ (ClassGroup.equiv (R := 𝓞 E) E).toEquiv
  have := Fintype.ofFinite Q
  let q : (Ad E)ˣ → Q := fun y => QuotientGroup.mk (I y)
  refine ⟨Finset.univ.image (Function.invFun q), fun y => ⟨Function.invFun q (q y), by simp, ?_⟩⟩
  obtain ⟨a, ha⟩ := QuotientGroup.eq.1 (Function.invFun_eq (f := q) ⟨y, rfl⟩)
  refine ⟨a, fun v => ?_⟩
  rw [eq_inv_mul_iff_mul_eq] at ha
  rw [map_mul, map_inv, map_mul, adelicValuation_unitEmbedding, val_span' v a.ne_zero, hI, hI, ← ha, Units.val_mul,
    coe_toPrincipalIdeal, FractionalIdeal.count_mul E v (Units.ne_zero _)
      (FractionalIdeal.spanSingleton_ne_zero_iff.2 a.ne_zero), neg_add, exp_add, mul_comm (exp _),
    mul_inv_cancel₀ (mul_ne_zero exp_ne_zero exp_ne_zero)]

theorem isAt_unique {w : Pl E} {a y y'} (h : IsIdeleSupportedAt w a y) (h' : IsIdeleSupportedAt w a y') : y = y' :=
  Units.ext (FiniteAdeleRing.ext _ fun v => by
    by_cases hv : v = w
    · subst hv; rw [h.1, h'.1]
    · rw [h.2 v hv, h'.2 v hv])

theorem isAt_mul {w : Pl E} {a b y z} (h : IsIdeleSupportedAt w a y) (h' : IsIdeleSupportedAt w b z) : IsIdeleSupportedAt w (a * b) (y * z) :=
  ⟨by rw [← h.1, ← h'.1]; rfl, fun v hv => by
    change y.val v * z.val v = 1
    rw [h.2 v hv, h'.2 v hv, one_mul]⟩

theorem delta_at (C : AdConj E) {w : Pl E} (hw : conjPlace E w ≠ w) {a y} (h : IsIdeleSupportedAt w a y) :
    (y * (C.u y)⁻¹).val w = a := by
  have h1 : (C.u y).val w = 1 := by
    have := C.val (y.val - 1) (conjPlace E w)
    rw [cPl_cPl, map_sub, map_one] at this
    have h2 : (y.val - 1) (conjPlace E w) = 0 := sub_eq_zero.2 (h.2 _ hw)
    rw [h2, map_zero, map_eq_zero] at this
    exact sub_eq_zero.1 this
  have h3 : (y * (C.u y)⁻¹).val w * (C.u y).val w = y.val w :=
    congrArg (fun z : (Ad E)ˣ => z.val w) (inv_mul_cancel_right y (C.u y))
  rw [h1, mul_one, h.1] at h3
  exact h3

theorem exists_iota (C : AdConj E) (w : Pl E) :
    ∃ ι : GL (Fin 1) (w.adicCompletion E) →* U1 C,
      ∀ x y, IsIdeleSupportedAt w x.val.det y → (ι x).val = y * (C.u y)⁻¹ := by
  choose Y hY using fun x : GL (Fin 1) (w.adicCompletion E) => exists_at w x.val.det x.det_ne_zero
  refine ⟨MonoidHom.mk' (fun x => ⟨_, delta_mem C (Y x)⟩) fun x x' => Subtype.ext ?_,
    fun x y hy => by rw [← isAt_unique (hY x) hy]; rfl⟩
  have : Y (x * x') = Y x * Y x' :=
    isAt_unique (hY _) (by rw [Units.val_mul, det_mul]; exact isAt_mul (hY x) (hY x'))
  simp only [this, map_mul, mul_inv, Subgroup.coe_mul, mul_mul_mul_comm]

theorem unit_fin : {b : unitary E | ∀ v : Pl E, v.valuation E (b : E) = 1}.Finite := by
  refine Set.Finite.of_finite_image (f := fun b : unitary E => (b : E)) ?_
    Subtype.val_injective.injOn
  refine (Embeddings.finite_of_norm_le E ℂ 1).subset ?_
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one E (b : E) fun v => (hb v).le
  refine ⟨(hr ▸ r.2 : IsIntegral ℤ (b : E)), fun φ => ?_⟩
  have := congrArg (fun z => ‖φ z‖) b.2.2
  change ‖φ (b * IsCMField.complexConj E b)‖ = _ at this
  rw [map_mul, IsCMField.complexEmbedding_complexConj, norm_mul, Complex.norm_conj, map_one,
    norm_one] at this
  nlinarith [norm_nonneg (φ b)]

end AutomorphyLiftingStatement
end
section

open NumberField IsDedekindDomain WithZero Matrix

namespace AutomorphyLiftingStatement

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

def transl {G O : Type} [CommGroup G] [CommRing O] (Γ K : Subgroup G) (θ : K →* O) (g : G) :
    Module.End O (CellEstimates.HeckeCongruences.forms Γ K θ) where
  toFun f := ⟨fun x => f.1 (x * g), fun γ hγ x => by
      simp only [mul_assoc, f.2.1 γ hγ],
    fun x k => by simp only [mul_right_comm x k g, f.2.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem hecke_transl {G O : Type} [CommGroup G] [CommRing O] (Γ K : Subgroup G) (θ : K →* O)
    (p : CellEstimates.HeckeCongruences.Place K θ) {g : G} (hg : g ∈ p.loc) :
    CellEstimates.HeckeCongruences.IsHecke p g {g} (transl Γ K θ g) :=
  ⟨hg, fun j hj => ⟨1, one_mem _, 1, one_mem _, by simpa using hj⟩, fun u hu v hv =>
    ⟨g, ⟨by simp, by rw [mul_comm u g, mul_assoc, inv_mul_cancel_left]; exact mul_mem hu hv⟩,
      fun j hj => by simpa using hj.1⟩, fun f x => by simp [transl]⟩

theorem adelic_nonempty (t₁ t₂ : ℕ) (ζ : ℂ) (C : AdConj E) (W : Finset (Pl E))
    (hW : ∀ w ∈ W, conjPlace E w ≠ w) :
    Nonempty (@Adelic 1 t₁ t₂ ζ E _ _ _ C W E _ _ _ (U1 C) _ ⊥) := by
  classical
  let _ : TopologicalSpace (U1 C) := ⊥
  have : DiscreteTopology (U1 C) := ⟨rfl⟩
  let e := FiniteAdeleRing.unitEmbedding (𝓞 E) E
  have he : Function.Injective e := fun a b h => by
    obtain ⟨v⟩ : Nonempty (Pl E) := by
      obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 E)
      exact ⟨⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP
        (RingOfIntegers.not_isField E)⟩⟩
    exact Units.ext ((algebraMap E (v.adicCompletion E)).injective
      (congrArg (fun z : (Ad E)ˣ => z.val v) h))
  let reducedNorm₂ : unitary E →* Eˣ := Unitary.toUnits
  let j : unitary E →* U1 C := (e.comp reducedNorm₂).codRestrict _ fun b => mem_U1.2 (Units.ext (by
    change algebraMap E (Ad E) b * C.c (algebraMap E (Ad E) b) = 1
    rw [C.ext, ← map_mul]
    exact (congrArg _ b.2.2).trans (map_one _)))
  let K : Subgroup (U1 C) :=
    { carrier := {x | ∀ w, vl w x.val = 1}
      one_mem' := fun w => map_one _
      mul_mem' := fun {a b} ha hb w => by rw [Subgroup.coe_mul, map_mul, ha, hb, one_mul]
      inv_mem' := fun {a} ha w => by rw [Subgroup.coe_inv, map_inv, ha, inv_one] }
  choose ι hι using exists_iota C
  have hat : ∀ w ∈ W, ∀ x, (ι w x).val.val w = x.val 0 0 := fun w hw x => by
    obtain ⟨y, hy⟩ := exists_at w x.val.det x.det_ne_zero
    rw [hι w x y hy, delta_at C (hW w hw) hy, det_fin_one]
  choose ϖ hϖ using fun w : Pl E => exists_unif w
  have hϖ0 : ∀ w, (diagonal fun i : Fin 1 => if i.val = 0 then ϖ w else 1).det ≠ 0 := fun w h => by
    have := hϖ w
    simp only [det_fin_one, diagonal_apply_eq, Fin.val_zero, if_true] at h
    rw [h, map_zero] at this; exact exp_ne_zero this.symm
  let p : W × Bool → CellEstimates.HeckeCongruences.Place K (1 : K →* CellEstimates.HeckeCongruences.cyc ζ) := fun i =>
    { loc := (ι i.1).range, away := K, away_le := le_rfl, comm := fun _ _ _ _ => mul_comm _ _
      split := fun k hk => ⟨1, one_mem _, k, hk, by simp⟩, triv := fun _ _ => rfl }
  let g0 : W → U1 C := fun w => ι w (GeneralLinearGroup.mkOfDetNeZero _ (hϖ0 w))
  let g : W × Bool → U1 C := fun i => if i.2 then g0 i.1 else (g0 i.1)⁻¹
  have hg : ∀ i, g i ∈ (p i).loc := by
    rintro ⟨w, _ | _⟩
    · exact (ι w).range.inv_mem ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  refine ⟨{
    central := inferInstance, dim := by simp, second_kind := fun _ => rfl, top := inferInstance
    j := j, j_inj := fun a b h => Unitary.toUnits_injective (he (congrArg Subtype.val h))
    K := K, K_open := isOpen_discrete _, θ := 1, θ_pow := by simp
    finite_cosets := ?_, finite_stab := fun x => ?_
    I := W × Bool, p := p, g := g, J := fun i => {g i}, T := fun i => transl _ _ _ (g i)
    hecke := fun i => hecke_transl _ _ _ _ (hg i)
    comm := fun i i' => LinearMap.ext fun f => Subtype.ext (funext fun x =>
      congrArg f.1 (mul_right_comm _ _ _))
    inv_mem := fun i => ⟨_, _, hecke_transl _ _ _ _ (inv_mem (hg i)),
      Algebra.subset_adjoin ⟨(i.1, !i.2), by rcases i with ⟨w, _ | _⟩ <;> simp [g]⟩⟩
    ι := fun w _ => ι w, ι_inj := fun w hw a b h => ?_, idx := fun w hw => (⟨w, hw⟩, true)
    loc_eq := fun _ _ => rfl, K_loc := fun w hw x => ?_
    g_eq := fun w hw => ⟨ϖ w, _, hϖ w, rfl, rfl⟩
    Nrd := (U1 C).subtype, Nrd_mem := fun x => x.2, reducedNorm₂ := reducedNorm₂, Nrd_j := fun _ => rfl
    Nrd_ι := fun w _ => hι w, Nrd_K := fun y hy h => ⟨⟨y, hy⟩, h, rfl⟩
    hasse := fun a ha _ => ⟨⟨a, (mul_comm _ _).trans ha, ha⟩, Units.ext rfl⟩
    approx := fun w hw x hx => subset_closure ⟨1, 1, map_one _, by simp, by
      rw [map_one, map_one, mul_one]; exact Subtype.ext hx⟩ }⟩
  · obtain ⟨X, hX⟩ := idele_fin (E := E)
    refine ⟨X.image fun z => ⟨_, delta_mem C z⟩, fun x => ?_⟩
    obtain ⟨y, hy⟩ := h90 C x.2
    obtain ⟨z, hz, a, ha⟩ := hX y
    let a' : Eˣ := Units.map (IsCMField.complexConj E).toRingEquiv.toRingHom.toMonoidHom a
    have hue : C.u (e a) = e a' := Units.ext (C.ext a)
    have hb : (a : E) / a' * IsCMField.complexConj E (a / a') = 1 := by
      have h0 : IsCMField.complexConj E a ≠ 0 := a'.ne_zero
      change (a : E) / IsCMField.complexConj E a *
        IsCMField.complexConj E (a / IsCMField.complexConj E a) = 1
      rw [map_div₀, IsCMField.complexConj_apply_apply]
      field_simp
    let b : unitary E := ⟨a / a', (mul_comm _ _).trans hb, hb⟩
    have hjb : (j b).val = e a * (e a')⁻¹ := by
      rw [← map_inv, ← map_mul]; exact congrArg e (Units.ext (by simp [reducedNorm₂, b, div_eq_mul_inv]))
    refine ⟨j b, ⟨b, rfl⟩, ⟨_, delta_mem C z⟩, Finset.mem_image_of_mem _ hz,
      (j b * ⟨_, delta_mem C z⟩)⁻¹ * x, fun w => ?_, (mul_inv_cancel_left _ _).symm⟩
    have h1 := ha w
    have h2 := ha (conjPlace E w)
    rw [← adelicValuation_conj C] at h2
    have : ((j b * ⟨_, delta_mem C z⟩)⁻¹ * x : U1 C).val = (x * (y * (C.u y)⁻¹)⁻¹) *
        (y * (e a * z)⁻¹) * (C.u (y * (e a * z)⁻¹))⁻¹ := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, hjb, map_mul, map_inv, hue]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
    rw [this, map_mul, map_mul, map_inv, hy, h1, h2]; simp
  · refine (unit_fin.image j).subset ?_
    rintro k ⟨hk, b, hb⟩
    rw [mul_inv_cancel_comm] at hb
    subst hb
    exact ⟨b, fun v => (adelicValuation_unitEmbedding v (reducedNorm₂ b)).symm.trans (hk v), rfl⟩
  · ext i i'
    rw [Subsingleton.elim i 0, Subsingleton.elim i' 0, ← hat w hw, ← hat w hw, h]
  · constructor
    · intro h
      have h1 : Valued.v (x.val 0 0) = 1 := hat w hw x ▸ h w
      have h2 : IsUnit (⟨x.val 0 0, h1.le⟩ : w.adicCompletionIntegers E) :=
        HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.2 h1
      refine ⟨((isUnit_iff_isUnit_det (Matrix.of fun _ _ : Fin 1 => ⟨x.val 0 0, h1.le⟩)).2
        (by rwa [det_fin_one])).unit, ?_⟩
      ext i i'
      rw [Subsingleton.elim i 0, Subsingleton.elim i' 0]; rfl
    · rintro ⟨M, rfl⟩ v
      obtain ⟨y, hy⟩ := exists_at w _ (GeneralLinearGroup.map
        (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)) M).det_ne_zero
      have hy1 : ∀ u, vl u y = 1 := fun u => by
        change Valued.v (y.val u) = 1
        by_cases hu : u = w
        · subst hu
          rw [hy.1, det_fin_one]
          exact HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.1
            (det_fin_one M.val ▸ (isUnit_iff_isUnit_det _).1 M.isUnit)
        · rw [hy.2 u hu, map_one]
      rw [hι w _ y hy, map_mul, map_inv, adelicValuation_conj, hy1, hy1]; simp

end AutomorphyLiftingStatement

end
section

open NumberField Polynomial IntermediateField

namespace AutomorphyLiftingStatement

theorem indep {E B ι : Type} [Field E] [DivisionRing B] [Algebra E B] [Algebra.IsCentral E B]
    (c : ι → B) (hc : LinearIndependent E c) (s : Finset ι) :
    ∀ a : ι → B, (∀ b, ∑ j ∈ s, a j * b * c j = 0) → ∀ j ∈ s, a j = 0 := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    intro a h i hi
    by_contra hne
    set a' : ι → B := fun j => (a i)⁻¹ * a j with ha'
    have h' : ∀ b, ∑ j ∈ s, a' j * b * c j = 0 := fun b => by
      simp only [ha', mul_assoc]
      rw [← Finset.mul_sum]; simp only [← mul_assoc]; rw [h b, mul_zero]
    have hi' : a' i = 1 := inv_mul_cancel₀ hne
    have descentField1 : ∀ j ∈ s, ∃ e : E, algebraMap E B e = a' j := fun j hj => by
      have : a' j ∈ Subalgebra.center E B := by
        rw [Subalgebra.mem_center_iff]
        intro d
        by_cases hji : j = i
        · rw [hji, hi', mul_one, one_mul]
        have := ih (s.erase i) (Finset.erase_ssubset hi) (fun j => d * a' j - a' j * d) (fun b => by
          rw [Finset.sum_erase _ (by simp [hi'])]
          have h1 := h' (d * b)
          have h2 : ∑ j ∈ s, d * (a' j * b * c j) = 0 := by rw [← Finset.mul_sum, h' b, mul_zero]
          simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc] at h1 h2 ⊢
          rw [h1, h2, sub_self]) j (Finset.mem_erase.2 ⟨hji, hj⟩)
        exact sub_eq_zero.1 this
      exact Algebra.mem_bot.1 (Algebra.IsCentral.out this)
    choose! e he using descentField1
    have h1 : ∑ j ∈ s, e j • c j = 0 := by
      rw [← h' 1]
      exact Finset.sum_congr rfl fun j hj => by rw [Algebra.smul_def, he j hj, mul_one]
    have := linearIndependent_iff'.1 hc s e h1 i hi
    have h2 := he i hi
    rw [this, map_zero, hi'] at h2
    exact zero_ne_one h2

theorem deg_ge {E L : Type} [Field E] [NumberField E] [Field L] [Algebra E L] [FiniteDimensional E L]
    {t : ℕ} (ht : t.Prime) (hd : ¬ (t : ℤ) ∣ discr E) {z : L} (hz : IsPrimitiveRoot z t) :
    t - 1 ≤ Module.finrank E L := by
  have : Fact t.Prime := ⟨ht⟩
  have : NumberField L := NumberField.of_module_finite E L
  let f : E →ₐ[ℚ] L := (algebraMap E L).toRatAlgHom
  have hc : IsCyclotomicExtension {t} ℚ ℚ⟮z⟯ := hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : IsGalois ℚ ℚ⟮z⟯ := IsCyclotomicExtension.isGalois {t} ℚ _
  have e : E ≃ₐ[ℚ] f.fieldRange := f.equivFieldRange
  have h1 : IsCoprime (discr ℚ⟮z⟯) (discr f.fieldRange) := by
    rw [IsCyclotomicExtension.Rat.discr_prime t ℚ⟮z⟯, ← discr_eq_discr_of_algEquiv E e]
    refine IsCoprime.mul_left (IsCoprime.pow_left (isCoprime_one_left.neg_left)) (IsCoprime.pow_left ?_)
    exact ((Nat.prime_iff_prime_int.1 ht).coprime_iff_not_dvd).2 hd
  have h2 := (linearDisjoint_of_isGalois_isCoprime_discr _ _ _ h1).finrank_sup
  rw [IsCyclotomicExtension.finrank (n := t) ℚ⟮z⟯ (cyclotomic.irreducible_rat ht.pos),
    Nat.totient_prime ht, ← e.toLinearEquiv.finrank_eq] at h2
  have h3 : Module.finrank ℚ ↥(ℚ⟮z⟯ ⊔ f.fieldRange) ≤ Module.finrank ℚ L :=
    Submodule.finrank_le (ℚ⟮z⟯ ⊔ f.fieldRange).toSubmodule
  rw [h2, ← Module.finrank_mul_finrank ℚ E L, mul_comm] at h3
  exact Nat.le_of_mul_le_mul_left h3 Module.finrank_pos

theorem noOrder : NoOrder := by
  intro E B _ _ _ _ _ m t hm hdim ht hmt hd x hx
  have : FiniteDimensional E B := Module.finite_of_finrank_pos (by rw [hdim]; positivity)
  have hint : IsIntegral E x := Algebra.IsIntegral.isIntegral x
  set p := minpoly E x with hp
  have : Fact (Irreducible p) := ⟨minpoly.irreducible hint⟩
  have hp0 : p ≠ 0 := minpoly.ne_zero hint
  let L := AdjoinRoot p
  let φ : L →ₐ[E] B := Ideal.Quotient.liftₐ _ (aeval x) fun a ha => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 ha
    simp [hp]
  have hφ : φ (AdjoinRoot.root p) = x := by
    change aeval x X = x
    simp
  have : FiniteDimensional E L := (AdjoinRoot.powerBasis hp0).finite
  have hn : Module.finrank E L = p.natDegree := (AdjoinRoot.powerBasis hp0).finrank
  have hz : IsPrimitiveRoot (AdjoinRoot.root p) t := by
    rw [← hx, ← hφ]
    have := orderOf_injective φ.toRingHom.toMonoidHom φ.injective (AdjoinRoot.root p)
    exact this ▸ IsPrimitiveRoot.orderOf _
  have h1 : t - 1 ≤ Module.finrank E L := deg_ge ht hd hz
  let : Module L B := Module.compHom B φ.toRingHom
  have hs : ∀ (l : L) (b : B), l • b = φ l * b := fun _ _ => rfl
  have : IsScalarTower E L B := ⟨fun e l b => by rw [hs, hs, map_smul, smul_mul_assoc]⟩
  have : Module.Finite L B := Module.Finite.of_restrictScalars_finite E L B
  let R : Module.End L B :=
    { toFun := fun b => b * x
      map_add' := fun a b => add_mul a b x
      map_smul' := fun l b => by simp only [hs, RingHom.id_apply, mul_assoc] }
  have hR : ∀ (j : ℕ) (b : B), (R ^ j) b = b * x ^ j := fun j => by
    induction j with
    | zero => simp
    | succ j ih => intro b; rw [pow_succ', Module.End.mul_apply, ih, pow_succ, ← mul_assoc]; rfl
  have h2 : p.natDegree ≤ Module.finrank L B := by
    by_contra! hlt
    have hch := LinearMap.aeval_self_charpoly R
    have hdeg := R.charpoly_natDegree
    rw [aeval_eq_sum_range' (n := p.natDegree) (by omega)] at hch
    have := indep (E := E) (fun j : Fin p.natDegree => x ^ (j : ℕ)) (linearIndependent_pow x)
      Finset.univ (fun j => φ (R.charpoly.coeff j)) (fun b => by
        have := LinearMap.congr_fun hch b
        rw [LinearMap.sum_apply, Finset.sum_range] at this
        simpa only [LinearMap.smul_apply, hR, hs, mul_assoc, LinearMap.zero_apply] using this)
      ⟨_, hlt⟩ (Finset.mem_univ _)
    simp only at this
    rw [← hdeg, R.charpoly_monic.coeff_natDegree, map_one] at this
    exact one_ne_zero this
  have h3 := Module.finrank_mul_finrank E L B
  rw [hdim] at h3
  have h4 : (m + 1) * (m + 1) ≤ m ^ 2 := by
    rw [← h3]; exact Nat.mul_le_mul (by omega) (by omega)
  nlinarith

end AutomorphyLiftingStatement
end
