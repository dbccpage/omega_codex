import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.Tower.MarkingByRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.Tower.PlacesAndProPQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.CentralisingLifts
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.ResidueAutomorphismLift

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open IntermediateField AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.W ProPGrothendieck.SurfaceActionWeightCriterion
section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {V : ValuationSubring K}
theorem exists_valuation_eq_of_fixed_by_stabilizer [IsAlgClosed k] (L : IntermediateField k K) [IsGalois L K] {y : K} {n : ℕ} (n0 : n ≠ 0) (y0 : y ≠ 0) (m : y ^ n ∈ L) (h : ∀ σ : K ≃ₐ[L] K, (∀ z, σ z ∈ V ↔ z ∈ V) → σ y = y) :
    ∃ a : L, V.valuation a.1 = V.valuation y := by
  classical
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := L) y)
  have : Normal L L⟮y⟯ := normal_iff_forall_map_le'.2 fun σ => map_le_iff_le_comap.2 (adjoin_simple_le_iff.2 (by
    obtain ⟨c, a, b⟩ := FourPuncturedLine.exists_rootOfUnity_apply_eq_mul₂ (a := σ) n0 (σ.commutes ⟨_, m⟩)
    obtain ⟨c, rfl⟩ := AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ (k := k) (IsAlgebraic.of_pow n0.bot_lt (a ▸ isAlgebraic_one))
    show σ y ∈ L⟮y⟯
    rw [b]
    exact mul_mem (L⟮y⟯.algebraMap_mem (algebraMap k L c)) (mem_adjoin_simple_self L y)))
  have : IsGalois L L⟮y⟯ := {}
  obtain ⟨W, hW⟩ : ∃ W : ValuationSubring L⟮y⟯, V.comap (algebraMap _ K) = W := ⟨_, rfl⟩
  have mW : ∀ z, algebraMap _ K z ∈ V ↔ z ∈ W := fun z => hW ▸ .rfl
  have ex : ∀ σ : L⟮y⟯ ≃ₐ[L] L⟮y⟯, ∃ b ∈ FinitelyGeneratedFields.cjB L⟮y⟯ (W.comap (algebraMap L _)), ¬ W.valuation b < 1 ∧ (σ ≠ 1 → W.valuation (σ b) < 1) := fun σ => by
    by_cases s : σ = 1
    · exact ⟨1, one_mem _, by simp, (· s |>.elim)⟩
    by_contra o
    have a := FinitelyGeneratedFields.map_mem_valuationSubring_of_valuation_lt_one_imp W W rfl σ fun b c d => by_contra fun e => o ⟨b, c, e, fun _ => d⟩
    have b : ∀ (i : ℕ), ∀ z ∈ W, (σ ^ i) z ∈ W := fun i => by
      induction i with
      | zero => exact fun _ => id
      | succ i ih => exact fun z c => by rw [pow_succ]; exact ih _ (a z c)
    obtain ⟨g, e⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := L⟮y⟯) V (V.comap (σ.liftNormal K : K →+* K)) (SetLike.ext fun z => (mW z).trans (Iff.trans ⟨a z, fun c => by
      have := b (orderOf σ - 1) _ c
      rwa [← AlgEquiv.mul_apply, ← pow_succ, Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one] at this⟩ ((mW _).symm.trans (by rw [← σ.liftNormal_commutes K z]; rfl))))
    have := h (σ.liftNormal K * g.restrictScalars L) e
    refine s (AlgEquiv.coe_toAlgHom_injective ((adjoin.powerBasis (Algebra.IsIntegral.isIntegral y)).algHom_ext (Subtype.ext ?_)))
    exact (σ.liftNormal_commutes K (AdjoinSimple.gen L y)).symm.trans ((congrArg (σ.liftNormal K) (g.commutes (AdjoinSimple.gen L y))).symm.trans this)
  choose b b1 b2 b3 using ex
  have le : ∀ σ τ : L⟮y⟯ ≃ₐ[L] L⟮y⟯, W.valuation (σ (b τ)) ≤ 1 := fun σ τ => (W.valuation_le_one_iff _).2 (FinitelyGeneratedFields.mem_iInf_valuationSubring_over_iff.1 (FinitelyGeneratedFields.map_mem_iInf_valuationSubring_over σ (b1 τ)) W rfl)
  obtain ⟨w, hw⟩ : ∃ w : L⟮y⟯, w.1 = y := ⟨AdjoinSimple.gen L y, rfl⟩
  have w0 : W.valuation w ≠ 0 := (map_ne_zero _).2 fun e => y0 (by rw [← hw, e]; rfl)
  have vw : ∀ σ : L⟮y⟯ ≃ₐ[L] L⟮y⟯, W.valuation (σ w) = W.valuation w := fun σ => (pow_left_inj₀ zero_le zero_le n0).1 (by
    rw [← map_pow, ← map_pow, ← map_pow, show w ^ n = algebraMap L _ ⟨_, m⟩ from Subtype.ext (congrArg (· ^ n) hw), σ.commutes])
  have e : W.valuation (algebraMap L _ (Algebra.trace L _ ((∏ τ, b τ) * w))) = W.valuation w := by
    have e1 : W.valuation ((∏ τ, b τ) * w) = W.valuation w := by rw [map_mul, map_prod, Finset.prod_eq_one fun τ _ => (show W.valuation (b τ) ≤ 1 from le 1 τ).eq_of_not_lt (b2 τ), one_mul]
    rw [trace_eq_sum_automorphisms, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1), AlgEquiv.one_apply, W.valuation.map_add_eq_of_lt_left, e1]
    rw [e1]
    refine W.valuation.map_sum_lt w0 fun σ o => ?_
    rw [map_mul, map_mul, vw, map_prod, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ σ)]
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 w0) (mul_lt_one_of_lt_of_le (b3 σ (Finset.ne_of_mem_erase o)) (Finset.prod_le_one' fun τ _ => le σ τ))
  exact ⟨_, (((valuation_map_le_iff_of_comap_eq _ hW _ w).2 e.le).antisymm ((valuation_map_le_iff_of_comap_eq _ hW w _).2 e.ge)).trans (congrArg V.valuation hw)⟩
variable [CharZero k] [IsAlgClosed k] (D : Derivation k K K) {L : IntermediateField k K} [Algebra (RatFunc k) L] [FiniteDimensional (RatFunc k) L] [IsScalarTower k (RatFunc k) L] {P : Place k L}
  (hP : V.comap (L.val : L →+* K) = P.1)
include hP
theorem logDeriv_sub_ord_mul_logDeriv_mem {S : Set K} {s : K} (s0 : s ≠ 0) (s1 : V.valuation s < 1) (ms : s ∈ S) (e : adjoin k S = L) (a : ∀ a ∈ S, a ∈ V ∧ D a ∈ V)
    (b : ∀ R : Subalgebra k K, S ⊆ R → (∀ z ∈ R, V.valuation z = 1 → z⁻¹ ∈ R) → ∀ a ∈ S, ∃ c, ∃ a' ∈ R, a = algebraMap k K c + s * a') (f : L) (f0 : f ≠ 0) : D f.1 / f.1 - FunctionFieldAdelesRiemannRoch.ord P f * (D s / s) ∈ V := by
  have cV : ∀ c, algebraMap k K c ∈ V := fun c => hP.ge (P.2.1 c)
  have le := fun {z} (m : z ∈ V) => (V.valuation_le_one_iff z).2 m
  have iv : ∀ z, V.valuation z = 1 → z⁻¹ ∈ V := fun z o => (V.valuation_le_one_iff _).1 (by simp [o])
  obtain ⟨R, r1, r2, r3⟩ : ∃ R : Subalgebra k K, S ⊆ R ∧ (∀ z ∈ R, V.valuation z = 1 → z⁻¹ ∈ R) ∧ ∀ R' : Subalgebra k K, S ⊆ R' → (∀ z ∈ R', V.valuation z = 1 → z⁻¹ ∈ R') → R ≤ R' :=
    ⟨sInf {R | S ⊆ R ∧ ∀ z ∈ R, V.valuation z = 1 → z⁻¹ ∈ R}, fun z m => Algebra.mem_sInf.2 fun R h => h.1 m, fun z m o => Algebra.mem_sInf.2 fun R h => h.2 z (Algebra.mem_sInf.1 m R h) o, fun R a b => sInf_le ⟨a, b⟩⟩
  have rL : ∀ z ∈ R, z ∈ L := r3 L.toSubalgebra (e ▸ subset_adjoin k S) fun z m _ => L.inv_mem m
  have rG : ∀ z ∈ R, z ∈ V ∧ D z ∈ V := r3 ⟨⟨⟨⟨{z | z ∈ V ∧ D z ∈ V}, fun x y => ⟨mul_mem x.1 y.1, by rw [D.leibniz]; exact add_mem (mul_mem x.1 y.2) (mul_mem y.1 x.2)⟩⟩, V.one_mem, by simp⟩,
    fun x y => ⟨add_mem x.1 y.1, by rw [map_add]; exact add_mem x.2 y.2⟩, V.zero_mem, by simp⟩, fun c => ⟨cV c, by simp⟩⟩ a fun z m o =>
      ⟨iv z o, by rw [D.leibniz_inv]; exact mul_mem (neg_mem (pow_mem (iv z o) 2)) m.2⟩
  have sm : ∀ z ∈ R, V.valuation (s * z) < 1 := fun z m => map_mul V.valuation _ _ ▸ mul_lt_one_of_lt_of_le s1 (le (rG z m).1)
  have rQ : ∀ z ∈ R, z ∈ R ∧ ∃ c, ∃ a' ∈ R, z = algebraMap k K c + s * a' := r3 ⟨⟨⟨⟨{z | z ∈ R ∧ ∃ c, ∃ a' ∈ R, z = algebraMap k K c + s * a'},
    fun {x y} ⟨i, c, u, m, g⟩ ⟨j, d, w, n, h⟩ => ⟨mul_mem i j, c * d, u * y + algebraMap k K c * w, add_mem (mul_mem m j) (mul_mem (R.algebraMap_mem c) n), by rw [g, h, map_mul]; ring⟩⟩, R.one_mem, 1, 0, R.zero_mem, by simp⟩,
    fun ⟨i, c, u, m, g⟩ ⟨j, d, w, n, h⟩ => ⟨add_mem i j, c + d, u + w, add_mem m n, by rw [g, h, map_add]; ring⟩, R.zero_mem, 0, 0, R.zero_mem, by simp⟩, fun c => ⟨R.algebraMap_mem c, c, 0, R.zero_mem, by simp⟩⟩
    (fun z m => ⟨r1 m, b R r1 r2 z m⟩) fun z ⟨i, c, u, m, g⟩ o => ⟨r2 z i o, c⁻¹, -(u * z⁻¹ * algebraMap k K c⁻¹), neg_mem (mul_mem (mul_mem m (r2 z i o)) (R.algebraMap_mem _)), by
      have c0 : algebraMap k K c ≠ 0 := fun h => (sm u m).ne (by rwa [g, h, zero_add] at o)
      have z0 : z ≠ 0 := by rintro rfl; simp at o
      rw [map_inv₀]
      field_simp
      linear_combination -g⟩
  let σ : L := ⟨s, rL s (r1 ms)⟩
  have σ0 : σ ≠ 0 := fun h => s0 (congrArg Subtype.val h)
  have σ1 : 1 ≤ FunctionFieldAdelesRiemannRoch.ord P σ := ((FunctionFieldAdelesRiemannRoch.val_lt_one_iff P σ).1 ((valuation_map_lt_one_iff_of_comap_eq₂ _ hP σ).1 s1)).resolve_left σ0
  have nf : ∀ (n : ℕ) (z : L), z.1 ∈ R → z ≠ 0 → FunctionFieldAdelesRiemannRoch.ord P z < n → ∃ m : ℤ, FunctionFieldAdelesRiemannRoch.ord P z = m * FunctionFieldAdelesRiemannRoch.ord P σ ∧ D z.1 / z.1 - m * (D s / s) ∈ V := fun n => by
    induction n with
    | zero => exact fun z m _ o => absurd ((FunctionFieldAdelesRiemannRoch.mem_iff_ord P z).1 (hP.le (rG _ m).1)) o.not_ge
    | succ n ih =>
      intro z m z0 o
      by_cases q : V.valuation z.1 < 1
      · obtain ⟨-, c, u, mu, g⟩ := rQ _ m
        have c0 : algebraMap k K c = 0 := ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 (by simpa [g] using V.valuation.map_sub_lt q (sm u mu))).resolve_right (· (map_inv₀ (algebraMap k K) c ▸ cV _))
        obtain rfl : z = σ * ⟨u, rL u mu⟩ := Subtype.ext (by rw [g, c0, zero_add]; rfl)
        have u0 := right_ne_zero_of_mul z0
        rw [FunctionFieldAdelesRiemannRoch.ord_mul P σ0 u0] at o ⊢
        obtain ⟨j, j1, j2⟩ := ih _ mu u0 (by omega)
        refine ⟨j + 1, by rw [j1]; ring, ?_⟩
        convert j2 using 1
        have : u ≠ 0 := fun h => u0 (Subtype.ext h)
        show D (s * u) / (s * u) - _ = D u / u - _
        rw [D.leibniz]
        push_cast
        simp only [smul_eq_mul]
        field_simp
        ring
      have := mt (fun h => (valuation_map_lt_one_iff_of_comap_eq₂ _ hP z).2 ((FunctionFieldAdelesRiemannRoch.val_lt_one_iff P z).2 (.inr h))) q
      have := (FunctionFieldAdelesRiemannRoch.mem_iff_ord P z).1 (hP.le (rG _ m).1)
      exact ⟨0, by omega, by simpa [div_eq_mul_inv] using mul_mem (rG _ m).2 (iv _ ((le (rG _ m).1).eq_of_not_lt q))⟩
  have all : ∀ z : L, z ≠ 0 → ∃ m : ℤ, FunctionFieldAdelesRiemannRoch.ord P z = m * FunctionFieldAdelesRiemannRoch.ord P σ ∧ D z.1 / z.1 - m * (D s / s) ∈ V := fun z z0 => by
    obtain ⟨x, mx, y, my, g⟩ := (mem_adjoin_iff_div).1 (e.ge z.2)
    replace mx := Algebra.adjoin_le r1 mx
    replace my := Algebra.adjoin_le r1 my
    obtain rfl : z = ⟨x, rL x mx⟩ / ⟨y, rL y my⟩ := Subtype.ext g
    obtain ⟨x0, y0⟩ := div_ne_zero_iff.1 z0
    obtain ⟨i, i1, i2⟩ := nf ((FunctionFieldAdelesRiemannRoch.ord P ⟨x, rL x mx⟩).natAbs + 1) _ mx x0 (by omega)
    obtain ⟨j, j1, j2⟩ := nf ((FunctionFieldAdelesRiemannRoch.ord P ⟨y, rL y my⟩).natAbs + 1) _ my y0 (by omega)
    refine ⟨i - j, by rw [FunctionFieldAdelesRiemannRoch.ord_div P x0 y0, i1, j1]; ring, ?_⟩
    convert sub_mem i2 j2 using 1
    have : x ≠ 0 := fun h => x0 (Subtype.ext h)
    have : y ≠ 0 := fun h => y0 (Subtype.ext h)
    show D (x / y) / (x / y) - _ = D x / x - _ - (D y / y - _)
    rw [D.leibniz_div]
    push_cast
    simp only [smul_eq_mul]
    field_simp
    ring
  obtain ⟨t, t0, t1⟩ := FunctionFieldAdelesRiemannRoch.exists_ord_eq P 1
  obtain ⟨i, i1, -⟩ := all t t0
  obtain ⟨j, j1, j2⟩ := all f f0
  rwa [j1, Int.eq_one_of_mul_eq_one_left (by omega) (i1.symm.trans t1), mul_one]
variable {x y : K} {b c : k} (e : adjoin k {x, y} = L) (eq : y ^ 2 = x ^ 3 + algebraMap k K b * x ^ 2 + algebraMap k K c * x) (dx : D x = 2 * y) (tr : Transcendental k x)
include eq tr
omit hP [CharZero k] [IsAlgClosed k] in
theorem curve_y_ne_zero : y ≠ 0 := fun h => tr ⟨Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X, fun o => by simpa using congrArg (·.coeff 3) o, by simp [← eq, h]⟩
include dx
omit hP [IsAlgClosed k] in
theorem derivation_y_eq_cubic_deriv : D y = 3 * x ^ 2 + 2 * algebraMap k K b * x + algebraMap k K c := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := congrArg D eq
  simp only [map_add, D.leibniz, D.leibniz_pow, D.map_algebraMap, dx, smul_eq_mul, nsmul_eq_mul] at this
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (curve_y_ne_zero eq tr))
  push_cast at this
  linear_combination this
include e
theorem exists_logDeriv_sub_ord_mul_mem_at_infinity (n : x ∉ V) : ∃ σ, (∀ f : L, f ≠ 0 → D f.1 / f.1 - FunctionFieldAdelesRiemannRoch.ord P f * σ ∈ V) ∧ ∀ u w, ph x y (algebraMap k K u) (algebraMap k K w) + σ ∈ V := by
  have cV : ∀ c, algebraMap k K c ∈ V := fun c => hP.ge (P.2.1 c)
  have le := fun {z} (m : z ∈ V) => (V.valuation_le_one_iff z).2 m
  have mm := fun {z} (m : V.valuation z < 1) => (V.valuation_le_one_iff z).1 m.le
  have y0 := curve_y_ne_zero eq tr
  have dy := derivation_y_eq_cubic_deriv D eq dx tr
  have x0 : x ≠ 0 := fun h => n (h ▸ V.zero_mem)
  have i1 : V.valuation x⁻¹ < 1 := (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (.inr (by rwa [inv_inv]))
  have sm : ∀ z ∈ V, V.valuation (1 + x⁻¹ * z) = 1 := fun z m => V.valuation.map_one_add_of_lt (map_mul V.valuation _ _ ▸ mul_lt_one_of_lt_of_le i1 (le m))
  have u1 := sm _ (add_mem (cV b) (mul_mem (cV c) (mm i1)))
  have s1 : V.valuation (x / y) < 1 := (pow_lt_one_iff_of_nonneg zero_le two_ne_zero).1 (by
    rwa [← mul_one (_ ^ 2), ← u1, ← map_pow, ← map_mul, show (x / y) ^ 2 * (1 + x⁻¹ * (algebraMap k K b + algebraMap k K c * x⁻¹)) = x⁻¹ by field_simp; linear_combination -eq, u1])
  have s2 : y * x⁻¹ ^ 2 ∈ V := FourPuncturedLine.mem_valuationSubring_of_pow_mem₂ two_ne_zero (by
    rw [show (y * x⁻¹ ^ 2) ^ 2 = x⁻¹ * (1 + x⁻¹ * (algebraMap k K b + algebraMap k K c * x⁻¹)) by field_simp; linear_combination eq]
    exact mul_mem (mm i1) ((V.valuation_le_one_iff _).1 u1.le))
  have s3 : y⁻¹ ∈ V := by
    rw [show y⁻¹ = x / y * x⁻¹ by field_simp]
    exact mul_mem (mm s1) (mm i1)
  have ds : D (x / y) = -1 + algebraMap k K b * (x / y) ^ 2 + 2 * algebraMap k K c * (x / y) * y⁻¹ := by
    rw [D.leibniz_div, dx, dy]
    simp only [smul_eq_mul]
    field_simp
    linear_combination 3 * eq
  have two : (2 : K) ∈ V := ofNat_mem V 2
  refine ⟨_, logDeriv_sub_ord_mul_logDeriv_mem D hP (S := {x / y, y⁻¹}) (div_ne_zero x0 y0) s1 (.inl rfl) (e ▸ le_antisymm ?_ ?_) ?_ ?_, fun u w => ?_⟩
  · exact adjoin_le_iff.2 (Set.pair_subset (div_mem (subset_adjoin k _ (.inl rfl)) (subset_adjoin k _ (.inr rfl))) (inv_mem (subset_adjoin k _ (.inr rfl))))
  · have h : y ∈ adjoin k {x / y, y⁻¹} := inv_mem_iff.1 (subset_adjoin k _ (.inr rfl))
    exact adjoin_le_iff.2 (Set.pair_subset (by simpa [y0] using mul_mem (subset_adjoin k {x / y, y⁻¹} (.inl rfl)) h) h)
  · rintro _ (rfl | rfl)
    · exact ⟨mm s1, ds ▸ add_mem (add_mem (neg_mem V.one_mem) (mul_mem (cV b) (pow_mem (mm s1) 2))) (mul_mem (mul_mem (mul_mem two (cV c)) (mm s1)) s3)⟩
    refine ⟨s3, ?_⟩
    rw [show D y⁻¹ = -(3 * (x / y) ^ 2 + 2 * algebraMap k K b * (x / y) * y⁻¹ + algebraMap k K c * y⁻¹ ^ 2) by rw [D.leibniz_inv, dy, smul_eq_mul]; field_simp]
    exact neg_mem (add_mem (add_mem (mul_mem (ofNat_mem V 3) (pow_mem (mm s1) 2)) (mul_mem (mul_mem (mul_mem two (cV b)) (mm s1)) s3)) (mul_mem (cV c) (pow_mem s3 2)))
  · rintro R h - _ (rfl | rfl)
    · exact ⟨0, 1, R.one_mem, by simp⟩
    have h1 : x / y ∈ R := h (.inl rfl)
    have h2 : y⁻¹ ∈ R := h (.inr rfl)
    exact ⟨0, _, add_mem (add_mem (pow_mem h1 2) (mul_mem (mul_mem (R.algebraMap_mem b) h1) h2)) (mul_mem (R.algebraMap_mem c) (pow_mem h2 2)), by rw [map_zero]; field_simp; linear_combination eq⟩
  have xu : x - algebraMap k K u ≠ 0 := fun h => n (sub_eq_zero.1 h ▸ cV u)
  have : (1 + x⁻¹ * -algebraMap k K u)⁻¹ ∈ V := (V.valuation_le_one_iff _).1 (by rw [map_inv₀, sm _ (neg_mem (cV u)), inv_one])
  convert add_mem (mul_mem (add_mem (mul_mem (cV w) (mm i1)) (mul_mem (cV u) s2)) this) (add_mem (mul_mem (cV b) (mm s1)) (mul_mem (mul_mem two (cV c)) s3)) using 1
  rw [ds, ph, show 1 + x⁻¹ * -algebraMap k K u = (x - algebraMap k K u) / x by field_simp; ring]
  field_simp
  ring
theorem slope_mem_at_finite_point (di : c ^ 2 * (b ^ 2 - 4 * c) ≠ 0) {u w : k} (on : w ^ 2 = u ^ 3 + b * u ^ 2 + c * u) (x1 : V.valuation (x - algebraMap k K u) < 1) (y1 : V.valuation (y - algebraMap k K w) < 1) :
    ∃ σ, (∀ f : L, f ≠ 0 → D f.1 / f.1 - FunctionFieldAdelesRiemannRoch.ord P f * σ ∈ V) ∧ ph x y (algebraMap k K u) (algebraMap k K w) - σ ∈ V ∧
      ∀ u' w', w' ^ 2 = u' ^ 3 + b * u' ^ 2 + c * u' → ¬ (u' = u ∧ w' = w) → ph x y (algebraMap k K u') (algebraMap k K w') ∈ V := by
  have cV : ∀ c, algebraMap k K c ∈ V := fun c => hP.ge (P.2.1 c)
  have y0 := curve_y_ne_zero eq tr
  have dy := derivation_y_eq_cubic_deriv D eq dx tr
  have xV := FourPuncturedLine.pt_le (cV u) x1
  have yV := FourPuncturedLine.pt_le (cV w) y1
  have un : ∀ z (a : k), a ≠ 0 → V.valuation (z - algebraMap k K a) < 1 → V.valuation z = 1 := fun z a a0 h => by
    have o := FourPuncturedLine.pt_one ((map_ne_zero (algebraMap k K)).2 a0) (cV a) (map_inv₀ (algebraMap k K) a ▸ cV _)
    exact (V.valuation.map_eq_of_sub_lt (h.trans_eq o.symm)).trans o
  have iv : ∀ z, V.valuation z = 1 → z⁻¹ ∈ V := fun z o => (V.valuation_le_one_iff _).1 (by simp [o])
  have nz : ∀ z, V.valuation z = 1 → z ≠ 0 := fun z o => by rintro rfl; simp at o
  have xu : x - algebraMap k K u ≠ 0 := fun h => tr (sub_eq_zero.1 h ▸ isAlgebraic_algebraMap u)
  have on' := congrArg (algebraMap k K) on
  simp only [map_add, map_mul, map_pow] at on'
  obtain ⟨q, hq⟩ : ∃ q, q = x ^ 2 + algebraMap k K (u + b) * x + algebraMap k K (u ^ 2 + b * u + c) := ⟨_, rfl⟩
  have qV : q ∈ V := hq ▸ add_mem (add_mem (pow_mem xV 2) (mul_mem (cV _) xV)) (cV _)
  have qR : ∀ R : Subalgebra k K, x ∈ R → q ∈ R := fun R m => hq ▸ add_mem (add_mem (pow_mem m 2) (mul_mem (R.algebraMap_mem _) m)) (R.algebraMap_mem _)
  simp only [map_add, map_mul, map_pow] at hq
  have rel : (y - algebraMap k K w) * (y + algebraMap k K w) = (x - algebraMap k K u) * q := by rw [hq]; linear_combination eq - on'
  have two : (2 : K) ∈ V := ofNat_mem V 2
  have dV : D y ∈ V := dy ▸ add_mem (add_mem (mul_mem (ofNat_mem V 3) (pow_mem xV 2)) (mul_mem (mul_mem two (cV b)) xV)) (cV c)
  have yw : w ≠ 0 → V.valuation (y + algebraMap k K w) = 1 := fun h => un _ (w + w) (by rwa [Ne, add_self_eq_zero]) (by rwa [map_add, add_sub_add_right_eq_sub])
  have et : w ≠ 0 → (y - algebraMap k K w) / (x - algebraMap k K u) ∈ V := fun h => by
    rw [(div_eq_div_iff xu (nz _ (yw h))).2 (rel.trans (mul_comm _ _)), div_eq_mul_inv]
    exact mul_mem qV (iv _ (yw h))
  have ot : ∀ u' w', w' ^ 2 = u' ^ 3 + b * u' ^ 2 + c * u' → ¬ (u' = u ∧ w' = w) → ph x y (algebraMap k K u') (algebraMap k K w') ∈ V := fun u' w' o n => by
    by_cases h : u' = u
    · subst h
      obtain rfl := (sq_eq_sq_iff_eq_or_eq_neg.1 (o.trans on.symm)).resolve_left fun h => n ⟨rfl, h⟩
      simpa [ph, sub_eq_add_neg] using et fun h => n ⟨rfl, by simp [h]⟩
    rw [ph, div_eq_mul_inv]
    exact mul_mem (add_mem yV (cV _)) (iv _ (un _ (u - u') (sub_ne_zero.2 (Ne.symm h)) (by rwa [map_sub (algebraMap k K), sub_sub_sub_cancel_right])))
  by_cases h : w = 0
  · subst h
    rw [map_zero, sub_zero, add_zero] at rel
    rw [map_zero, sub_zero] at y1
    have q1 : V.valuation q = 1 := un q (3 * u ^ 2 + 2 * b * u + c) (fun z => di (by
      rcases mul_eq_zero.1 (show u * (u ^ 2 + b * u + c) = 0 by linear_combination -on) with o | o
      · simp [show c = 0 by simpa [o] using z]
      · rcases mul_eq_zero.1 (show u * (2 * u + b) = 0 by linear_combination z - o) with r | r
        · simp [show c = 0 by simpa [r] using z]
        · rw [show b ^ 2 - 4 * c = 0 by linear_combination (2 * u + b) * r - 4 * o, mul_zero])) (by
      rw [show q - algebraMap k K (3 * u ^ 2 + 2 * b * u + c) = (x - algebraMap k K u) * (x + 2 * algebraMap k K u + algebraMap k K b) by simp only [hq, map_add, map_mul, map_pow, map_ofNat]; ring, map_mul]
      exact mul_lt_one_of_lt_of_le x1 ((V.valuation_le_one_iff _).2 (add_mem (add_mem xV (mul_mem two (cV u))) (cV b))))
    have q0 := nz q q1
    refine ⟨_, logDeriv_sub_ord_mul_logDeriv_mem D hP y0 y1 (.inr rfl) e ?_ ?_, ?_, ot⟩
    · rintro _ (rfl | rfl)
      exacts [⟨xV, dx ▸ mul_mem two yV⟩, ⟨yV, dV⟩]
    · rintro R h i _ (rfl | rfl)
      exacts [⟨u, _, mul_mem (h (.inr rfl)) (i q (qR R (h (.inl rfl))) q1), by field_simp; linear_combination -rel⟩, ⟨0, 1, R.one_mem, by simp⟩]
    convert neg_mem (mul_mem (mul_mem yV (iv q q1)) (add_mem (add_mem (mul_mem two xV) (cV u)) (cV b))) using 1
    rw [ph, map_zero, add_zero, (div_eq_div_iff xu y0).2 (rel.trans (mul_comm _ _)), ← div_eq_mul_inv, (div_eq_div_iff q0 y0).2 rel, dy, hq]
    ring
  refine ⟨_, logDeriv_sub_ord_mul_logDeriv_mem D hP (S := {x - algebraMap k K u, y}) xu x1 (.inl rfl) (e ▸ le_antisymm ?_ ?_) ?_ ?_, ?_, ot⟩
  · exact adjoin_le_iff.2 (Set.pair_subset (sub_mem (subset_adjoin k _ (.inl rfl)) (IntermediateField.algebraMap_mem _ u)) (subset_adjoin k _ (.inr rfl)))
  · exact adjoin_le_iff.2 (Set.pair_subset (by simpa using add_mem (subset_adjoin k {x - algebraMap k K u, y} (.inl rfl)) (IntermediateField.algebraMap_mem _ u)) (subset_adjoin k _ (.inr rfl)))
  · rintro _ (rfl | rfl)
    exacts [⟨sub_mem xV (cV u), by simpa [dx] using mul_mem two yV⟩, ⟨yV, dV⟩]
  · rintro R m i _ (rfl | rfl)
    · exact ⟨0, 1, R.one_mem, by simp⟩
    have := nz _ (yw h)
    exact ⟨w, _, mul_mem (qR R (by simpa using add_mem (m (.inl rfl)) (R.algebraMap_mem u))) (i _ (add_mem (m (.inr rfl)) (R.algebraMap_mem w)) (yw h)), by field_simp; linear_combination rel⟩
  convert neg_mem (et h) using 1
  rw [ph, map_sub, dx, D.map_algebraMap]
  ring
end
end ProPGrothendieck.CurveTowers.U
