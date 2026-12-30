import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Lemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part06

noncomputable section
namespace ProPGrothendieck.SO.G
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.T.K Filter
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
section
variable {K M : Type} [Field K] [Field M] [Algebra K M] [Algebra (Qb p) K] [Algebra (Qb p) M] [IsScalarTower (Qb p) K M] {v : AbsoluteValue M ℝ} (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ M c) = ‖c‖)
include hv hc
omit [Algebra K M] [Algebra (Qb p) K] [IsScalarTower (Qb p) K M] [Field K] in
theorem d0_a1 {a b : M} (h : 1 ≤ v a ∨ 1 ≤ v b) : ∀ᶠ c in cofiniteClassFilter p, 1 ≤ v (a + c.1 • b) := by
  by_cases o : ∃ d : Qb p, ‖d‖ ≤ 1 ∧ v (a + d • b) < 1
  · obtain ⟨d, d1, o⟩ := o
    refine (d0_ev d).mono fun c k => not_lt.1 fun l => ?_
    have := abv_sub_lt_of_lt_of_lt hv l o
    rw [add_sub_add_left_eq_sub, ← sub_smul, abv_smul_eq_norm_mul hc] at this
    have b2 := (le_mul_of_one_le_left (v.nonneg b) k).trans_lt this
    have := abv_sub_lt_of_lt_of_lt hv o (b := d • b) (by rw [abv_smul_eq_norm_mul hc]; exact mul_lt_one_of_nonneg_of_lt_one_right d1 (v.nonneg _) b2)
    rw [add_sub_cancel_right] at this
    exact h.elim this.not_ge b2.not_ge
  · exact .of_forall fun c => not_lt.1 fun l => o ⟨c, c.2, l⟩
variable [FiniteDimensional K M]
theorem exists_forall_one_le_abs_sub {S : Set M} (s0 : 0 ∈ S) (s1 : ∀ x ∈ S, ∀ y ∈ S, ∀ c : Qb p, ‖c‖ ≤ 1 → x + c • y ∈ S) (T : Set (M ≃ₐ[K] M))
    (h : ∀ τ ∈ T, ∃ x ∈ S, 1 ≤ v (τ x - x)) : ∃ x ∈ S, ∀ τ ∈ T, 1 ≤ v (τ x - x) := by
  induction T, T.toFinite using Set.Finite.induction_on with
  | empty => exact ⟨0, s0, by simp⟩
  | @insert σ T _ f i =>
    obtain ⟨x, m, a⟩ := i fun τ n => h τ (.inr n)
    obtain ⟨y, n, b⟩ := h σ (.inl rfl)
    obtain ⟨c, k⟩ := ((eventually_all_finite (f.insert σ)).2 fun τ o => d0_a1 hv hc (a := τ x - x) (b := τ y - y) (o.elim (fun e => .inr (e ▸ b)) fun e => .inl (a τ e))).exists
    refine ⟨_, s1 x m y n c c.2, fun τ o => (k τ o).trans_eq (congrArg v ?_)⟩
    rw [map_add, show τ (c.1 • y) = c.1 • τ y from _root_.map_smul (τ.restrictScalars (Qb p)) c.1 y, smul_sub, add_sub_add_comm]
omit hc [Algebra (Qb p) K] [Algebra (Qb p) M] [IsScalarTower (Qb p) K M] hp in
theorem d0_loc {x : M} (h : v x ≤ 1) : ∃ u, v u = 1 ∧ ∀ τ : M ≃ₐ[K] M, v (τ u) ≤ 1 ∧ v (τ (u * x)) ≤ 1 := by
  obtain ⟨V, a, b⟩ := exists_valuationSubring_of_isNonarchimedean v hv
  obtain ⟨u, u1, u2, u3⟩ := FinitelyGeneratedFields.exists_denom_mul_mem_iInf_valuationSubring_over (A := V.comap (algebraMap K M)) V x ((a x).2 h)
  have k (τ : M ≃ₐ[K] M) y (m : y ∈ FinitelyGeneratedFields.cjB M (V.comap (algebraMap K M))) : v (τ y) ≤ 1 := (a _).1 (FinitelyGeneratedFields.mem_iInf_valuationSubring_over_iff.1 (FinitelyGeneratedFields.map_mem_iInf_valuationSubring_over τ m) V rfl)
  exact ⟨u, le_antisymm (k 1 u u1) (not_lt.1 (mt (b u).2 u2)), fun τ => ⟨k τ u u1, k τ _ u3⟩⟩
theorem exists_element_separating_cosets (H : Subgroup (M ≃ₐ[K] M)) (h : ∀ τ : M ≃ₐ[K] M, (∀ a, v a ≤ 1 → v (τ a - a) < 1) → τ ∈ H) : ∃ θ, ∀ τ : M ≃ₐ[K] M, v (τ θ) ≤ 1 ∧ (τ ∈ H → τ θ = θ) ∧ (τ ∉ H → 1 ≤ v (τ θ - θ)) := by
  classical
  have sm (τ : M ≃ₐ[K] M) (c : Qb p) y : τ (c • y) = c • τ y := _root_.map_smul (τ.restrictScalars (Qb p)) c y
  have ad x (a : ∀ τ : M ≃ₐ[K] M, v (τ x) ≤ 1) y (b : ∀ τ : M ≃ₐ[K] M, v (τ y) ≤ 1) (c : Qb p) (o : ‖c‖ ≤ 1) (τ : M ≃ₐ[K] M) : v (τ (x + c • y)) ≤ 1 := by
    rw [map_add, sm]; exact abv_add_le_of_le_of_le hv (a τ) (by rw [abv_smul_eq_norm_mul hc]; exact mul_le_one₀ o (v.nonneg _) (b τ))
  obtain ⟨b, b1, b2⟩ := exists_forall_one_le_abs_sub hv hc (S := {x | ∀ τ : M ≃ₐ[K] M, v (τ x) ≤ 1}) (by simp) ad {τ | τ ∉ H} fun τ n => by
    by_contra! k
    refine n (h τ fun a o => ?_)
    obtain ⟨u, u1, u2⟩ := d0_loc (K := K) hv o
    have k1 := k u fun τ => (u2 τ).1
    have := abv_sub_lt_of_lt_of_lt hv (k _ fun τ => (u2 τ).2) (abv_mul_lt_of_lt_of_le_one k1 o)
    rwa [show τ (u * a) - u * a - (τ u - u) * a = τ u * (τ a - a) by rw [map_mul]; ring, map_mul, abv_eq_of_abv_sub_lt₂ hv (u1 ▸ k1), u1, one_mul] at this
  let P := ∏ g : H, (X - C (g.1 b))
  have pm (τ : M ≃ₐ[K] M) : P.map (τ : M →+* M) = ∏ g : H, (X - C ((τ * g) b)) := by simp [P, Polynomial.map_prod]
  have pc (τ : M ≃ₐ[K] M) i : τ (P.coeff i) = (∏ g : H, (X - C ((τ * g) b))).coeff i := by rw [← pm, coeff_map]; rfl
  obtain ⟨θ, t1, t2⟩ := exists_forall_one_le_abs_sub hv hc (S := {x | (∀ τ : M ≃ₐ[K] M, v (τ x) ≤ 1) ∧ ∀ τ ∈ H, τ x = x}) (by simp)
    (fun x a y b c o => ⟨ad x a.1 y b.1 c o, fun τ m => by rw [map_add, sm, a.2 τ m, b.2 τ m]⟩) {τ | τ ∉ H} fun τ n => by
    by_contra! k
    have : v ((P.map (τ : M →+* M) - P).eval b) < 1 := by
      rw [eval_eq_sum_range]
      refine abv_sum_lt_one_of_forall_lt_one hv fun i _ => abv_mul_lt_of_lt_of_le_one ?_ (pow_mem (show b ∈ abvIntegerSubring hv from b1 1) i)
      rw [coeff_sub, coeff_map]
      refine k _ ⟨fun σ => ?_, fun σ m => ?_⟩
      · obtain ⟨Q, e⟩ : ∏ g : H, (X - C ((σ * g) b)) ∈ (mapRingHom (abvIntegerSubring hv).subtype).range := Subring.prod_mem _ fun g _ => sub_mem ⟨X, by simp⟩ ⟨C ⟨_, b1 (σ * g)⟩, by simp⟩
        rw [pc, ← e, coe_mapRingHom, coeff_map]
        exact (Q.coeff i).2
      · exact (pc σ i).trans (congrArg (coeff · i) (Fintype.prod_equiv (Equiv.mulLeft (⟨σ, m⟩ : H)) _ _ fun _ => by simp))
    rw [eval_sub, pm, show P.eval b = 0 from (eval_prod _ _ _).trans (Finset.prod_eq_zero (Finset.mem_univ (1 : H)) (by simp)), eval_prod, sub_zero, map_prod] at this
    exact this.not_ge (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun g _ => by simpa [v.map_sub b] using b2 (τ * g) (mt (H.mul_mem_cancel_right g.2).1 n))
  exact ⟨θ, fun τ => ⟨t1.1 τ, t1.2 τ, t2 τ⟩⟩
variable [IsGalois K M]
theorem d0_gen (H : Subgroup (M ≃ₐ[K] M)) (h : ∀ τ : M ≃ₐ[K] M, (∀ a, v a ≤ 1 → v (τ a - a) < 1) → τ ∈ H) : ∃ θ, v θ ≤ 1 ∧ K⟮θ⟯ = fixedField H ∧
    (∀ i, v (algebraMap K M ((minpoly K θ).coeff i)) ≤ 1) ∧ 1 ≤ v (aeval θ (derivative (minpoly K θ))) := by
  classical
  obtain ⟨θ, t⟩ := exists_element_separating_cosets hv hc H h
  have i : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  have sp := Normal.splits (inferInstance : Normal K M) θ
  have mo := (minpoly.monic i).map (algebraMap K M)
  have rt r (m : r ∈ ((minpoly K θ).map (algebraMap K M)).roots) : ∃ τ : M ≃ₐ[K] M, τ θ = r :=
    minpoly.exists_algEquiv_of_root' i.isAlgebraic (by rw [← eval_map_algebraMap]; exact (isRoot_of_mem_roots m).eq_zero)
  refine ⟨θ, (t 1).1, le_antisymm (adjoin_simple_le_iff.2 ((mem_fixedField_iff _ _).2 fun τ => (t τ).2.1)) ?_, fun j => ?_, ?_⟩
  · rw [← IsGalois.fixedField_fixingSubgroup K⟮θ⟯, le_iff_le]
    refine le_trans (fun τ m => by_contra fun n => ?_) ((le_iff_le _ _).1 le_rfl)
    simpa [(mem_fixingSubgroup_iff _ _).1 m θ (mem_adjoin_simple_self K θ), not_le.2 one_pos] using (t τ).2.2 n
  · obtain ⟨Q, e⟩ : (minpoly K θ).map (algebraMap K M) ∈ (mapRingHom (abvIntegerSubring hv).subtype).range := by
      rw [sp.eq_prod_roots_of_monic mo]
      refine Subring.multiset_prod_mem _ _ fun _ m => ?_
      obtain ⟨r, n, rfl⟩ := Multiset.mem_map.1 m
      obtain ⟨τ, rfl⟩ := rt r n
      exact sub_mem ⟨X, by simp⟩ ⟨C ⟨_, (t τ).1⟩, by simp⟩
    rw [← coeff_map, ← e, coe_mapRingHom, coeff_map]
    exact (Q.coeff j).2
  · rw [← eval_map_algebraMap, ← derivative_map, sp.eval_root_derivative mo ((mem_roots mo.ne_zero).2 (by rw [IsRoot, eval_map_algebraMap, minpoly.aeval])), map_multiset_prod]
    refine Multiset.prod_induction (1 ≤ ·) _ (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ m => ?_
    simp only [Multiset.mem_map] at m
    obtain ⟨_, ⟨r, m, rfl⟩, rfl⟩ := m
    obtain ⟨n, m⟩ := (nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable K θ))).mem_erase_iff.1 m
    obtain ⟨τ, rfl⟩ := rt r m
    rw [v.map_sub]
    exact (t τ).2.2 (mt (t τ).2.1 n)
theorem exists_radical_eigenvector_of_inertia [Nontrivial (M ≃ₐ[K] M)] (vk : ∀ a : K, ∃ c : Qb p, v (algebraMap K M a) = ‖c‖) (h : ∀ (τ : M ≃ₐ[K] M) a, v a ≤ 1 → v (τ a - a) < 1) :
    ∃ (y : M) (τ : M ≃ₐ[K] M) (ζ : Qb p), y ≠ 0 ∧ IsPrimitiveRoot ζ p ∧ τ y = ζ • y ∧ ∃ c, algebraMap K M c = y ^ p := by
  classical
  obtain ⟨V, a, b⟩ := exists_valuationSubring_of_isNonarchimedean v hv
  have h1 (τ : M ≃ₐ[K] M) x (o : v x ≤ 1) : v (τ x) ≤ 1 := et_int hv (v.map_sub _ _ ▸ h τ x o) o
  have iso (τ : M ≃ₐ[K] M) x : v (τ x) = v x := by
    have e := FinitelyGeneratedFields.valuation_map_eq_of_stabilizes₂ V τ (fun x => by rw [a, a]; exact ⟨fun o => by simpa using h1 τ⁻¹ _ o, h1 τ x⟩) x
    obtain ⟨⟨c, c1⟩, e1⟩ := (V.valuation_le_iff _ _).1 e.le
    obtain ⟨⟨d, d1⟩, e2⟩ := (V.valuation_le_iff _ _).1 e.ge
    exact le_antisymm (by rw [← e1, map_mul]; exact mul_le_of_le_one_left (v.nonneg _) ((a c).1 c1)) (by nth_rw 1 [← e2]; rw [map_mul]; exact mul_le_of_le_one_left (v.nonneg _) ((a d).1 d1))
  have pg : IsPGroup p (M ≃ₐ[K] M) := IsPGroup.of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {q} qp d => by
    have := Fact.mk qp
    obtain ⟨τ, o⟩ := exists_prime_orderOf_dvd_card' q d
    obtain ⟨x, n⟩ := not_forall.1 fun e => qp.one_lt.ne' (o ▸ orderOf_eq_one_iff.2 (AlgEquiv.ext e))
    replace n : τ x - x ≠ 0 := sub_ne_zero.2 n
    obtain ⟨c, e⟩ := vk (Algebra.norm K (τ x - x))
    rw [Algebra.norm_eq_prod_automorphisms, map_prod] at e
    simp only [iso, Finset.prod_const] at e
    obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (Finset.card_pos.2 (Finset.univ_nonempty (α := M ≃ₐ[K] M)))
    rw [norm_pow, pow_left_inj₀ (v.nonneg _) (norm_nonneg _) (Finset.card_pos.2 Finset.univ_nonempty).ne'] at e
    have y1 : v (c⁻¹ • (τ x - x)) = 1 := by rw [abv_smul_eq_norm_mul hc, norm_inv, ← e, inv_mul_cancel₀ (v.ne_zero n)]
    have s0 : ∑ i ∈ Finset.range q, (τ ^ i) (c⁻¹ • (τ x - x)) = 0 := by
      have := Finset.sum_range_sub (fun i => (τ ^ i) (c⁻¹ • x)) q
      rw [← o, pow_orderOf_eq_one, pow_zero, sub_self, o] at this
      refine .trans (Finset.sum_congr rfl fun i _ => ?_) this
      rw [smul_sub, map_sub, pow_succ, AlgEquiv.mul_apply]
      exact congrArg (fun z => (τ ^ i) z - _) (_root_.map_smul (τ.restrictScalars (Qb p)) _ _).symm
    have := abv_sum_lt_one_of_forall_lt_one hv (s := Finset.range q) fun i _ => h (τ ^ i) _ y1.le
    rw [Finset.sum_sub_distrib, s0, zero_sub, v.map_neg, Finset.sum_const, Finset.card_range, nsmul_eq_mul, map_mul, y1, mul_one, ← map_natCast (algebraMap (Qb p) M), hc,
      ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_natCast_lt_one_iff] at this
    exact ((Nat.prime_dvd_prime_iff_eq hp.out qp).1 this).symm)
  have := pg.isNilpotent
  obtain ⟨g, n⟩ := SetLike.exists_of_lt (Group.IsSolvable.commutator_lt_top_of_nontrivial (M ≃ₐ[K] M))
  obtain ⟨φ, f⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Abelianization (M ≃ₐ[K] M)) (Qb p) (a := .of g) fun o => n.2 ((QuotientGroup.eq_one_iff g).1 o)
  obtain ⟨χ, τ, c1, c2⟩ : ∃ (χ : (M ≃ₐ[K] M) →* (Qb p)ˣ) (τ : _), χ τ ≠ 1 ∧ ∀ σ, χ σ ^ p = 1 := by
    obtain ⟨e, o⟩ := IsPGroup.iff_card.1 pg
    have ex : ∃ j, ∀ σ, φ (.of σ) ^ p ^ j = 1 := ⟨e, fun σ => by rw [← map_pow, ← map_pow, ← o, pow_card_eq_one', map_one, map_one]⟩
    obtain ⟨j, k⟩ := Nat.exists_eq_succ_of_ne_zero fun z : Nat.find ex = 0 => f (by simpa [z] using Nat.find_spec ex g)
    obtain ⟨τ, t⟩ := not_forall.1 (Nat.find_min ex (m := j) (by omega))
    exact ⟨φ.comp Abelianization.of ^ p ^ j, τ, t, fun σ => by simpa [k, pow_succ, pow_mul] using Nat.find_spec ex σ⟩
  obtain ⟨x, hx⟩ := Function.ne_iff.1 fun o => by simpa using Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom M M).comp (fun σ : M ≃ₐ[K] M => (σ : M →* M))
    fun _ _ e => AlgEquiv.ext fun x => DFunLike.congr_fun (F := M →* M) e x) (fun σ => algebraMap _ M (χ σ⁻¹).1) o 1
  have e (σ : M ≃ₐ[K] M) : σ (∑ τ, (χ τ⁻¹).1 • τ x) = (χ σ).1 • ∑ τ, (χ τ⁻¹).1 • τ x := by
    rw [map_sum, ← Equiv.sum_comp (Equiv.mulLeft σ) fun τ => (χ τ⁻¹).1 • τ x, Finset.smul_sum]
    exact Finset.sum_congr rfl fun τ _ => (_root_.map_smul (σ.restrictScalars (Qb p)) _ _).trans (by
      rw [smul_smul, ← Units.val_mul, mul_comm, ← map_mul]; simp)
  refine ⟨_, τ, χ τ, by simpa [Algebra.smul_def] using hx, ?_, e τ, (IsGalois.mem_range_algebraMap_iff_fixed _).2 fun σ => by rw [map_pow, e, _root_.smul_pow, ← Units.val_pow_eq_pow_val, c2, Units.val_one, one_smul]⟩
  have := IsPrimitiveRoot.orderOf (χ τ)
  rw [orderOf_eq_prime (c2 τ) c1] at this
  exact IsPrimitiveRoot.coe_units_iff.2 this
end
variable {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v) (K : IntermediateField (Qb p) F)
def d0j : subfieldValuationIntegers hv K.toSubfield →+* K := ((abvIntegerSubring hv).subtype.comp (Subring.subtype _)).codRestrict K fun a => a.2
theorem d0_ae (z : abvIntegerSubring hv) (g : (subfieldValuationIntegers hv K.toSubfield)[X]) : aeval z.1 (g.map (d0j hv K)) = (aeval z g).1 := by
  rw [aeval_def, aeval_def, eval₂_map]
  exact (hom_eval₂ g _ (abvIntegerSubring hv).subtype z).symm
theorem d0_th (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (M : IntermediateField K F) [FiniteDimensional K M] [IsGalois K M] (H : Subgroup (M ≃ₐ[K] M))
    (h : ∀ τ : M ≃ₐ[K] M, (∀ a : M, v a ≤ 1 → v (τ a - a) < 1) → τ ∈ H) : ∃ (z : abvIntegerSubring hv) (f : (subfieldValuationIntegers hv K.toSubfield)[X]), f.Monic ∧ f.map (d0j hv K) = minpoly K z.1 ∧
      aeval z f = 0 ∧ ¬ v (aeval z (derivative f)).1 < 1 ∧ K⟮z.1⟯ = lift (fixedField H) := by
  obtain ⟨θ, t1, t2, t3, t4⟩ := d0_gen (v := v.comp (f := algebraMap M F) (algebraMap M F).injective) (fun a b => hv a.1 b.1) hc H h
  rw [IntermediateField.minpoly_eq] at t3 t4
  have mo := minpoly.monic (A := K) (x := θ.1) (isIntegral_iff.1 (Algebra.IsIntegral.isIntegral θ))
  obtain ⟨f, f1, -, f2⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := d0j hv K) _).2 fun i => ⟨⟨⟨_, t3 i⟩, ((minpoly K θ.1).coeff i).2⟩, rfl⟩) mo
  refine ⟨⟨θ, t1⟩, f, f2, f1, Subtype.ext (by rw [← d0_ae, f1]; exact minpoly.aeval _ _), not_lt.2 ?_, by rw [← t2, lift_adjoin_simple]⟩
  rw [← d0_ae, ← derivative_map, f1]
  exact t4.trans_eq (congrArg v (aeval_algebraMap_apply F θ _).symm)
end ProPGrothendieck.SO.G
