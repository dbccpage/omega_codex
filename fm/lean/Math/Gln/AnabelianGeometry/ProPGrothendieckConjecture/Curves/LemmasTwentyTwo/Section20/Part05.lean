import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part35
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open IntermediateField Polynomial ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R ProPGrothendieck.CurveTowers.C AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
include na
theorem abv_sum_lt_of_forall_lt {I : Type} (s : Finset I) {f : I → F} {r : ℝ} (r0 : 0 < r) (h : ∀ i ∈ s, v (f i) < r) : v (∑ i ∈ s, f i) < r :=
  Finset.sum_induction f (v · < r) (fun _ _ => et_alt na) (by simpa using r0) h
theorem val_le_val_sum_of_injOn_val {I : Type} [DecidableEq I] (s : Finset I) {f : I → F} (f0 : ∀ i ∈ s, f i ≠ 0) (h : ∀ i ∈ s, ∀ j ∈ s, v (f i) = v (f j) → i = j) {i} (m : i ∈ s) : v (f i) ≤ v (∑ i ∈ s, f i) := by
  obtain ⟨j, a, b⟩ := s.exists_max_image (fun i => v (f i)) ⟨i, m⟩
  refine (b i m).trans (W.HasSameLeadingTerm₂.eq na (show v _ < _ from ?_)).ge
  rw [← Finset.add_sum_erase _ _ a, add_sub_cancel_left]
  exact abv_sum_lt_of_forall_lt na _ (v.pos (f0 j a)) fun k o => (b k (Finset.mem_of_mem_erase o)).lt_of_ne fun e => Finset.ne_of_mem_erase o (h k (Finset.mem_of_mem_erase o) j a e)
include vc
theorem exists_val_eq_val_algebraMap_of_mem_adjoin_Te {M : Type} [Field M] [Algebra M F] [IsGalois M F] {θ : Qb p} (t : PadicElementCondition θ) {a : F} (m : a ∈ M⟮algebraMap _ F θ⟯) (h : ∀ τ : F ≃ₐ[M] F, v (τ a) = v a) : ∃ c, v a = v (algebraMap M F c) := by
  classical
  obtain ⟨n, n0, e⟩ := t
  have q1 := Nat.one_lt_pow n0 hp.out.one_lt
  have e' : algebraMap _ F θ ^ p ^ n = algebraMap _ F θ := by rw [← map_pow, e]
  generalize algebraMap _ F θ = y at m e'
  have iy := Algebra.IsIntegral.isIntegral (R := M) y
  obtain ⟨q, d, r⟩ := (adjoin.powerBasis iy).exists_eq_aeval ⟨a, m⟩
  replace r : a = aeval y q := (congrArg (algebraMap _ F) r).trans (aeval_algebraMap_apply F _ q).symm
  let s := ((minpoly M y).aroots F).toFinset
  have cj : ∀ z ∈ s, ∃ τ : F ≃ₐ[M] F, τ y = z := fun z o => minpoly.exists_algEquiv_of_root' iy.isAlgebraic (mem_aroots.1 (Multiset.mem_toFinset.1 o)).2
  have p1 : v p < 1 := by rw [← map_natCast (algebraMap (Qb p) F), vc]; exact CurveTowers.M.norm_prime_lt_one_algClosure
  have z1 : ∀ z : F, z ^ p ^ n = z → v z ≤ 1 := fun z o => not_lt.1 fun l => (lt_self_pow₀ l q1).ne (by rw [← map_pow, o])
  have zs : ∀ z ∈ s, z ^ p ^ n = z := fun z o => (cj z o).elim fun τ k => by rw [← k, ← map_pow, e']
  have df : ∀ z ∈ s, ∀ w ∈ s, z ≠ w → v (z - w)⁻¹ ≤ 1 := fun z a w b o => by
    rw [map_inv₀]
    refine inv_le_one_of_one_le₀ (not_lt.1 fun l => ?_)
    obtain ⟨k, u⟩ := (X ^ p ^ n - X : (abvValuationSubring v na)[X]).binomExpansion ⟨w, z1 w (zs w b)⟩ ⟨z - w, l.le⟩
    replace u := congrArg Subtype.val u
    simp [derivative_X_pow, zs z a, zs w b] at u
    have : (1 : F) = p ^ n * w ^ (p ^ n - 1) + k * (z - w) := mul_right_cancel₀ (sub_ne_zero.2 o) (by linear_combination u)
    refine (et_alt na ?_ ?_).ne (this ▸ v.map_one) <;> rw [map_mul]
    · rw [map_pow, map_pow]; exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (pow_lt_one₀ (v.nonneg _) p1 n0) (pow_le_one₀ (v.nonneg _) (z1 w (zs w b)))
    exact mul_lt_one_of_nonneg_of_lt_one_right k.2 (v.nonneg _) l
  by_cases a0 : a = 0
  · exact ⟨0, by simp [a0]⟩
  have l : C a⁻¹ * q.map (algebraMap M F) ∈ liftsRing (abvValuationSubring v na).subtype := by
    rw [Lagrange.eq_interpolate (s := s) (f := q.map (algebraMap M F)) (Set.injOn_id _) (degree_le_natDegree.trans_lt (Nat.cast_lt.2 (natDegree_map_le.trans_lt (d.trans_eq (by
      rw [Multiset.toFinset_card_of_nodup (nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable M y))), ← (Normal.splits inferInstance y).natDegree_eq_card_roots, natDegree_map]; rfl))))), Lagrange.interpolate_apply, Finset.mul_sum]
    refine sum_mem fun z o => ?_
    obtain ⟨τ, k⟩ := cj z o
    rw [← mul_assoc, ← C_mul]
    refine mul_mem (C'_mem_lifts ⟨⟨_, show v (_ * _) ≤ 1 from ?_⟩, rfl⟩) (prod_mem fun w u => mul_mem (C'_mem_lifts ⟨⟨_, df z o w (Finset.mem_of_mem_erase u) (Finset.ne_of_mem_erase u).symm⟩, rfl⟩)
      (sub_mem (X_mem_lifts _) (C'_mem_lifts ⟨⟨_, z1 w (zs w (Finset.mem_of_mem_erase u))⟩, rfl⟩)))
    rw [eval_map_algebraMap, id, ← k, aeval_algHom_apply, ← r, map_mul, h, ← map_mul, inv_mul_cancel₀ a0, map_one]
  by_contra! o
  refine (abv_sum_lt_of_forall_lt na (Finset.range (q.natDegree + 1)) (f := fun i => q.coeff i • y ^ i) (v.pos a0) fun i _ => ?_).ne (by rw [← aeval_eq_sum_range, ← r])
  obtain ⟨c, u⟩ := (lifts_iff_coeff_lifts _).1 l i
  have := (congrArg v u).ge.trans c.2
  rw [coeff_C_mul, coeff_map, map_mul, map_inv₀, inv_mul_le_one₀ (v.pos a0)] at this
  rw [Algebra.smul_def, map_mul, map_pow]
  exact (mul_le_of_le_one_right (v.nonneg _) (pow_le_one₀ (v.nonneg _) (z1 y e'))).trans_lt (this.lt_of_ne (o _).symm)
theorem abv_eq_prime_zpow_of_mem_adjoin {N : Subfield F} [IsGalois N F] (n1 : ∀ a ∈ N, a ≠ 0 → ∃ n : ℤ, v a = p ^ n) (n2 : ∀ τ : F ≃ₐ[N] F, ∀ a ∈ adjoin (Qb p) (N : Set F), v (τ a) = v a) :
    ∀ a ∈ adjoin N (algebraMap _ F '' {c : Qb p | PadicElementCondition c}), a ≠ 0 → ∃ n : ℤ, v a = p ^ n := fun a m => by
    classical
    obtain ⟨L, l⟩ : ∃ L : IntermediateField N F, ∀ a, a ∈ L ↔ a ∈ adjoin (Qb p) (N : Set F) := ⟨(adjoin (Qb p) (N : Set F)).toSubfield.toIntermediateField fun a => subset_adjoin (Qb p) (N : Set F) a.2, fun _ => .rfl⟩
    obtain ⟨S, s, m⟩ := exists_finset_of_mem_adjoin m
    refine (induction_on_adjoin_finset S (fun K => K ≤ L ∧ ∀ a ∈ K, a ≠ 0 → ∃ n : ℤ, v a = p ^ n) ⟨bot_le, by rintro _ ⟨a, rfl⟩; exact n1 a a.2⟩ fun K x o ⟨k1, k2⟩ => ?_).2 a m
    obtain ⟨θ, t, rfl⟩ := s o
    have le : K⟮algebraMap _ F θ⟯ ≤ extendScalars k1 := adjoin_simple_le_iff.2 ((l _).2 (IntermediateField.algebraMap_mem _ θ))
    refine ⟨le, fun a m o => ?_⟩
    obtain ⟨c, e⟩ := exists_val_eq_val_algebraMap_of_mem_adjoin_Te na vc t m fun τ => n2 (τ.restrictScalars N) a ((l a).1 (le m))
    exact e ▸ k2 c c.2 (v.pos_iff.1 (e ▸ v.pos o))
variable {K : IntermediateField ℚ_[p] (Qb p)} (ba : Ba K 1 p) {M : Subfield F} [IsGalois M F] (m0 : ∀ c : K, algebraMap (Qb p) F c ∈ M) (m1 : ∀ a ∈ M, a ≠ 0 → ∃ n : ℤ, v a = p ^ n)
omit na vc [IsGalois M F] in
include m0 in
theorem algebraMap_mem_adjoin_simple_of_mem₂ (z : Qb p) : ∀ c ∈ K⟮z⟯, algebraMap _ F c ∈ M⟮algebraMap _ F z⟯ := (Subfield.closure_le (t := M⟮algebraMap _ F z⟯.toSubfield.comap (algebraMap (Qb p) F))).2 (Set.union_subset
    (by rintro _ ⟨c, rfl⟩; exact (M⟮algebraMap _ F z⟯).algebraMap_mem ⟨_, m0 c⟩) (Set.singleton_subset_iff.2 (mem_adjoin_simple_self M _)))
include ba
omit na vc in
theorem exists_norm_pow_finrank_eq_prime_zpow (E : IntermediateField K (Qb p)) [FiniteDimensional K E] : (∃ z ∈ E, z ≠ 0 ∧ ‖z‖ ^ Module.finrank K E = p ^ (-1 : ℤ)) ∧ ∀ a ∈ E, a ≠ 0 → ∃ n : ℤ, ‖a‖ ^ Module.finrank K E = p ^ n := by
  have p0 := zero_lt_one.trans (c4_p1 (p := p))
  obtain ⟨z, -, d, -, a, b, c⟩ := c4_up ba E
  rw [one_mul] at d b c
  have k : ∀ (a : Qb p) (n : ℤ), HasValuationEq a (n / Module.finrank K E) → ‖a‖ ^ Module.finrank K E = p ^ (-n) := fun a n e => by
    rw [e, ← Real.rpow_mul_natCast p0.le, neg_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 d), ← Int.cast_neg, Real.rpow_intCast]
  exact ⟨⟨z, a, norm_pos_iff.1 ((Real.rpow_pos_of_pos p0 _).trans_eq (Eq.symm b)), k z 1 (by simpa using b)⟩, fun a m o => (c a m o).elim fun n e => ⟨_, k a n e⟩⟩
include m0 m1
omit na in
theorem exists_algEquiv_extending_constants_aut (g : Qb p ≃ₐ[K] Qb p) : ∃ τ : F ≃ₐ[M] F, ∀ c, τ (algebraMap _ F c) = algebraMap _ F (g c) := by
  have ij := zpow_right_injective₀ (zero_lt_one.trans (c4_p1 (p := p))) c4_p1.ne'
  obtain ⟨b, bc, hb⟩ := CuspidalExtension.exists_continuous_galois_restriction₂ (L := K) (L' := M) (algebraMap (Qb p) F) fun c => ⟨⟨_, m0 c⟩, rfl⟩
  obtain ⟨τ, rfl⟩ := (InfiniteGalois.fixingSubgroup_fixedField ⟨b.range, (isCompact_range bc).isClosed⟩).le (show g ∈ _ from fun c => by
    obtain ⟨a, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) (algebraMap _ F c.1)).2 fun τ => (hb τ _).symm.trans (congrArg _ (c.2 ⟨_, τ, rfl⟩))
    have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) c.1)
    obtain ⟨z, o, z0, u⟩ := (exists_norm_pow_finrank_eq_prime_zpow ba K⟮c.1⟯).1
    obtain ⟨y, w⟩ := (adjoin_simple_eq_bot_iff.2 ⟨a, e⟩).le (algebraMap_mem_adjoin_simple_of_mem₂ m0 _ z o)
    obtain ⟨n, k⟩ := m1 y y.2 ((show y.1 = _ from w).trans_ne ((_root_.map_ne_zero _).2 z0))
    rw [← vc, ← show y.1 = _ from w, k, ← zpow_natCast, ← zpow_mul] at u
    obtain ⟨y, w⟩ := finrank_adjoin_simple_eq_one_iff.1 (Int.natCast_dvd.1 (Dvd.intro_left _ (ij u)) |> Nat.dvd_one.1)
    exact (congrArg g w).symm.trans ((g.commutes y).trans w))
  exact ⟨τ, fun c => (hb τ c).symm⟩
theorem abv_map_sub_self_lt_one_of_mem_adjoin_range (τ : F ≃ₐ[M] F) (n2 : ∀ z : Qb p, v (τ (algebraMap _ F z)) = v (algebraMap _ F z)) {a} (m : a ∈ adjoin M (Set.range (algebraMap (Qb p) F))) (l : v a ≤ 1) : v (τ a - a) < 1 := by
  classical
  have p0 := zero_lt_one.trans (c4_p1 (p := p))
  have ij := zpow_right_injective₀ p0 c4_p1.ne'
  obtain ⟨S, s, m⟩ := exists_finset_of_mem_adjoin m
  obtain ⟨S, rfl⟩ := Finset.subset_set_image_iff.1 (s.trans_eq Set.image_univ.symm) |>.imp fun _ => And.right
  have := finiteDimensional_adjoin (K := K) (S := (S : Set (Qb p))) fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨z, o, z0, u⟩ := (exists_norm_pow_finrank_eq_prime_zpow ba (adjoin _ (S : Set (Qb p)))).1
  have iz := Algebra.IsIntegral.isIntegral (R := K) z
  have := adjoin.finiteDimensional iz
  obtain ⟨n, k⟩ := (exists_norm_pow_finrank_eq_prime_zpow ba _).2 z (mem_adjoin_simple_self _ z) z0
  have e : K⟮z⟯ = adjoin _ (S : Set (Qb p)) := eq_of_le_of_finrank_le (adjoin_simple_le_iff.2 o) (Nat.le_of_dvd Module.finrank_pos (Int.natCast_dvd_natCast.1 (dvd_neg.1 (Dvd.intro_left n (ij (by
    simp only
    rw [zpow_mul, ← k, zpow_natCast, pow_right_comm, u, ← zpow_natCast, ← zpow_mul, neg_one_mul]))))))
  have iy := Algebra.IsIntegral.isIntegral (R := M) (algebraMap _ F z)
  obtain ⟨q, d, r⟩ := (adjoin.powerBasis iy).exists_eq_aeval ⟨a, adjoin_le_iff.2 (by rw [Finset.coe_image]; rintro _ ⟨c, o, rfl⟩; exact algebraMap_mem_adjoin_simple_of_mem₂ m0 z c (e.ge (subset_adjoin _ _ o))) m⟩
  replace r : a = ∑ i ∈ q.support, (q.coeff i).1 * algebraMap _ F z ^ i := ((congrArg (algebraMap _ F) r).trans (aeval_algebraMap_apply F _ q).symm).trans (by rw [aeval_def, eval₂_eq_sum, sum_def]; rfl)
  rw [← e, adjoin.finrank iz] at u
  let φ : K →+* M := ((algebraMap (Qb p) F).comp (algebraMap _ _)).codRestrict M m0
  replace d : ∀ i ∈ q.support, i < (minpoly K z).natDegree := fun i o => (le_natDegree_of_mem_supp i o).trans_lt (d.trans_le ((natDegree_le_natDegree (minpoly.min M _ ((minpoly.monic iz).map φ) (by
    rw [aeval_def, eval₂_map]; exact (hom_eval₂ _ _ (algebraMap (Qb p) F) z).symm.trans (by rw [← aeval_def, minpoly.aeval, map_zero])))).trans natDegree_map_le))
  generalize (minpoly K z).natDegree = E at u d
  have c0 : ∀ i ∈ q.support, (q.coeff i).1 ≠ 0 := fun i o t => mem_support_iff.1 o (Subtype.ext t)
  have w : ∀ i ∈ q.support, ∃ n : ℤ, v ((q.coeff i).1 * algebraMap _ F z ^ i) ^ E = p ^ (n * E - i) := fun i o => (m1 _ (q.coeff i).2 (c0 i o)).imp fun n t => by
    rw [map_mul, t, map_pow, vc, mul_pow, pow_right_comm, u, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ p0.ne', neg_one_mul, sub_eq_add_neg]
  have ds : ∀ (n m : ℤ) i j, i < E → j < E → n * E - i = m * E - j → i = j := fun n m i j a b t => by
    have := Int.eq_zero_of_abs_lt_dvd (m := E) (x := i - j) ⟨n - m, by linear_combination -t⟩ (by rw [abs_lt]; omega)
    omega
  rw [r, map_sum, ← Finset.sum_sub_distrib]
  refine abv_sum_lt_of_forall_lt na _ one_pos fun i o => ?_
  have fx : τ (q.coeff i).1 = (q.coeff i).1 := τ.commutes _
  rcases eq_or_ne i 0 with rfl | i0
  · simp only [pow_zero, mul_one, fx, sub_self, map_zero, one_pos]
  have t := ((val_le_val_sum_of_injOn_val na _ (fun i o => mul_ne_zero (c0 i o) (pow_ne_zero _ ((_root_.map_ne_zero _).2 z0))) (fun i a j b t => (w i a).elim fun n x => (w j b).elim fun m y =>
    ds n m i j (d i a) (d j b) (ij (x.symm.trans (t ▸ y)))) o).trans (r ▸ l)).lt_of_ne fun t => (w i o).elim fun n x => i0 (ds n 0 i 0 (d i o) ((Nat.zero_le _).trans_lt (d i o)) (ij (x.symm.trans (by simp [t]))))
  refine T.K.absoluteValue_sub_lt_of_lt₂ na ?_ t
  rwa [map_mul, fx, map_mul, map_pow, map_pow, n2, ← map_pow, ← map_mul]
end ProPGrothendieck.CurveTowers.V
