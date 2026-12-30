import Gln.AnabelianGeometry.Foundations.FundamentalGroups.DrinfeldLemma.TensorProductLift
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.TraceDivisibility.CoefficientAlgebra
noncomputable section
open Classical Matrix Kronecker
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.RigI
open SpecializationOpenStabilizer RigD FrobeniusDegreeDensity FrobeniusElementExistence₄ TraceDivisibilityCharacters.KOfC
theorem rt {E n : Type} [Field E] [Fintype n] [DecidableEq n] (M : Matrix n n E) (a : E) : a ∈ M.charpoly.roots ↔ ∃ v, v ≠ 0 ∧ M *ᵥ v = a • v := by
  rw [Polynomial.mem_roots M.charpoly_monic.ne_zero, Polynomial.IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  simp [sub_mulVec, sub_eq_zero, eq_comm]
theorem pow_mem_charpoly_pow_roots {E n : Type} [Field E] [Fintype n] [DecidableEq n] {M : Matrix n n E} {a : E} (h : a ∈ M.charpoly.roots) (k : ℕ) : a ^ k ∈ (M ^ k).charpoly.roots := by
  obtain ⟨v, v0, h⟩ := (rt _ _).1 h
  refine (rt _ _).2 ⟨v, v0, ?_⟩
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']
theorem mul_mem_roots_charpoly_of_kronecker {E n m d : Type} [Field E] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype d] [DecidableEq d] {M : Matrix n n E} {N : Matrix m m E} {R : Matrix d d E}
    {P : Matrix d (n × m) E} {P' : Matrix (n × m) d E} (hP : P' * P = 1) (h : R * P = P * M ⊗ₖ N) {a b : E} (ha : a ∈ M.charpoly.roots) (hb : b ∈ N.charpoly.roots) : a * b ∈ R.charpoly.roots := by
  obtain ⟨v, v0, hv⟩ := (rt _ _).1 ha
  obtain ⟨w, w0, hw⟩ := (rt _ _).1 hb
  refine (rt _ _).2 ⟨P *ᵥ fun z => v z.1 * w z.2, fun e => ?_, ?_⟩
  · have := congrArg (P' *ᵥ ·) e
    simp only [mulVec_mulVec, hP, one_mulVec, mulVec_zero] at this
    obtain ⟨i, hi⟩ := Function.ne_iff.1 v0
    obtain ⟨j, hj⟩ := Function.ne_iff.1 w0
    exact mul_ne_zero hi hj (congrFun this (i, j))
  · rw [mulVec_mulVec, h, ← mulVec_mulVec, ← mulVec_smul]
    congr 1
    ext ⟨i, j⟩
    have h1 := congrFun hv i
    have h2 := congrFun hw j
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, kroneckerMap_apply] at h1 h2 ⊢
    rw [mul_mul_mul_comm, ← h1, ← h2, Finset.sum_mul_sum]
    simp only [mul_mul_mul_comm]
theorem card_charpoly_roots₂ {E : Type} [Field E] [IsAlgClosed E] {n : ℕ} (M : Matrix (Fin n) (Fin n) E) : M.charpoly.roots.card = n := by
  rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin]
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A D : Type} [CommRing A] [IsDomain A] [Algebra ka A] [CommRing D] [IsDomain D] [Algebra ka D]
theorem down {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] (r : G →* FractionFieldGaloisGroup A) (hr : Continuous r) (hs : Function.Surjective r) {e : ℕ}
    (σ : G →* Matrix (Fin e) (Fin e) (PadicAlgCl l)) (h1 : ∀ i j, (fun g => σ g i j) ∈ ContinuousCoefficientAlgebra l ∅) (h2 : ∀ g, r g = 1 → σ g = 1) :
    ∃ ρ c f, ∀ g, ((⟨e, ρ, c, f⟩ : LadicGaloisSystem l A).ρ (r g)).val = σ g := by
  let ρ := r.liftOfRightInverse _ (Function.rightInverse_surjInv hs) ⟨σ.toHomUnits, fun g hg => Units.ext (h2 g hg)⟩
  have h : ∀ g, (ρ (r g)).val = σ g := fun g => congrArg Units.val (r.liftOfRightInverse_comp_apply _ _ _ g)
  obtain ⟨E, a, b⟩ := common (ι := Fin e × Fin e) _ fun z => h1 z.1 z.2
  refine ⟨ρ, fun i j => (hr.isClosedMap.isQuotientMap hr hs).continuous_iff.2 ?_, ⟨E, a, fun g i j => ?_⟩, h⟩
  · simpa only [Function.comp_def, h] using (h1 i j).1
  · obtain ⟨g, rfl⟩ := hs g
    rw [h]; exact b (i, j) g
theorem top [Finite ka] {F : FractionFieldGaloisGroup A} (hF : Deg ka F 1) (H : Subgroup (FractionFieldGaloisGroup A)) (hc : IsClosed (H : Set (FractionFieldGaloisGroup A))) (h1 : F ∈ H) (h2 : ∀ g, Geo g → g ∈ H) (g : FractionFieldGaloisGroup A) : g ∈ H := by
  obtain ⟨r, hr, w, hw, s, hs, rfl⟩ := dens le_rfl hF g
  obtain rfl : r = 0 := by omega
  exact H.mul_mem (h2 w (deg_zero.1 hw)) (closure_minimal (by rintro _ ⟨k, rfl⟩; exact H.pow_mem h1 k) hc hs)
theorem sec [Finite ka] {F : FractionFieldGaloisGroup A} (hF : Deg ka F 1) (g : FractionFieldGaloisGroup A) (h1 : g ∈ (Subgroup.zpowers F).topologicalClosure) (h2 : Geo g) : g = 1 := by
  have : CompactSpace (FractionFieldGaloisGroup A) := absoluteGaloisCompact_holds _
  by_contra h
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := g)) (Ne.symm h)
  have := Subgroup.quotient_finite_of_isOpen U.toSubgroup U.isOpen
  have M0 : U.toSubgroup.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have q1 : 1 < Nat.card ka := Finite.one_lt_card
  have q2 := Nat.one_lt_pow M0 q1
  have : NeZero ((Nat.card ka ^ U.toSubgroup.index - 1 : ℕ) : FractionFieldClosure A) := ⟨by
    have := Fintype.ofFinite ka
    rw [Nat.cast_pred (by omega), Nat.cast_pow, ← map_natCast (algebraMap ka _), Nat.card_eq_fintype_card, FiniteField.cast_card_eq_zero]
    simp [M0]⟩
  obtain ⟨x, hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (FractionFieldClosure A) (Nat.card ka ^ U.toSubgroup.index - 1)
  have fo : IsOfFinOrder x := hx.isOfFinOrder (by omega)
  obtain ⟨_, ⟨a, b⟩, k, rfl⟩ := mem_closure_iff.1 h1 _ ((U.isOpen.preimage (continuous_const_mul g⁻¹)).inter (stab_open x)) ⟨by simp, h2 x fo⟩
  have h3 : ∀ n : ℕ, F ^ n ∈ MulAction.stabilizer (FractionFieldGaloisGroup A) x → F ^ n ∈ U.toSubgroup := fun n hn => by
    have : x ^ (Nat.card ka ^ n - 1) = 1 := mul_right_cancel₀ (hx.ne_zero (by omega)) (by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega)), one_mul]
      exact (by simpa using deg_pow hF n x fo : _ = _).symm.trans hn)
    have := Nat.gcd_eq_left (hx.dvd_of_pow_eq_one _ this)
    rw [Nat.pow_sub_one_gcd_pow_sub_one] at this
    have h4 := Nat.one_le_pow (U.toSubgroup.index.gcd n) _ (by omega : 0 < Nat.card ka)
    obtain ⟨c, rfl⟩ := Nat.gcd_eq_left_iff_dvd.1 (Nat.pow_right_injective q1 (by omega : Nat.card ka ^ U.toSubgroup.index.gcd n = Nat.card ka ^ U.toSubgroup.index))
    rw [pow_mul]; exact pow_mem (Subgroup.pow_index_mem _ F) c
  have h4 : F ^ k ∈ U.toSubgroup := by
    have b : F ^ k ∈ MulAction.stabilizer (FractionFieldGaloisGroup A) x := b
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
    · exact h3 n b
    · rw [_root_.zpow_neg, inv_mem_iff] at b ⊢; exact h3 n b
  exact hU (show g ∈ U.toSubgroup from inv_mem_iff.1 ((U.toSubgroup.mul_mem_cancel_right h4).1 a)) rfl
theorem dense_frobenius_elements (hc : Cheb) (hb : Base ka kb l) {a : A} (h : Nice ka A a) {F : FractionFieldGaloisGroup A} (hF : Deg ka F 1) : Dense {g : FractionFieldGaloisGroup A | ∃ n, 1 ≤ n ∧ ∃ z ∈ RationalPointsOfBasicOpen ka kb a n, Frb z n g} := by
  have : CompactSpace (FractionFieldGaloisGroup A) := absoluteGaloisCompact_holds _
  have := hb.1
  refine dense_iff_inter_open.2 fun O hO hne => ?_
  obtain ⟨g, hg, n, hn⟩ := (dense le_rfl hF).inter_open_nonempty O hO hne
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hO.preimage (continuous_const_mul g)) (by simpa using hg)
  have := Subgroup.quotient_finite_of_isOpen U.toSubgroup U.isOpen
  have M0 : 0 < U.toSubgroup.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  obtain ⟨n₀, H⟩ := hc ka kb l A a U.toSubgroup hb h U.isOpen
  obtain ⟨z, hz, g', a, b⟩ := H _ _ (by nlinarith) (deg_mul hn (deg_pow hF (U.toSubgroup.index * (n₀ + 1))))
  refine ⟨g', ?_, _, by nlinarith, z, hz, a⟩
  have := hU (U.toSubgroup.mul_mem (pow_mem (Subgroup.pow_index_mem _ F) (n₀ + 1)) b)
  simpa [← pow_mul, mul_assoc] using this
theorem pure (hp : Pts) (hb : Base ka kb l) {a : A} {d : D} (h : Nice ka A a) (hd : Nice ka D d) (f : A →ₐ[ka] D) (r : FractionFieldGaloisGroup D →* FractionFieldGaloisGroup A)
    (hr : ∀ g n (z : D →ₐ[ka] kb), Frb z n g → Frb (z.comp f) n (r g)) (hz : ∀ x : A →ₐ[ka] kb, x a ≠ 0 → ∃ z : D →ₐ[ka] kb, z d ≠ 0 ∧ z.comp f = x)
    (R : LadicGaloisSystem l D) (hR : R.IsNormalizedPureSystem ka kb d) (S : LadicGaloisSystem l A) (h1 : S.HasFiniteDeterminant) (h2 : S.Unr kb ka a)
    (h3 : ∀ g, ∃ b, ∀ x ∈ (S.ρ (r g)).val.charpoly.roots, x * b ∈ (R.ρ g).val.charpoly.roots) (io : PadicAlgCl l →+* ℂ) : S.Pure kb ka a io 0 := by
  intro n hn x hx α hα
  have := hd.2.1
  by_cases ex : ∃ g, Frb x n g
  swap
  · simp [LadicGaloisSystem.ev, ex] at hα
  obtain ⟨g, hg⟩ := ex
  obtain ⟨z, z1, rfl⟩ := hz x hx
  obtain ⟨m, hm, z2⟩ := ex_rat hb z
  obtain ⟨γ, hγ⟩ := exists_Frb_of_mem_PQ hp hb hd (n := n * m) ⟨z1, mul_comm m n ▸ rat_mul z2 n⟩
  rw [ev_eq hp hb h h2 hx hg] at hα
  have h4 := pow_mem_charpoly_pow_roots hα m
  rw [← Units.val_pow_eq_pow_val, ← map_pow, inv_pow, ← ev_eq hp hb h h2 hx (frobenius_pow₂ hg m), ev_eq hp hb h h2 hx (hr _ _ _ hγ), ← map_inv] at h4
  obtain ⟨β, hβ⟩ := h3 γ⁻¹
  have h5 : ∀ y ∈ (S.ρ (r γ⁻¹)).val.charpoly.roots, ‖io y‖ = ‖io β‖⁻¹ := fun y hy => by
    have := hR.2.2.2 io _ (Nat.mul_pos hn hm) z z1 _ (ev_eq hp hb hd hR.2.2.1 z1 hγ ▸ hβ y hy)
    rw [zero_mul, Real.rpow_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, map_mul, norm_mul] at this
    exact eq_inv_of_mul_eq_one_left this
  have h6 : IsOfFinOrder (GeneralLinearGroup.det (S.ρ (r γ⁻¹))) := finite_powers.1 ((h1.preimage Units.val_injective.injOn).subset (by
    rintro _ ⟨k, rfl⟩; exact ⟨r γ⁻¹ ^ k, by simp⟩))
  have h7 : ‖io (S.ρ (r γ⁻¹)).val.det‖ = 1 := ((io.toMonoidHom.comp (Units.coeHom _)).isOfFinOrder h6).norm_eq_one
  rw [det_eq_prod_roots_charpoly, ← normHom_apply, map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_congr (f := normHom ∘ io) rfl h5, Multiset.map_const', Multiset.prod_replicate,
    pow_eq_one_iff_of_nonneg (by positivity) (Multiset.card_pos_iff_exists_mem.2 ⟨_, h4⟩).ne', ← h5 _ h4, map_pow, norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)] at h7
  simp [h7]
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.RigI
