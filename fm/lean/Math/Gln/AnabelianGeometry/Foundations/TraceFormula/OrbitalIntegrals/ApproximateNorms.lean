import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.ConstantExtension
noncomputable section
open Classical MulAction
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics
variable {Z Z' Y Y' Om : Type} [Group Z] [Group Z'] [MulAction Z Y] [MulAction Z' Y'] [Field Om]

def IsOrbitTransversalModSubgroup (U : Subgroup Z) (f : Y → Om) (S : Finset Y) : Prop :=
  (∀ y, f y ≠ 0 → ∃ c : Z, c • y ∈ S) ∧ ∀ y ∈ S, ∀ c : Z, c • y ∈ S ↔ c ∈ U

theorem exists_isOrbitTransversal {U : Subgroup Z} {f : Y → Om} (h : HasFiniteOrbitSupport U f) : ∃ S, IsOrbitTransversalModSubgroup U f S := by
  obtain ⟨⟨hi, T, hT⟩, hs⟩ := h
  have h1 : {o : orbitRel.Quotient Z Y | f o.out ≠ 0}.Finite := by
    refine (T.finite_toSet.image (Quotient.mk _)).subset fun o ho => ?_
    obtain ⟨c, hc⟩ := hT _ ho
    exact ⟨_, hc, (Quotient.sound (mem_orbit _ c)).trans o.out_eq⟩
  refine ⟨(h1.biUnion fun o ho => (hs _ ho).2).toFinset, fun y hy => ?_, fun y hy c => ?_⟩
  · obtain ⟨c, hc⟩ : (Quotient.mk (orbitRel Z Y) y).out ∈ orbit Z y := Quotient.exact (s := orbitRel Z Y) (Quotient.out_eq _)
    have hc : c • y = _ := hc
    refine ⟨c, ?_⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_iUnion]
    exact ⟨Quotient.mk (orbitRel Z Y) y, by simpa [← hc, hi] using hy, hc ▸ mem_orbit_self _⟩
  · simp only [Set.Finite.mem_toFinset, Set.mem_iUnion] at hy ⊢
    obtain ⟨o, ho, a, rfl⟩ := hy
    refine ⟨fun ⟨o', _, b, hb⟩ => ?_, fun hc => ⟨o, ho, ⟨c, hc⟩ * a, mul_smul c a.1 _⟩⟩
    have hb : (b.1⁻¹ * c * a.1) • o.out = o'.out := by
      rw [mul_smul, mul_smul, inv_smul_eq_iff]; exact hb.symm
    have : o' = o := by
      rw [← o.out_eq, ← o'.out_eq]; exact Quotient.sound ⟨_, hb⟩
    subst this
    exact (mul_mem_cancel_left (inv_mem b.2)).1 ((mul_mem_cancel_right a.2).1 ((hs _ ho).1 hb))

theorem os_eq_sum_of_isOrbitTransversal {U : Subgroup Z} [hU : U.Normal] {f : Y → Om} (hi : ∀ (c : Z) y, f (c • y) = f y) {S} (h : IsOrbitTransversalModSubgroup U f S) :
    os U f = ∑ y ∈ S, f y := by
  rw [os, finsum_eq_sum_of_support_subset (s := S.image (Quotient.mk (orbitRel Z Y))),
    ← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk (orbitRel Z Y)) (fun y hy => Finset.mem_image_of_mem _ hy)]
  · refine Finset.sum_congr rfl fun o ho => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ho
    obtain ⟨c, hc⟩ : (Quotient.mk (orbitRel Z Y) y).out ∈ orbit Z y := Quotient.exact (s := orbitRel Z Y) (Quotient.out_eq _)
    have hc : c • y = _ := hc
    rw [← hc, hi, Finset.sum_congr rfl (g := fun _ => f y), Finset.sum_const, nsmul_eq_mul, mul_comm, ← Set.ncard_coe_finset,
      ← Set.ncard_image_of_injective _ (MulAction.injective c⁻¹)]
    · congr 3
      ext z
      simp only [Set.mem_image, Finset.coe_filter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        have : c⁻¹ • (a • c • y) = (c⁻¹ * a.1 * c) • y := by rw [mul_smul, mul_smul]; rfl
        show c⁻¹ • (a • c • y) ∈ S ∧ Quotient.mk _ (c⁻¹ • (a • c • y)) = _
        rw [this]
        exact ⟨(h.2 y hy _).2 (hU.conj_mem' _ a.2 c), Quotient.sound (mem_orbit _ _)⟩
      · rintro ⟨hz, e⟩
        obtain ⟨a, rfl⟩ : z ∈ orbit Z y := Quotient.exact e
        refine ⟨_, ⟨⟨_, hU.conj_mem _ ((h.2 y hy a).1 hz) c⟩, rfl⟩, ?_⟩
        simp [mul_smul]
    · intro z hz
      obtain ⟨a, rfl⟩ : z ∈ orbit Z y := Quotient.exact (Finset.mem_filter.1 hz).2
      exact hi a y
  · intro o ho
    obtain ⟨c, hc⟩ := h.1 _ (left_ne_zero_of_mul ho)
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, hc, (Quotient.sound (mem_orbit _ c)).trans o.out_eq⟩)

theorem orbitSum_eq_sum_of_rel [CharZero Om] {U : Subgroup Z} {U' : Subgroup Z'} [U'.Normal] {f : Y → Om} {f' : Y' → Om} {S} (h : IsOrbitTransversalModSubgroup U f S)
    (hi : ∀ (c : Z') y, f' (c • y) = f' y) (r : Y' → Y → Prop) (φ : Z → Z') (m : ℕ) (hm : m ≠ 0) (hφ : Function.Surjective φ)
    (h1 : ∀ x y y', r x y → r x y' → y = y') (h2 : ∀ x y e, r x y → r (φ e • x) (e • y)) (h3 : ∀ e, φ e ∈ U' ↔ e ∈ U)
    (h4 : ∀ y, {x | r x y}.ncard = m) (h5 : ∀ x, f' x ≠ 0 → ∃ y, r x y) (h6 : ∀ x y, r x y → f' x = f y / m) :
    os U' f' = ∑ y ∈ S, f y := by
  have hf : ∀ y, {x | r x y}.Finite := fun y => Set.finite_of_ncard_ne_zero (by rwa [h4])
  rw [os_eq_sum_of_isOrbitTransversal hi (S := S.biUnion fun y => (hf y).toFinset), Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => f y / m) fun x hx => h6 x y (by simpa using hx), Finset.sum_const,
      ← Set.ncard_eq_toFinset_card _ (hf y), h4, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm)]
  · intro y _ y' _ hy
    exact Finset.disjoint_left.2 fun x hx hx' => hy (h1 x y y' (by simpa using hx) (by simpa using hx'))
  · refine ⟨fun x hx => ?_, fun x hx c => ?_⟩
    · obtain ⟨y, hy⟩ := h5 x hx
      obtain ⟨c, hc⟩ := h.1 y (by rintro e; exact hx (by rw [h6 x y hy, e, zero_div]))
      exact ⟨φ c, by simpa using ⟨_, hc, h2 x y c hy⟩⟩
    · obtain ⟨c, rfl⟩ := hφ c
      simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx ⊢
      obtain ⟨y, hy, hx⟩ := hx
      rw [h3, ← h.2 y hy]
      exact ⟨fun ⟨y', hy', hr⟩ => h1 _ _ _ hr (h2 x y c hx) ▸ hy', fun hc => ⟨_, hc, h2 x y c hx⟩⟩

theorem ncard_coset_image_eq_relIndex {G : Type} [Group G] (A B : Subgroup G) (a : G) :
    {x : G ⧸ A | ∃ j ∈ B, x = (a * j : G)}.ncard = A.relIndex B := by
  have : stabilizer B ((1 : G) : G ⧸ A) = A.subgroupOf B := by
    ext j
    exact (SetLike.ext_iff.1 (stabilizer_quotient A) j.1).trans Subgroup.mem_subgroupOf.symm
  rw [Subgroup.relIndex, ← this, index_stabilizer, ← Set.ncard_image_of_injective (orbit _ _) (MulAction.injective a)]
  congr 1
  ext x
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, ⟨⟨j, hj⟩, rfl⟩, show ((a * (j * 1) : G) : G ⧸ A) = _ by rw [mul_one]⟩
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, j.2, show ((a * (j * 1) : G) : G ⧸ A) = _ by rw [mul_one]⟩

theorem prod_add_mul_first_order_dvd {C : Type} [CommRing C] (T d : C) (hd : T ∣ d) (a c : ℕ → C) (ha : ∀ i, T ∣ a i - 1) (n : ℕ) :
    T ∣ ∏ i ∈ Finset.range n, a i - 1 ∧
    T * d ∣ ∏ i ∈ Finset.range n, (a i + c i * d) - ∏ i ∈ Finset.range n, a i - (∑ i ∈ Finset.range n, c i) * d := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨⟨u, hu⟩, v, hv⟩ := ih
    obtain ⟨w, hw⟩ := ha n
    obtain ⟨z, hz⟩ := hd
    simp only [Finset.prod_range_succ, Finset.sum_range_succ]
    refine ⟨⟨u * a n + w, by linear_combination a n * hu + hw⟩,
      v * (a n + c n * d) + c n * u + (∑ i ∈ Finset.range n, c i) * (w + c n * z), ?_⟩
    linear_combination (a n + c n * d) * hv + c n * d * hu + (∑ i ∈ Finset.range n, c i) * d * hw + (∑ i ∈ Finset.range n, c i) * d * c n * hz

theorem exists_approx_norm_one_add {C : Type} [CommRing C] (s : C →+* C) (n : ℕ) (hn : 1 ≤ n) (hs : ∀ a, s^[n] a = a) (T c : C) (hT : s T = T)
    (hc : ∑ i ∈ Finset.range n, s^[i] c = 1) (M : ℕ) : ∃ p, T ∣ p - 1 ∧ T ^ (M + 1) ∣ 1 + T - ∏ i ∈ Finset.range n, s^[i] p := by
  induction M with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ M ih =>
    obtain ⟨p, hp, hd⟩ := ih
    have h1 : s (∏ i ∈ Finset.range n, s^[i] p) = ∏ i ∈ Finset.range n, s^[i] p := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [map_prod]
      simp only [← Function.iterate_succ_apply' s]
      rw [Finset.prod_range_succ, Finset.prod_range_succ', hs]; rfl
    generalize e : 1 + T - ∏ i ∈ Finset.range n, s^[i] p = d at hd
    have h2 : s d = d := by rw [← e, map_sub, map_add, map_one, hT, h1]
    have h3 : T ∣ d := (dvd_pow_self T M.succ_ne_zero).trans hd
    refine ⟨p + c * d, by rw [add_sub_right_comm]; exact hp.add (h3.mul_left c), ?_⟩
    have := (prod_add_mul_first_order_dvd T d h3 (fun i => s^[i] p) (fun i => s^[i] c) (fun i => by
      have := map_dvd (s ^ i) hp
      rwa [map_sub, map_one, RingHom.coe_pow, Function.iterate_fixed hT] at this) n).2
    simp only [iterate_map_add, iterate_map_mul, Function.iterate_fixed h2]
    rw [hc] at this
    rw [pow_succ', ← dvd_neg]
    convert (mul_dvd_mul_left T hd).trans this using 1
    linear_combination -e
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
