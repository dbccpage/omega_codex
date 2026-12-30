import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part27

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.Z
section
variable {F : Type} [Field F]
theorem valuation_lt_one_iff_eq_zero_or_inv_not_mem₄ {W : ValuationSubring F} {z : F} : W.valuation z < 1 ↔ z = 0 ∨ z⁻¹ ∉ W := by
  rcases eq_or_ne z 0 with rfl | h
  · simp
  · rw [← W.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h)), not_le]
    simp [h]
theorem valuation_lt_iff_valuation_div_lt_one₂ {W : ValuationSubring F} {x y : F} (h : y ≠ 0) : W.valuation x < W.valuation y ↔ W.valuation (x / y) < 1 := by
  rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h))]
def absoluteValueValuationSubring (v : AbsoluteValue F ℝ) (na : IsNonarchimedean v) : ValuationSubring F where
  carrier := {a | v a ≤ 1}
  mul_mem' {a b} ha hb := by
    show v (a * b) ≤ 1
    rw [map_mul]; exact mul_le_one₀ ha (v.nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (na a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by
    show v (-a) ≤ 1
    rw [v.map_neg]; exact ha
  mem_or_inv_mem' a := by
    rcases le_total (v a) 1 with h | h
    · exact Or.inl h
    · exact Or.inr (by show v a⁻¹ ≤ 1; rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)
variable {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v)
theorem absoluteValueValuationSubring_lt_one_iff {a : F} : (absoluteValueValuationSubring v na).valuation a < 1 ↔ v a < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₄]
  rcases eq_or_ne a 0 with rfl | h
  · simp
  · rw [show a⁻¹ ∈ absoluteValueValuationSubring v na ↔ v a⁻¹ ≤ 1 from Iff.rfl, map_inv₀, not_le, one_lt_inv₀ (v.pos h)]
    simp [h]
theorem absoluteValueValuationSubring_valuation_lt_iff {x y : F} (h : y ≠ 0) : (absoluteValueValuationSubring v na).valuation x < (absoluteValueValuationSubring v na).valuation y ↔ v x < v y := by
  rw [valuation_lt_iff_valuation_div_lt_one₂ h, absoluteValueValuationSubring_lt_one_iff, map_div₀, div_lt_one (v.pos h)]
include na in
theorem abv_sub_lt_of_lt₂ {x y : F} {r : ℝ} (a : v x < r) (b : v y < r) : v (x - y) < r := by
  rw [sub_eq_add_neg]; exact (na _ _).trans_lt (max_lt a (by rwa [v.map_neg]))
include na in
theorem abv_eq_of_sub_lt {x y : F} (h : v (x - y) < v x) : v y = v x := by
  refine le_antisymm ?_ (le_of_not_gt fun q => ?_)
  · have := na x (-(x - y))
    rw [v.map_neg, max_eq_left h.le] at this
    simpa using this
  · have := na (x - y) y
    rw [sub_add_cancel] at this
    exact absurd this (not_le.2 (max_lt h q))
include na in
theorem abv_prod_sub_prod_lt_one {ι : Type} (s : Finset ι) (A B : ι → F) (h : ∀ i ∈ s, v (A i) ≤ 1 ∧ v (B i) ≤ 1 ∧ v (A i - B i) < 1) :
    v (∏ i ∈ s, A i) ≤ 1 ∧ v (∏ i ∈ s, B i) ≤ 1 ∧ v (∏ i ∈ s, A i - ∏ i ∈ s, B i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s n ih =>
    obtain ⟨i1, i2, i3⟩ := ih fun i m => h i (Finset.mem_insert_of_mem m)
    obtain ⟨h1, h2, h3⟩ := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert n, Finset.prod_insert n]
    refine ⟨by rw [map_mul]; exact mul_le_one₀ h1 (v.nonneg _) i1, by rw [map_mul]; exact mul_le_one₀ h2 (v.nonneg _) i2, ?_⟩
    rw [show A a * ∏ i ∈ s, A i - B a * ∏ i ∈ s, B i = A a * (∏ i ∈ s, A i - ∏ i ∈ s, B i) + (A a - B a) * ∏ i ∈ s, B i by ring]
    refine (na _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul]; exact (mul_le_of_le_one_left (v.nonneg _) h1).trans_lt i3
    · rw [map_mul]; exact (mul_le_of_le_one_right (v.nonneg _) i2).trans_lt h3
include na in
theorem abv_pow_sub_pow_lt_one₃ {a b : F} (h1 : v a ≤ 1) (h2 : v b ≤ 1) (h3 : v (a - b) < 1) (n : ℕ) : v (a ^ n) ≤ 1 ∧ v (b ^ n) ≤ 1 ∧ v (a ^ n - b ^ n) < 1 := by
  simpa using abv_prod_sub_prod_lt_one na (Finset.range n) (fun _ => a) (fun _ => b) fun _ _ => ⟨h1, h2, h3⟩
theorem abv_apply_eq_of_preserves_unit_ball {π : F} (p0 : π ≠ 0) (p1 : v π < 1) (σ : RingAut F) (sp : σ π = π) (h : ∀ a, v (σ a) ≤ 1 ↔ v a ≤ 1) (a : F) : v (σ a) = v a := by
  have P := v.pos p0
  have key : ∀ a, a ≠ 0 → v (σ a) ≤ v a := by
    intro a a0
    by_contra q
    rw [not_le] at q
    have A := v.pos a0
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (v π)⁻¹ ((one_lt_div A).2 q)
    obtain ⟨k, k1, k2⟩ := exists_mem_Ioc_zpow (x := v a ^ n) (y := (v π)⁻¹) (pow_pos A n) ((one_lt_inv₀ P).2 p1)
    have Y : 0 < (v π)⁻¹ ^ (k + 1) := zpow_pos (inv_pos.2 P) _
    have e : ∀ c, v (c ^ n * π ^ (k + 1)) = v c ^ n / (v π)⁻¹ ^ (k + 1) := fun c => by rw [map_mul, map_pow, map_zpow₀, inv_zpow, div_inv_eq_mul]
    have b1 : v (a ^ n * π ^ (k + 1)) ≤ 1 := by rw [e, div_le_one Y]; exact k2
    have b2 := (h _).2 b1
    rw [map_mul, map_pow, map_zpow₀, sp, e, div_le_one Y, zpow_add_one₀ (inv_pos.2 P).ne'] at b2
    have : v (σ a) ^ n = v a ^ n * (v (σ a) / v a) ^ n := by rw [div_pow, mul_div_cancel₀ _ (pow_pos A n).ne']
    rw [this] at b2
    exact absurd b2 (not_le.2 (mul_lt_mul'' k1 hn (zpow_pos (inv_pos.2 P) _).le (inv_pos.2 P).le))
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  refine le_antisymm (key a a0) ?_
  have := key a⁻¹ (inv_ne_zero a0)
  rwa [map_inv₀, map_inv₀, map_inv₀, inv_le_inv₀ (v.pos ((map_ne_zero σ).2 a0)) (v.pos a0)] at this
include na in
theorem root_of_unity_eq_one_of_abv_sub_one_lt_one {ω : F} {l : ℕ} (l0 : l ≠ 0) (vl : v (l : F) = 1) (h : ω ^ l = 1) (q : v (ω - 1) < 1) : ω = 1 := by
  by_contra ne
  have o1 : v ω ≤ 1 := by
    have : v ω ^ l = 1 := by rw [← map_pow, h, map_one]
    exact ((pow_eq_one_iff_of_nonneg (v.nonneg _) l0).1 this).le
  obtain ⟨w, hw⟩ : ∃ w : absoluteValueValuationSubring v na, (w : F) = ω := ⟨⟨ω, o1⟩, rfl⟩
  have d : (w - 1) ∣ (∑ i ∈ Finset.range l, w ^ i) - (l : absoluteValueValuationSubring v na) := by
    have : (∑ i ∈ Finset.range l, w ^ i) - (l : absoluteValueValuationSubring v na) = ∑ i ∈ Finset.range l, (w ^ i - 1) := by simp [Finset.sum_sub_distrib]
    rw [this]
    exact Finset.dvd_sum fun i _ => by simpa using sub_dvd_pow_sub_pow w 1 i
  obtain ⟨T, hT⟩ := d
  have s0 : ∑ i ∈ Finset.range l, ω ^ i = 0 := (mul_eq_zero.1 ((mul_geom_sum ω l).trans (sub_eq_zero.2 h))).resolve_left (sub_ne_zero.2 ne)
  have e := congrArg (fun x : absoluteValueValuationSubring v na => (x : F)) hT
  push_cast at e
  rw [hw, s0, zero_sub] at e
  have e' : v (l : F) = v (ω - 1) * v (T : F) := by rw [← map_mul, ← e, v.map_neg]
  rw [vl] at e'
  exact absurd e'.symm (ne_of_lt ((mul_le_of_le_one_right (v.nonneg _) T.2).trans_lt q))
end
section
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ}
theorem abv_apply_le_one_iff_of_preserves_point {W : ValuationSubring F} (h : CurveTowers.G.IsSpecialFibrePoint₂ p v W) {π : F} (p0 : π ≠ 0) (p1 : v π < 1) (σ : RingAut F) (sp : σ π = π) (k : ∀ a, σ a ∈ W ↔ a ∈ W) (a : F) : v (σ a) ≤ 1 ↔ v a ≤ 1 := by
  have c : ∀ a, v a ≤ 1 ↔ ∀ n : ℕ, π * a ^ n ∈ W := fun a => by
    refine ⟨fun o n => h.2.1 _ ?_, fun o => le_of_not_gt fun q => ?_⟩
    · rw [map_mul, map_pow]; exact (mul_le_of_le_one_right (v.nonneg _) (pow_le_one₀ (v.nonneg _) o)).trans_lt p1
    · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (v π)⁻¹ q
      have := h.1 _ (o n)
      rw [map_mul, map_pow] at this
      exact absurd this (not_le.2 (by rwa [inv_lt_iff_one_lt_mul₀ (v.pos p0), mul_comm] at hn))
  rw [c, c]
  refine forall_congr' fun n => ?_
  rw [← k (π * a ^ n), map_mul, map_pow, sp]
end
theorem exists_nontrivial_character_of_isPGroup {Q : Type} [Group Q] [Finite Q] {l : ℕ} [hl : Fact l.Prime] (hQ : IsPGroup l Q) [Nontrivial Q] {k : Type} [Field k] {ζ : k} (hζ : IsPrimitiveRoot ζ l) :
    ∃ φ : Q →* k, (∀ q, φ q ^ l = 1) ∧ ∃ q, φ q ≠ 1 := by
  obtain ⟨e, he⟩ := IsPGroup.iff_card.1 hQ
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := Nat.exists_eq_succ_of_ne_zero fun o => by
    rw [o, pow_zero] at he
    exact absurd he (Finite.one_lt_card (α := Q)).ne'
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime l (n := e) (he ▸ pow_dvd_pow l e.le_succ)
  have ix : K.index = l := by
    have := K.card_mul_index
    rw [hK, he, pow_succ] at this
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hl.1.pos e) this
  have : K.Normal := Subgroup.normal_of_index_eq_minFac_card (by rw [ix, he, hl.1.pow_minFac e.succ_ne_zero])
  have cq : Nat.card (Q ⧸ K) = l := by rw [← Subgroup.index_eq_card, ix]
  have := isCyclic_of_prime_card cq
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Q ⧸ K)
  let u : kˣ := Units.mk0 ζ (hζ.ne_zero hl.1.ne_zero)
  have ul : u ^ l = 1 := Units.ext (by simpa [u] using hζ.pow_eq_one)
  let f := monoidHomOfForallMemZpowers hγ (g' := u) (by rw [orderOf_eq_card_of_forall_mem_zpowers hγ, cq]; exact orderOf_dvd_of_pow_eq_one ul)
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective γ
  refine ⟨(Units.coeHom k).comp (f.comp (QuotientGroup.mk' K)), fun x => ?_, q, ?_⟩
  · have : (f (QuotientGroup.mk' K x)) ^ l = 1 := by rw [← map_pow, ← cq, pow_card_eq_one', map_one]
    simpa using congrArg Units.val this
  · have : f (QuotientGroup.mk' K q) = u := monoidHomOfForallMemZpowers_apply_gen hγ _
    simp only [MonoidHom.comp_apply, this]
    exact hζ.ne_one hl.1.one_lt
theorem exists_character_extension_sup_normal {P k : Type} [Group P] [CommMonoid k] (H U : Subgroup P) [U.Normal] (χ : H →* k) (hk : ∀ h : H, h.1 ∈ U → χ h = 1) :
    ∃ χ' : ↥(H ⊔ U) →* k, (∀ h : H, χ' ⟨h.1, (le_sup_left : H ≤ H ⊔ U) h.2⟩ = χ h) ∧ ∀ e : ↥(H ⊔ U), e.1 ∈ U → χ' e = 1 := by
  let E := QuotientGroup.quotientInfEquivProdNormalQuotient H U
  let χ₀ : H ⧸ U.subgroupOf H →* k := QuotientGroup.lift _ χ fun h m => MonoidHom.mem_ker.2 (hk h (Subgroup.mem_subgroupOf.1 m))
  refine ⟨χ₀.comp (E.symm.toMonoidHom.comp (QuotientGroup.mk' _)), fun h => ?_, fun e m => ?_⟩
  · have : E.symm (QuotientGroup.mk' _ ⟨h.1, (le_sup_left : H ≤ H ⊔ U) h.2⟩) = QuotientGroup.mk' _ h := E.symm_apply_eq.2 rfl
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, this]
    rfl
  · have : QuotientGroup.mk' (U.subgroupOf (H ⊔ U)) e = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 m)
    simp only [MonoidHom.comp_apply, this, map_one]
theorem isLocallyConstant_of_trivial_on_open_subgroup {E k : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Monoid k] (χ : E →* k) (N : Subgroup E) (o : IsOpen (N : Set E)) (h : ∀ n ∈ N, χ n = 1) : IsLocallyConstant χ :=
  (IsLocallyConstant.iff_exists_open _).2 fun x => ⟨(fun y => x⁻¹ * y) ⁻¹' N, o.preimage (continuous_const_mul _), by simp, fun y m => by
    have := h _ m
    rw [← mul_one (χ x), ← this, ← map_mul, mul_inv_cancel_left]⟩
theorem isOpen_normalCore_and_not_dvd_index {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (ne : l ≠ p) (V : Subgroup P) [nV : V.Normal] (hV : ¬ p ∣ V.index)
    (K : Subgroup P) (oK : IsOpen (K : Set P)) (h : ∀ x ∈ V, x ^ l ∈ K) : IsOpen (K.normalCore : Set P) ∧ ¬ p ∣ K.normalCore.index := by
  have := K.quotient_finite_of_isOpen oK
  have := K.finiteIndex_of_finite_quotient
  have oN := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (K.normalCore_isClosed (K.isClosed_of_isOpen oK))
  refine ⟨oN, fun d => ?_⟩
  have := K.normalCore.quotient_finite_of_isOpen oN
  rw [Subgroup.index_eq_card] at d
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p d
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  have : (x : P ⧸ K.normalCore) ^ (V.index * l) = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, pow_mul]
    refine fun c => ?_
    rw [← conj_pow]
    exact h _ (nV.conj_mem _ (V.pow_index_mem x) c)
  have := hx ▸ orderOf_dvd_of_pow_eq_one this
  rcases (Nat.Prime.dvd_mul Fact.out).1 this with q | q
  · exact hV q
  · exact ne ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 q).symm
theorem exists_openNormalSubgroup_inter_le_of_isOpen {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] {D : Subgroup P} {O : Subgroup D} (o : IsOpen (O : Set D)) :
    ∃ U : OpenNormalSubgroup P, ∀ d : D, d.1 ∈ U → d ∈ O := by
  obtain ⟨S, oS, e⟩ := isOpen_induced_iff.1 o
  have e' : ∀ d : D, d.1 ∈ S ↔ d ∈ O := fun d => Set.ext_iff.1 e d
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oS ((e' 1).2 O.one_mem)
  exact ⟨U, fun d m => (e' d).1 (hU m)⟩
theorem exists_abv_lt_one_of_prod_lt_one {F ι : Type} [Field F] (v : AbsoluteValue F ℝ) (s : Finset ι) (A : ι → F) (h : v (∏ i ∈ s, A i) < 1) : ∃ i ∈ s, v (A i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h
  | insert a s n ih =>
    rw [Finset.prod_insert n, map_mul] at h
    by_cases q : v (A a) < 1
    · exact ⟨a, Finset.mem_insert_self a s, q⟩
    · obtain ⟨i, m, r⟩ := ih ((le_mul_of_one_le_left (v.nonneg _) (not_lt.1 q)).trans_lt h)
      exact ⟨i, Finset.mem_insert_of_mem m, r⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.Z
