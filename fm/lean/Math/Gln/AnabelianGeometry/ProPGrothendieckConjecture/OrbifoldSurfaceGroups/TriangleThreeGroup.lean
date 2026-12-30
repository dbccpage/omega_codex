import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.StatementsCurveGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.AddedCuspUniqueness

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf)

variable {p : ℕ} [Fact p.Prime]

theorem hy_pow {P : Type} [Group P] [TopologicalSpace P] (c : Multiplicative ℤ_[p] →ₜ* P) (s : ℤ_[p]) (n : ℕ) :
    c (ofAdd (s * n)) = c (ofAdd s) ^ n := by
  rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_comm]

theorem surfaceGroup_Nv_of_genus_ge_two {h : ℕ} {G : Type} [Group G] [TopologicalSpace G] [Pf G] (R : CuspidalExtension.ProPSurfaceGroup p (h + 2) 0 G) : NotVirtuallyCommutative G := by
  intro U
  by_contra hn
  push Not at hn
  obtain ⟨h', T, -⟩ := finiteOrderExponent_OS_holds p h G R U
  have : Pf U := ((finite_quotients_auxiliary_lemma_holds p G R.pro U.toSubgroup).2 U.isClosed).1
  have hc := (unitriangular_CU_holds p _ _ U T (by omega)).1
  have : Infinite U := infinite_surface_group_of_hyperbolic finiteOrderExponent_CZ_holds unitriangular_CU_holds T (by omega)
  obtain ⟨x, hx⟩ := exists_ne (1 : U)
  refine hx (Subgroup.mem_bot.1 (hc ▸ Subgroup.mem_center_iff.2 fun y => Subtype.ext ?_))
  exact hn y y.2 x x.2

theorem card_cusps_normal_subgroup {g n k : ℕ} {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [Finite Q] (S : CuspidalExtension.ProPSurfaceGroup p g n P) (t : P →* Q)
    (ht : Function.Surjective t) {i q e} (hC : IsOpenSubgroupCusps (k := k) S t.ker i q e) :
    (k : ℚ) ≤ t.ker.index * ∑ c, (orderOf (t (S.c c (ofAdd 1))) : ℚ)⁻¹ := by
  let f : Fin k → Σ c : Fin n, Q ⧸ Subgroup.zpowers (t (S.c c (ofAdd 1))) := fun b => ⟨i b, (t (q b) : Q ⧸ _)⟩
  have key : ∀ b b' c, i b = c → i b' = c → (t (q b))⁻¹ * t (q b') ∈ Subgroup.zpowers (t (S.c c (ofAdd 1))) → b = b' := by
    rintro b b' c h1 h2 ⟨m, hm⟩
    refine (hC.2 c (q b')).unique ⟨h1, q b' * (S.c c (ofAdd 1 ^ m))⁻¹ * (q b)⁻¹, ?_, ofAdd 1 ^ m, by group⟩ ⟨h2, 1, one_mem _, 1, by simp⟩
    simp only at hm
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_inv, map_zpow, map_zpow, hm]
    group
  have hf : Function.Injective f := by
    intro b b' hb
    have h1 : i b = i b' := congrArg Sigma.fst hb
    refine key b b' (i b') h1 rfl ?_
    have h2 : ∀ (c c' : Fin n) (x y : Q), (⟨c, (x : Q ⧸ _)⟩ : Σ c : Fin n, Q ⧸ Subgroup.zpowers (t (S.c c (ofAdd 1)))) = ⟨c', (y : Q ⧸ _)⟩ →
        x⁻¹ * y ∈ Subgroup.zpowers (t (S.c c' (ofAdd 1))) := by
      intro c c' x y hh
      obtain rfl : c = c' := congrArg Sigma.fst hh
      exact QuotientGroup.eq.1 (eq_of_heq (Sigma.mk.inj hh).2)
    exact h2 _ _ _ _ hb
  have h3 := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sigma, Nat.card_eq_fintype_card, Fintype.card_fin] at h3
  have h4 : t.ker.index = Nat.card Q := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 ht, Subgroup.card_top]
  rw [h4, Finset.mul_sum]
  refine (Nat.cast_le.2 h3).trans (le_of_eq ?_)
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  have h5 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers (t (S.c c (ofAdd 1))))
  rw [Nat.card_zpowers] at h5
  have h6 : (orderOf (t (S.c c (ofAdd 1))) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (orderOf_pos _).ne'
  rw [h5]
  push_cast
  field_simp

theorem exists_notVirtuallyCommutative_quotient_killing_cusps {h k : ℕ} {V : Type} [Group V] [TopologicalSpace V] [Pf V] (T : CuspidalExtension.ProPSurfaceGroup p (h + 2) k V) :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : Pf G) (ψ : V →ₜ* G), NotVirtuallyCommutative G ∧ Function.Surjective ψ ∧ ∀ b s, ψ (T.c b s) = 1 := by
  obtain ⟨G, _, _, _, ⟨R⟩⟩ := everyTypeOccurs_holds p (h + 2) 0
  have hr : CuspidalExtension.rel R.a R.b (fun _ : Fin k => (1 : G)) = 1 := by
    have := R.one
    simpa [CuspidalExtension.rel] using this
  obtain ⟨ψ, ⟨h1, h2, h3⟩, -⟩ := surfaceUniversalProperty_holds p _ _ V T G R.pro _ _ _ hr
  refine ⟨G, _, _, inferInstance, ψ, surfaceGroup_Nv_of_genus_ge_two R, ?_, fun b s => ?_⟩
  · have hd := liftingFiniteQuotients_DN_holds p _ _ G R
    have hc : IsClosed (Set.range ψ) := (isCompact_range ψ.continuous).isClosed
    have hs : (Subgroup.closure (Set.range R.a ∪ Set.range R.b ∪ Set.range fun i => R.c i (ofAdd 1)) : Set G) ⊆ Set.range ψ := by
      change _ ≤ ψ.toMonoidHom.range
      rw [Subgroup.closure_le]
      rintro _ ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
      · exact ⟨_, h1 j⟩
      · exact ⟨_, h2 j⟩
      · exact j.elim0
    intro y
    exact closure_minimal hs hc (hd y)
  · have := ((padicPowersInProPGroups_holds p).2.2 G R.pro 1).unique (y₁ := ψ.comp (T.c b)) (y₂ := 1) (h3 b) rfl
    exact DFunLike.congr_fun this s

theorem notVirtuallyCommutative_of_sum_inv_orderOf_lt_one (hS : ProPSurfaceSubgroupLemma) {P D Q : Type} [Group P] [TopologicalSpace P] [Pf P] [Group D] [TopologicalSpace D] [Pf D] [Group Q] [Finite Q]
    (S : CuspidalExtension.ProPSurfaceGroup p 0 3 P) (φ : P →ₜ* D) (a : Fin 3 → ℕ) (hφ : IsCuspPowerQuotient S φ (fun i => p ^ a i)) (t : P →* Q) (ht : Function.Surjective t)
    (ho : IsOpen (t.ker : Set P)) (h1 : ∀ c, t (S.c c (ofAdd 1)) ^ p ^ a c = 1) (h2 : ∑ c, (orderOf (t (S.c c (ofAdd 1))) : ℚ)⁻¹ < 1) :
    NotVirtuallyCommutative D ∧ ∀ i, φ (S.c i (ofAdd 1)) ≠ 1 := by
  obtain ⟨⟨k, i, q, e, hC⟩, H⟩ := hS p 0 3 P S t.ker (by omega) (by omega) ho
  obtain ⟨⟨h, T, hh, hT⟩, hN⟩ := H k i q e hC
  have hcl : IsClosed (t.ker : Set P) := t.ker.isClosed_of_isOpen ho
  have : Pf t.ker := ((finite_quotients_auxiliary_lemma_holds p P S.pro t.ker).2 hcl).1
  have hk : k < t.ker.index := by
    have h3 := card_cusps_normal_subgroup S t ht hC
    have h4 : (0 : ℚ) < t.ker.index := Nat.cast_pos.2 (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
    have h5 : (k : ℚ) < t.ker.index := by nlinarith
    exact_mod_cast h5
  obtain ⟨h, rfl⟩ : ∃ h', h = h' + 2 := ⟨h - 2, by omega⟩
  obtain ⟨G, _, _, _, ψ, hG, hs, hψ⟩ := exists_notVirtuallyCommutative_quotient_killing_cusps T
  have hd : ∀ b, (p : ℤ_[p]) ^ e b ∣ p ^ a (i b) := fun b => (hC.1 b _).1 (by
    have := hy_pow (S.c (i b)) 1 (p ^ a (i b))
    rw [one_mul, Nat.cast_pow] at this
    rw [MonoidHom.mem_ker, this, map_mul, map_mul, map_pow, h1, mul_one, map_inv, mul_inv_cancel])
  have hK : (φ.toMonoidHom.ker : Set P) ⊆ (ψ.toMonoidHom.ker.map t.ker.subtype : Subgroup P) := by
    rw [hφ.2]
    refine closure_minimal (fun x hx => ?_) ?_
    · refine Subgroup.map_mono ?_ (hN _ hd x hx)
      refine Subgroup.normalClosure_le_normal ?_
      rintro v ⟨b, hv⟩
      obtain ⟨u, w, hw⟩ := hT b
      have hle : e b ≤ a (i b) := (pow_dvd_pow_iff (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
        PadicInt.prime_p.not_isUnit).1 (hd b)
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
      have : v = (w * T.c b (ofAdd (u : ℤ_[p])) * w⁻¹) ^ p ^ m := by
        refine Subtype.ext ?_
        rw [Subgroup.coe_pow, hw, hv, conj_pow, ← hy_pow, hm, pow_add, Nat.cast_pow]
      change ψ v = 1
      rw [this, map_pow, map_mul, map_mul, hψ, mul_one, map_inv, mul_inv_cancel, one_pow]
    · rw [Subgroup.coe_map]
      exact hcl.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton.preimage ψ.continuous)
  refine ⟨fun U => ?_, fun c hc => ?_⟩
  · let U' : Subgroup t.ker := U.toSubgroup.comap (φ.toMonoidHom.comp t.ker.subtype)
    have hU' : IsOpen (U' : Set t.ker) := U.isOpen.preimage (φ.continuous.comp continuous_subtype_val)
    have hm : IsOpenMap ψ := ψ.toMonoidHom.isOpenMap_of_sigmaCompact hs ψ.continuous
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hn⟩ := hG ⟨U'.map ψ.toMonoidHom, hm _ hU'⟩
    refine ⟨_, hx, _, hy, fun hc => hn ?_⟩
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement] at hc ⊢
    obtain ⟨z, hz, hz'⟩ := hK (a := (x * y * x⁻¹ * y⁻¹ : t.ker)) hc
    obtain rfl : z = x * y * x⁻¹ * y⁻¹ := Subtype.ext hz'
    exact hz
  · obtain ⟨z, -, hz⟩ := hK (a := S.c c (ofAdd 1)) hc
    have h3 : t (S.c c (ofAdd 1)) = 1 := hz ▸ z.2
    have h4 := Finset.single_le_sum (f := fun c => (orderOf (t (S.c c (ofAdd 1))) : ℚ)⁻¹) (fun _ _ => by positivity) (Finset.mem_univ c)
    simp only [h3, orderOf_one, Nat.cast_one, inv_one] at h4
    exact absurd h2 (not_lt.2 h4)

theorem notVirtuallyCommutative_of_triangle_orders (hS : ProPSurfaceSubgroupLemma) {P D Q : Type} [Group P] [TopologicalSpace P] [Pf P] [Group D] [TopologicalSpace D] [Pf D] [Group Q] [Finite Q]
    (S : CuspidalExtension.ProPSurfaceGroup p 0 3 P) (φ : P →ₜ* D) (a : Fin 3 → ℕ) (hφ : IsCuspPowerQuotient S φ (fun i => p ^ a i)) (hQ : IsPGroup p Q) (x y z : Q) (h0 : x * y * z = 1)
    (e : Fin 3 → ℕ) (he : ∀ c, e c ≤ a c) (h1 : ∀ c, orderOf (![x, y, z] c) = p ^ e c) (h2 : ∑ c, ((p : ℚ) ^ e c)⁻¹ < 1) :
    NotVirtuallyCommutative D ∧ ∀ i, φ (S.c i (ofAdd 1)) ≠ 1 := by
  obtain ⟨t, ⟨hl, -, -, ht⟩, -⟩ := S.univ Q hQ (fun _ => 1) (fun _ => 1) ![x, y, z] (by simpa [CuspidalExtension.rel, List.ofFn_succ, mul_assoc] using h0)
  have ho : ∀ c, orderOf (t.rangeRestrict (S.c c (ofAdd 1))) = p ^ e c := fun c => by
    rw [← Subgroup.orderOf_coe, MonoidHom.coe_rangeRestrict, ht, h1]
  refine notVirtuallyCommutative_of_sum_inv_orderOf_lt_one hS S φ a hφ t.rangeRestrict t.rangeRestrict_surjective ?_ (fun c => ?_) ?_
  · rw [MonoidHom.ker_rangeRestrict]
    exact hl.isOpen_fiber 1
  · exact orderOf_dvd_iff_pow_eq_one.1 (ho c ▸ pow_dvd_pow _ (he c))
  · simpa only [ho, Nat.cast_pow] using h2

theorem exists_three_group_orderOf_three_three_nine : ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (x y z : Q), IsPGroup 3 Q ∧ x * y * z = 1 ∧
    orderOf x = 3 ^ 1 ∧ orderOf y = 3 ^ 1 ∧ orderOf z = 3 ^ 2 := by
  let A := Multiplicative (ZMod 3)
  let x : A ≀ᵣ A := ⟨1, ofAdd 1⟩
  let y : A ≀ᵣ A := ⟨fun s => if s = 1 then ofAdd 1 else 1, 1⟩
  let w : A ≀ᵣ A := ⟨fun _ => ofAdd 1, 1⟩
  have hw : (x * y) ^ 3 = w := by rw [pow_three, RegularWreathProduct.ext_iff]; decide
  refine ⟨A ≀ᵣ A, inferInstance, inferInstance, x, y, (x * y)⁻¹, IsPGroup.of_card (n := 4) ?_, mul_inv_cancel _, ?_, ?_, ?_⟩
  · rw [RegularWreathProduct.card]
    simp [A]
  · refine orderOf_eq_prime (p := 3) ?_ ?_
    · rw [pow_three, RegularWreathProduct.ext_iff]; decide
    · rw [Ne, RegularWreathProduct.ext_iff]; decide
  · refine orderOf_eq_prime (p := 3) ?_ ?_
    · rw [pow_three, RegularWreathProduct.ext_iff]; decide
    · rw [Ne, RegularWreathProduct.ext_iff]; decide
  · rw [orderOf_inv]
    refine orderOf_eq_prime_pow (n := 1) ?_ ?_
    · rw [pow_one, hw, RegularWreathProduct.ext_iff]; decide
    · rw [pow_succ, pow_mul, pow_one, hw, pow_three, RegularWreathProduct.ext_iff]; decide

theorem orbifoldQuotientLemma3_of (hS : ProPSurfaceSubgroupLemma) : OrbifoldQuotientLemma3 := by
  intro p _ P D _ _ _ _ _ _ S φ a hp h hφ
  have pp : p.Prime := Fact.out
  have ha : ∀ c, 1 ≤ a c := fun c => by
    by_contra h0
    have h4 := Finset.single_le_sum (f := fun c => ((p : ℚ) ^ a c)⁻¹) (fun _ _ => by positivity) (Finset.mem_univ c)
    simp only [show a c = 0 by omega, pow_zero, inv_one] at h4
    exact absurd h (not_lt.2 h4)
  by_cases h3 : p = 3
  · subst h3
    obtain ⟨Q, _, _, x, y, z, hQ, h0, hx, hy, hz⟩ := exists_three_group_orderOf_three_three_nine
    have h1 : y * z * x = 1 := by rw [mul_eq_one_comm, ← mul_assoc, h0]
    have h2 : z * x * y = 1 := by rw [mul_eq_one_comm, ← mul_assoc, h1]
    have a0 := ha 0
    have a1 := ha 1
    have a2 := ha 2
    by_cases b2 : 2 ≤ a 2
    · exact notVirtuallyCommutative_of_triangle_orders hS S φ a hφ hQ x y z h0 ![1, 1, 2] (fun c => by fin_cases c <;> assumption)
        (fun c => by fin_cases c <;> assumption) (by simp [Fin.sum_univ_succ]; norm_num)
    by_cases b1 : 2 ≤ a 1
    · exact notVirtuallyCommutative_of_triangle_orders hS S φ a hφ hQ y z x h1 ![1, 2, 1] (fun c => by fin_cases c <;> assumption)
        (fun c => by fin_cases c <;> assumption) (by simp [Fin.sum_univ_succ]; norm_num)
    by_cases b0 : 2 ≤ a 0
    · exact notVirtuallyCommutative_of_triangle_orders hS S φ a hφ hQ z x y h2 ![2, 1, 1] (fun c => by fin_cases c <;> assumption)
        (fun c => by fin_cases c <;> assumption) (by simp [Fin.sum_univ_succ]; norm_num)
    rw [Fin.sum_univ_three, show a 0 = 1 by omega, show a 1 = 1 by omega, show a 2 = 1 by omega] at h
    norm_num at h
  · have h4 : 3 < p := by have := pp.two_le; omega
    have hc : Nat.card (Multiplicative (ZMod p)) = p := by simp
    have ho : ∀ s : ZMod p, s ≠ 0 → orderOf (ofAdd s) = p ^ 1 := fun s hs => by
      rw [pow_one]
      exact orderOf_eq_prime (by rw [← ofAdd_nsmul]; simp) (by simpa using hs)
    have h2 : (-2 : ZMod p) ≠ 0 := by
      rw [neg_ne_zero]
      intro h0
      have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h0))
      omega
    refine notVirtuallyCommutative_of_triangle_orders hS S φ a hφ (IsPGroup.of_card (n := 1) (by rw [hc, pow_one])) (ofAdd (1 : ZMod p)) (ofAdd 1) (ofAdd (-2))
      (by rw [← ofAdd_add, ← ofAdd_add]; norm_num) (fun _ => 1) ha (fun c => ?_) ?_
    · fin_cases c
      · exact ho 1 one_ne_zero
      · exact ho 1 one_ne_zero
      · exact ho _ h2
    · have h5 : (3 : ℚ) < p := by exact_mod_cast h4
      rw [Fin.sum_univ_three, pow_one]
      have h6 : (p : ℚ)⁻¹ < 3⁻¹ := inv_strictAnti₀ (by norm_num) h5
      linarith

theorem orbifoldQuotientLemma3_of_orbifoldQuotientLemma1 : ProPSurfaceSubgroupLemma → OrbifoldQuotientLemma1 → OrbifoldQuotientLemma3 := fun hS _ => orbifoldQuotientLemma3_of hS
end ProPGrothendieck.OrbifoldSurfaceGroup
