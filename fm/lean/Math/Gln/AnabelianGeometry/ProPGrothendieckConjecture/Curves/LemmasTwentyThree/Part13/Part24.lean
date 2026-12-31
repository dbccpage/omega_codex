import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.K
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative Subgroup
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_killingClassForm_mean_of_two (lu : SmoothLayersFormModPower) (mp : MeanOfTwoForms) (dv : FormDivisionLemma) (q : ℕ) (c₀ : ℝ) (h₀ : c₀ < 1) : ∃ c < (1 : ℝ), ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q) (J : Type) [Finite J] (v : J → AbsoluteValue T.KK ℝ) D (ζ : ℕ → Qb p) (r : J → ℝ)
    (K N : Subgroup Y.Q) (U : OpenSubgroup Y.Q) (s : J → _), (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) → K ≤ N → EveryKillingClassIsNorm p K U.toSubgroup →
    (∀ j, IsNonarchimedean (v j) ∧ (∀ c : Qb p, v j (algebraMap _ _ c) = ‖c‖) ∧ 0 < r j ∧ IsSmoothWithCoordinate (v j) D (fx _ T.af U) (s j) ∧ ∀ u ∈ U, ∃ d ∈ DistinguishedElements T (v j), d⁻¹ * u ∈ N) → p = q →
    ∀ ξ ∈ KillingClassForms T v D ζ r N N U c₀, ∀ ξ' ∈ KillingClassForms T v D ζ r N N U c₀, ∃ μ ∈ KillingClassForms T v D ζ r K N U c, ∀ j, v j (μ ^ p - ξ ^ (p - 1) * ξ') ≤ (c * r j) ^ p := by
  obtain ⟨cM, cM1, mp⟩ := mp q
  obtain ⟨c₁, b1, b2, b3⟩ : ∃ c₁ : ℝ, c₁ < 1 ∧ c₀ ≤ c₁ ∧ 4 / 5 ≤ c₁ := ⟨max c₀ (4 / 5), max_lt h₀ (by norm_num), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨c, c1, c2, c3, c4⟩ := ((((continuous_pow q).tendsto' 1 1 (one_pow q)).eventually_const_lt b1).and ((lt_mem_nhds b1 : ∀ᶠ c in nhds 1, c₁ < c).and (lt_mem_nhds cM1))).exists_lt
  refine ⟨c, c1, ?_⟩
  rintro p _ Y T J _ v D ζ r K N U s₀ z KN fk H rfl ξ ⟨O₁, e₁, n1, u1, k1, l1⟩ ξ' ⟨O₂, e₂, n2, u2, k2, l2⟩
  have pp : p.Prime := Fact.out
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (z 1).1
  choose na cv r0 sm₀ ie using H
  have b0 : 0 < c₁ := by linarith
  have cp : c ^ p ≤ 1 := pow_le_one₀ (by linarith) c1.le
  have mo : ∀ j {O : Subgroup Y.Q} {e : O →* Multiplicative ℤ_[p]} {ξ ρ ρ'}, ρ ≤ ρ' → IsLeadApproximation T (v j) D ζ e ξ ρ → IsLeadApproximation T (v j) D ζ e ξ ρ' := fun j _ _ _ _ _ h l => ⟨l.1, l.2.mono fun m a y k => (a y k).trans_le h⟩
  have zr : ∀ j {O : Subgroup Y.Q} {e : O →* Multiplicative ℤ_[p]} {ξ ρ}, v j ξ < ρ → IsLeadApproximation T (v j) D ζ e ξ ρ → IsLeadApproximation T (v j) D ζ e 0 ρ := fun j _ _ _ _ h l => ⟨l.1, l.2.mono fun m a y k => by
    simpa using et_alt (na j) (a y k) h⟩
  have cr : ∀ j {a b : ℝ}, a ≤ b → a * r j ≤ b * r j := fun j _ _ h => mul_le_mul_of_nonneg_right h (r0 j).le
  have cr1 : ∀ j, c₁ * r j ≤ r j := fun j => (cr j b1.le).trans_eq (one_mul _)
  have cr0 : ∀ j, 0 < c₁ * r j := fun j => mul_pos b0 (r0 j)
  by_cases big : ∀ j, v j ξ < c₁ * r j
  · refine ⟨0, ⟨O₁, e₁, n1, u1, ⟨KN.trans n1, k1.2.1, fun d m => k1.2.2 d (KN m)⟩, fun j => ⟨by simpa using (r0 j).le, mo j (cr j c3.le) (zr j (big j) (mo j (cr j b2) (l1 j).2))⟩⟩, fun j => ?_⟩
    refine (pow_prime_sub_pow_mul_le_of_near (na j) (a := 0) (b := ξ') pp.ne_zero b0.le c2.le cp (l1 j).1 (l2 j).1 (by simpa using (big j).le) (by simpa using (cr0 j).le) ?_).2
    rw [zero_pow pp.ne_zero, zero_pow (Nat.sub_pos_of_lt pp.one_lt).ne', zero_mul, sub_zero, map_zero]
    exact pow_nonneg ((cr0 j).le.trans (cr j c3.le)) _
  obtain ⟨j₀, big⟩ := not_forall.1 big
  have ls : ∀ O : OpenSubgroup Y.Q, O.toSubgroup ≤ U → ∀ j, ∃ s, IsSmoothWithCoordinate (v j) D (fx _ T.af O) s := fun O h j => ((lu p Y T (v j) D ζ U _ (na j) (cv j) z (sm₀ j)).2.2.1 O h).1
  obtain ⟨O, e, e', n, u, k, k', l⟩ : ∃ (O : OpenSubgroup Y.Q) (e e' : O.toSubgroup →* Multiplicative ℤ_[p]), N ≤ O ∧ O.toSubgroup ≤ U ∧ (∀ d : O.toSubgroup, d.1 ∈ N → e d = 1) ∧ (∀ d : O.toSubgroup, d.1 ∈ N → e' d = 1) ∧
      ∀ j, IsLeadApproximation T (v j) D ζ e ξ (c₁ * r j) ∧ IsLeadApproximation T (v j) D ζ e' ξ' (c₁ * r j) :=
    ⟨O₁ ⊓ O₂, e₁.comp (inclusion inf_le_left), e₂.comp (inclusion inf_le_right), le_inf n1 n2, le_trans inf_le_left u1, fun d m => k1.2.2 _ m, fun d m => k2.2.2 _ m, fun j =>
      ⟨(leadApproximation_restrict_subgroup (na j) (cv j) z lu _ (ls _ u1 j).choose_spec (mo j (cr j b2) (l1 j).2) (cr0 j)).2, (leadApproximation_restrict_subgroup (na j) (cv j) z lu _ (ls _ u2 j).choose_spec (mo j (cr j b2) (l2 j).2) (cr0 j)).2⟩⟩
  choose sO hO using ls O u
  obtain ⟨i, hi⟩ := (eventually_all.2 fun j => dv p Y T (v j) D ζ O _ (na j) (cv j) z (hO j) e e' (r j) (101 / 100 * r j) (fun ρ h =>
    ⟨zr j ((l1 j).1.trans_lt h) (mo j ((cr1 j).trans h.le) (l j).1), zr j ((l2 j).1.trans_lt h) (mo j ((cr1 j).trans h.le) (l j).2)⟩) (r0 j) (by linarith [r0 j])).exists
  obtain ⟨A, A1, A2⟩ := g2_op (l j₀).1.1 i
  obtain ⟨B, B1, B2⟩ := g2_op (l j₀).2.1 i
  obtain ⟨V, lV, mV⟩ : ∃ (V : OpenSubgroup Y.Q) (h : V.toSubgroup ≤ O.toSubgroup), ∀ d : O.toSubgroup, d.1 ∈ V.toSubgroup ↔ (p : ℤ_[p]) ^ i ∣ (e d).toAdd ∧ (p : ℤ_[p]) ^ i ∣ (e' d).toAdd :=
    ⟨⟨(A ⊓ B).map (Subgroup.subtype _), O.isOpen.isOpenMap_subtype_val _ (A1.inter B1)⟩, map_subtype_le _, fun d => (mem_map_iff_mem Subtype.val_injective).trans (and_congr (A2 d) (B2 d))⟩
  replace hi := fun j s => hi j V s fun d => ⟨fun m => ⟨⟨d, lV m⟩, rfl, (mV _).1 m⟩, fun ⟨o, a, b⟩ => a ▸ (mV o).2 b⟩
  have NV : N ≤ V.toSubgroup := fun a m => (mV ⟨a, n m⟩).2 (by simp [k ⟨a, n m⟩ m, k' ⟨a, n m⟩ m])
  have r1 := fun j => leadApproximation_restrict_subgroup (na j) (cv j) z lu lV (hO j) (l j).1 (cr0 j)
  have r2 := fun j => (leadApproximation_restrict_subgroup (na j) (cv j) z lu lV (hO j) (l j).2 (cr0 j)).2
  obtain ⟨f, fc, q⟩ := g2_div (r1 j₀).2.1 i fun d => ((mV (inclusion lV d)).1 d.2).1
  obtain ⟨f', fc', q'⟩ := g2_div (r2 j₀).1 i fun d => ((mV (inclusion lV d)).1 d.2).2
  have kl : ∀ (e : V.toSubgroup →* Multiplicative ℤ_[p]) d, (e ^ p ^ i) d = 1 → e d = 1 := fun e d o =>
    (mul_eq_zero.1 ((toAdd_pow_prime_pow_apply e i d).symm.trans o)).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 pp.ne_zero))
  have t1 : ∀ d : V.toSubgroup, d.1 ∈ N → f d = 1 := fun d m => kl f d (q ▸ k _ m)
  have t2 : ∀ d : V.toSubgroup, d.1 ∈ N → f' d = 1 := fun d m => kl f' d (q' ▸ k' _ m)
  rw [← q] at r1
  rw [← q'] at r2
  choose s sm using ls V (lV.trans u)
  have rf : ∀ j y, Km T ζ f 1 y → v j (p ^ i * (p * D y / y) - ξ) < c₁ * r j := fun j y k => by
    convert (r1 j).1 _ _ y (sm j) (by rw [pow_add, pow_one, mul_assoc]; exact (absoluteValue_prime_mul_lt_four_fifths (cv j) Y.odd z1 (r0 j) (hi j _ (sm j))).trans_le (cr j b3)) (isKummerRoot_pow_prime_pow z k i) using 3
    ring
  obtain ⟨d₀, hd⟩ : ∃ d, ¬ (p : ℤ_[p]) ^ 1 ∣ (f d).toAdd := not_forall.1 fun a => big (by
    simpa using rf j₀ 1 ⟨one_ne_zero, fun d => by rw [map_one, (g2_c1 (z 1).1 _).2 (a d), one_smul]⟩)
  rw [pow_one, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, IsLocalRing.notMem_maximalIdeal] at hd
  obtain ⟨w, hw⟩ := hd.exists_left_inv
  obtain ⟨d, hd⟩ : ∃ d, (p : ℤ_[p]) ^ 1 ∣ (f d).toAdd - (1 : ℕ) := ⟨d₀ ^ w.appr 1, by
    rw [map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_one, ← hw, ← sub_mul]
    exact (dvd_sub_comm.1 (g2_as w 1)).mul_right _⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : T.KK ≃ₐ[fx (Qb p) T.af V] T.KK, ∀ a, σ a = T.af d a := ⟨AlgEquiv.ofRingEquiv (f := T.af d) fun a => (tower_mem_fixedField_iff T _ _).1 a.2 _ d.2, fun _ => rfl⟩
  obtain ⟨C, C1, C2⟩ := g2_op fc 1
  obtain ⟨W, lW, mW⟩ : ∃ (W : OpenSubgroup Y.Q) (h : W.toSubgroup ≤ V.toSubgroup), ∀ d : V.toSubgroup, d.1 ∈ W.toSubgroup ↔ (p : ℤ_[p]) ^ 1 ∣ (f d).toAdd :=
    ⟨⟨C.map (Subgroup.subtype _), V.isOpen.isOpenMap_subtype_val _ C1⟩, map_subtype_le _, fun d => (mem_map_iff_mem Subtype.val_injective).trans (C2 d)⟩
  have NW : N ≤ W.toSubgroup := fun a m => (mW ⟨a, NV m⟩).2 (by simp [t1 ⟨a, NV m⟩ m])
  have W3 : IsOpen (W.toSubgroup.subgroupOf V.toSubgroup : Set V.toSubgroup) := W.isOpen.preimage continuous_subtype_val
  have : CompactSpace V.toSubgroup := isCompact_iff_compactSpace.1 V.isClosed.isCompact
  have := Subgroup.quotient_finite_of_isOpen _ W3
  have := (W.toSubgroup.subgroupOf V.toSubgroup).finiteIndex_of_finite_quotient
  obtain ⟨t, tc, tN, rfl⟩ := fk V (lV.trans u) _ f' V.isOpen W3 (fun a m => NW (KN m)) ⟨KN.trans NV, fc', fun d m => t2 d (KN m)⟩
  have kc : Continuous (t.comp ((inclusion lW).codRestrict _ fun d => d.2)) := tc.comp ((continuous_subtype_val.subtype_mk _).subtype_mk _)
  choose s' sm' using ls W (lW.trans (lV.trans u))
  obtain ⟨M, hM⟩ := (eventually_all.2 fun j => ((tendsto_add_atTop_nat i).eventually (r2 j).2).and (eventually_pow_mul_lt (g2_v1 (cv j) (z 1).1) (p ^ (i + 1) * D (s' j)) (cr0 j))).exists
  obtain ⟨g, kg⟩ := ((lu p Y T _ D ζ W _ (na j₀) (cv j₀) z (sm' j₀)).2.2.2 _ M kc).1
  obtain ⟨y₀, k₀⟩ := ((lu p Y T _ D ζ V _ (na j₀) (cv j₀) z (sm j₀)).2.2.2 _ 1 fc).1
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have key : ∀ j, v j (p ^ (M + (i + 1)) * D g / g) ≤ r j ∧ v j ((p ^ (M + (i + 1)) * D g / g) ^ p - ξ ^ (p - 1) * ξ') ≤ (c * r j) ^ p := fun j => by
    obtain ⟨d', i', m'⟩ := ie j d (u (lV d.2))
    have dV : d' ∈ V.toSubgroup := by simpa using mul_mem d.2 (inv_mem (NV m'))
    obtain ⟨η, G, y, x, sp, ky⟩ := exists_radicial_step_of_inertia_acts (na j) (cv j) z (sm j) k₀ hd (d' := ⟨d', dV⟩) (by
      have := t1 (⟨d', dV⟩⁻¹ * d) m'
      rwa [map_mul, map_inv, inv_mul_eq_one] at this) i' σ hσ
    obtain ⟨a, ka, gy, ha⟩ := exists_kummerRoot_transfer_norm z lW ky mW t kg hσ sp.2.2.2.2.2.2
    have e1 := rf j y ky
    have e2 := (hM j).1 a (isKummerRoot_pow_prime_pow z ka i)
    rw [add_comm, pow_add, mul_div_assoc, mul_assoc, ← Nat.cast_pow p M, ← g2_dp D ka.1] at e2
    have P0 : 0 < v j (p ^ i) := (v j).pos (pow_ne_zero _ (Nat.cast_ne_zero.2 pp.ne_zero))
    have dw : ∀ b, v j (p ^ i * b) ≤ r j → v j b ≤ r j / v j (p ^ i) := fun b h => by rwa [le_div_iff₀' P0, ← map_mul]
    have h := mp p _ (v j) D _ Y.odd (na j) (cv j) rfl _ η G y x σ (r j / v j (p ^ i)) sp (by
      have := pow_le_pow_left₀ (by positivity) (hi j G sp.2.2.2.1) 20
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      refine (le_of_eq (by rw [map_mul]; ring)).trans (this.trans ?_)
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left (le_trans (by norm_num) (show (2 : ℝ) ≤ p by exact_mod_cast pp.two_le)) (by positivity)) _ gy _ ha
      (dw _ (absoluteValue_le_of_sub_le (na j) (e2.le.trans (cr1 j)) (l2 j).1)) (dw _ (absoluteValue_le_of_sub_le (na j) (e1.le.trans (cr1 j)) (l1 j).1))
    refine pow_prime_sub_pow_mul_le_of_near (na j) pp.ne_zero b0.le c2.le cp (l1 j).1 (l2 j).1 e1.le e2.le (le_trans ?_ ((pp.odd_of_ne_two Y.odd).pow_le_pow.2 (cr j c4.le)))
    rw [← mul_div_assoc cM, div_pow (cM * _), le_div_iff₀' (by positivity), ← map_pow, ← map_mul, mul_div_assoc, g2_dp D kg.1, mul_sub, ← mul_pow, ← pow_sub_one_mul pp.ne_zero ((p : T.KK) ^ i), mul_mul_mul_comm, ← mul_pow] at h
    convert h using 4
    push_cast
    ring
  refine ⟨_, ⟨W, _ ^ p ^ (i + 1), NW, lW.trans (lV.trans u), ⟨KN.trans NW, kc.pow _, fun a m => ?_⟩, fun j => ⟨(key j).1, mo j (cr j c3.le)
    (((lu p Y T _ D ζ W _ (na j) (cv j) z (sm' j)).2.2.2 _ _ (kc.pow _)).2 _ g (isKummerRoot_pow_prime_pow z kg (i + 1)) (by rw [pow_add, mul_assoc]; exact (hM j).2))⟩⟩, fun j => (key j).2⟩
  rw [MonoidHom.pow_apply, MonoidHom.comp_apply, tN _ m, one_pow]
end ProPGrothendieck.CurveTowers.T.K
