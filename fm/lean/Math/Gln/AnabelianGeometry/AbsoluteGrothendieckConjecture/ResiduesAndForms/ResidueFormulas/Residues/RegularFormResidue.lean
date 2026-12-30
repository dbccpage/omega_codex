import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.UniformiserDerivativeDlog

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.P.Res

open AbsoluteGrothendieck.ResiduesAndForms.C.Res

section FunField

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem aeval_mem_place (V : Place k F) {g : F} (hg : g ∈ V.1) (q : k[X]) : aeval g q ∈ V.1 := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (V.2.1 _) (pow_mem hg _)

def constantsToValuationRing (V : Place k F) : k →+* V.1 :=
  (algebraMap k F).codRestrict V.1 V.2.1

theorem exists_ne_zero_valuation_aeval_lt_one (V : Place k F) {g : F} (hg : g ∈ V.1) :
    ∃ R : k[X], R ≠ 0 ∧ V.1.valuation (aeval g R) < 1 := by
  let _ : Algebra k V.1 := (constantsToValuationRing V).toAlgebra
  let ι : V.1 →ₐ[k] F := { V.1.subtype with commutes' := fun _ => rfl }
  have hι : ∀ a : V.1, ι a = (a : F) := fun _ => rfl
  let res : V.1 →ₐ[k] IsLocalRing.ResidueField V.1 :=
    IsScalarTower.toAlgHom k V.1 (IsLocalRing.ResidueField V.1)
  have hres : ∀ a : V.1, res a = IsLocalRing.residue V.1 a := fun _ => rfl
  have hres0 : ∀ a : V.1, res a = 0 ↔ V.1.valuation (a : F) < 1 := by
    intro a
    rw [hres, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  have hbase : ∀ (b : RatFunc k) (hb : algebraMap (RatFunc k) F b ∈ V.1),
      IsIntegral k (res ⟨_, hb⟩) := by
    intro b hb
    by_cases hI : LiesOverInfty V
    · obtain ⟨c, hc⟩ := value_base_infty V hI b ((places_mem_iff_infty hI b).1 hb)
      have : res ⟨_, hb⟩ = res (algebraMap k V.1 c) := by
        rw [← sub_eq_zero, ← map_sub, hres0]
        exact hc
      rw [this, AlgHom.commutes]
      exact isIntegral_algebraMap
    · obtain ⟨p, hp, hirr, hpV⟩ := places_exists_lt V hI
      have hxV : algebraMap (RatFunc k) F RatFunc.X ∈ V.1 := by
        have := places_val_le_one V hI X
        rw [RatFunc.algebraMap_X] at this
        exact (V.1.valuation_le_one_iff _).1 this
      set a : V.1 := ⟨_, hxV⟩ with ha
      have hpoly : ∀ (A : k[X]) (hA : algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) A) ∈ V.1),
          res ⟨_, hA⟩ = aeval (res a) A := by
        intro A hA
        rw [aeval_algHom_apply]
        congr 1
        apply Subtype.ext
        have h1 := aeval_algHom_apply ι a A
        show _ = ι (aeval a A)
        rw [← h1, hι]
        show algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) A) =
          aeval (algebraMap (RatFunc k) F RatFunc.X) A
        rw [places_phi_iota, aeval_def]
      have hmemA : ∀ A : k[X], algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) A) ∈ V.1 :=
        fun A => (V.1.valuation_le_one_iff _).1 (places_val_le_one V hI A)
      have hxint : IsIntegral k (res a) := by
        refine ⟨p, hp, ?_⟩
        rw [← aeval_def, ← hpoly p (hmemA p), hres0]
        exact hpV
      have hint : ∀ A : k[X], IsIntegral k (aeval (res a) A) := by
        intro A
        have hle := Algebra.adjoin_le (R := k)
          (S := integralClosure k (IsLocalRing.ResidueField V.1))
          (Set.singleton_subset_iff.2 hxint)
        exact hle (aeval_mem_adjoin_singleton k (res a))
      have hd : ¬ p ∣ b.denom := (places_mem_iff_liesOver hp hirr hpV b).1 hb
      have hdv : res ⟨_, hmemA b.denom⟩ ≠ 0 := by
        rw [Ne, hres0]
        exact fun h => hd ((places_lt_iff_dvd V hirr hpV hI _).1 h)
      have hmul : res ⟨_, hb⟩ * res ⟨_, hmemA b.denom⟩ = res ⟨_, hmemA b.num⟩ := by
        rw [← map_mul]
        congr 1
        exact Subtype.ext (dlog_phi_mul_denom b)
      have heq : res ⟨_, hb⟩ = res ⟨_, hmemA b.num⟩ * (res ⟨_, hmemA b.denom⟩)⁻¹ := by
        rw [← hmul, mul_inv_cancel_right₀ hdv]
      rw [heq, hpoly _ (hmemA b.num), hpoly _ (hmemA b.denom)]
      exact (hint _).mul (hint _).inv
  obtain ⟨P, hPm, hPg⟩ := Algebra.IsIntegral.isIntegral (R := RatFunc k) g
  set n := P.natDegree with hn
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (Finset.range (n + 1))
    (fun i => V.1.valuation (algebraMap (RatFunc k) F (P.coeff i)))
    ⟨n, Finset.self_mem_range_succ n⟩
  have hvn : V.1.valuation (algebraMap (RatFunc k) F (P.coeff n)) = 1 := by
    rw [hn, hPm.coeff_natDegree, map_one, map_one]
  have hj1 : 1 ≤ V.1.valuation (algebraMap (RatFunc k) F (P.coeff j)) :=
    hvn ▸ hjmax n (Finset.self_mem_range_succ n)
  have hvj0 : 0 < V.1.valuation (algebraMap (RatFunc k) F (P.coeff j)) :=
    lt_of_lt_of_le zero_lt_one hj1
  have haj : P.coeff j ≠ 0 := by
    intro h; rw [h, map_zero, map_zero] at hvj0; exact lt_irrefl _ hvj0
  have hbV : ∀ i, algebraMap (RatFunc k) F (P.coeff i / P.coeff j) ∈ V.1 := by
    intro i
    by_cases hi : i ∈ Finset.range (n + 1)
    · apply (V.1.valuation_le_one_iff _).mp
      rw [map_div₀, map_div₀, div_le_one₀ hvj0]
      exact hjmax i hi
    · rw [Finset.mem_range] at hi
      rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_div, map_zero]
      exact zero_mem _
  have hsum0 : ∑ i ∈ Finset.range (n + 1),
      algebraMap (RatFunc k) F (P.coeff i / P.coeff j) * g ^ i = 0 := by
    have h1 : ∑ i ∈ Finset.range (n + 1), algebraMap (RatFunc k) F (P.coeff i) * g ^ i = 0 := by
      rw [← hPg, eval₂_eq_sum_range]
    simp only [map_div₀, div_mul_eq_mul_div, ← Finset.sum_div, h1, zero_div]
  let K := integralClosure k (IsLocalRing.ResidueField V.1)
  let β : ℕ → K := fun i => ⟨res ⟨_, hbV i⟩, hbase _ (hbV i)⟩
  let Q : K[X] := ∑ i ∈ Finset.range (n + 1), monomial i (β i)
  have hβj : ((β j : K) : IsLocalRing.ResidueField V.1) = 1 := by
    show res ⟨_, hbV j⟩ = 1
    rw [← map_one res]
    congr 1
    apply Subtype.ext
    show algebraMap (RatFunc k) F (P.coeff j / P.coeff j) = 1
    rw [div_self haj, map_one]
  have hQj : Q.coeff j = β j := by
    simp only [Q, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_ite_eq', if_pos hj]
  have hQ0 : Q ≠ 0 := by
    intro h
    have h2 : ((Q.coeff j : K) : IsLocalRing.ResidueField V.1) = 1 := by rw [hQj, hβj]
    rw [h, coeff_zero] at h2
    exact zero_ne_one h2
  have hQ : aeval (res ⟨g, hg⟩) Q = 0 := by
    have hO : (∑ i ∈ Finset.range (n + 1), (⟨_, hbV i⟩ : V.1) * ⟨g, hg⟩ ^ i) = 0 := by
      apply Subtype.ext
      simpa using hsum0
    simp only [Q, map_sum, aeval_monomial]
    rw [← map_zero res, ← hO, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow]
    rfl
  have halg : IsAlgebraic K (res ⟨g, hg⟩) := ⟨Q, hQ0, hQ⟩
  obtain ⟨R, hR0, hR⟩ := halg.restrictScalars_of_isIntegral k
  refine ⟨R, hR0, ?_⟩
  have h2 : res (aeval (⟨g, hg⟩ : V.1) R) = 0 := by rw [← aeval_algHom_apply]; exact hR
  rw [hres0] at h2
  have h3 : V.1.valuation (ι (aeval (⟨g, hg⟩ : V.1) R)) < 1 := h2
  rw [← aeval_algHom_apply] at h3
  exact h3

theorem exists_valuation_aeval_lt_one_derivative_eq_one (V : Place k F) {g : F} (hg : g ∈ V.1) :
    ∃ R : k[X], V.1.valuation (aeval g R) < 1 ∧ V.1.valuation (aeval g (derivative R)) = 1 := by
  have hex : ∃ n : ℕ, ∃ R : k[X], R ≠ 0 ∧ R.natDegree = n ∧ V.1.valuation (aeval g R) < 1 := by
    obtain ⟨R, hR0, hR⟩ := exists_ne_zero_valuation_aeval_lt_one V hg
    exact ⟨_, R, hR0, rfl, hR⟩
  obtain ⟨R, hR0, hRn, hR⟩ := Nat.find_spec hex
  refine ⟨R, hR, le_antisymm ((V.1.valuation_le_one_iff _).2 (aeval_mem_place V hg _)) ?_⟩
  by_contra hlt
  have hlt' : V.1.valuation (aeval g (derivative R)) < 1 := not_le.1 hlt
  have hd0 : R.natDegree ≠ 0 := by
    intro h0
    have hc : R.coeff 0 ≠ 0 := by
      intro hc; apply hR0; rw [eq_C_of_natDegree_eq_zero h0, hc, map_zero]
    rw [eq_C_of_natDegree_eq_zero h0, aeval_C, places_val_const V hc] at hR
    exact lt_irrefl _ hR
  have hD0 : derivative R ≠ 0 := fun h => hd0 (derivative_eq_zero.1 h)
  have hdeg := natDegree_derivative_lt hd0
  exact Nat.find_min hex (by rw [← hRn]; exact hdeg) ⟨_, hD0, rfl, hlt'⟩

theorem exists_pow_mul_dx_div_dx_mem (V : Place k F) {t : F} (ht : IsUnif V t) (hdt : dx k F t ≠ 0) :
    ∃ M : ℕ, ∀ z ∈ V.1, t ^ M * (dx k F z / dx k F t) ∈ V.1 := by
  obtain ⟨s, hs0, hs⟩ := dlog_exists_mul_dx_mem V
  obtain ⟨M, hM⟩ := cutex_arch V t (s * dx k F t) ht.2.1 (mul_ne_zero hs0 hdt)
  refine ⟨M, fun z hz => ?_⟩
  have hvsd : V.1.valuation (s * dx k F t) ≠ 0 := by simpa using mul_ne_zero hs0 hdt
  have e : t ^ M * (dx k F z / dx k F t) = (s * dx k F z) * (t ^ M / (s * dx k F t)) := by
    field_simp
  rw [e]
  refine mul_mem (hs z hz) ?_
  rw [← V.1.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 hvsd)]
  exact hM

theorem aeval_add_taylor_second_order_place (V : Place k F) {a y : F} (ha : a ∈ V.1) (hy : y ∈ V.1) (R : k[X]) :
    ∃ c ∈ V.1, aeval (a + y) R = aeval a R + aeval a (derivative R) * y + c * y ^ 2 := by
  let _ : Algebra k V.1 := (constantsToValuationRing V).toAlgebra
  let ι : V.1 →ₐ[k] F := { V.1.subtype with commutes' := fun _ => rfl }
  obtain ⟨c, hc⟩ := binomExpansion (R.map (algebraMap k V.1)) ⟨a, ha⟩ ⟨y, hy⟩
  refine ⟨c, c.2, ?_⟩
  rw [derivative_map, eval_map_algebraMap, eval_map_algebraMap, eval_map_algebraMap] at hc
  have h2 := congrArg ι hc
  simp only [map_add, map_mul, map_pow, ← aeval_algHom_apply] at h2
  exact h2

theorem exists_newton_approximate_root (V : Place k F) {t : F} (ht : IsUnif V t) {R : k[X]} {w : F} (hw : w ∈ V.1)
    (hR : V.1.valuation (aeval w R) < 1) (hR' : V.1.valuation (aeval w (derivative R)) = 1) :
    ∀ n : ℕ, ∃ a ∈ V.1, V.1.valuation (a - w) < 1 ∧
      V.1.valuation (aeval a (derivative R)) = 1 ∧
        V.1.valuation (aeval a R) ≤ V.1.valuation t ^ (n + 1) := by
  intro n
  induction n with
  | zero => exact ⟨w, hw, by simp, hR', by simpa using ht.2.2 _ hR⟩
  | succ n ih =>
    obtain ⟨a, ha, haw, ha', haR⟩ := ih
    have hd0 : aeval a (derivative R) ≠ 0 := by
      intro h; rw [h, map_zero] at ha'; exact zero_ne_one ha'
    set y := -aeval a R / aeval a (derivative R) with hy
    have hvy : V.1.valuation y = V.1.valuation (aeval a R) := by
      rw [hy, map_div₀, Valuation.map_neg, ha', div_one]
    have htn : V.1.valuation t ^ (n + 1) < 1 :=
      pow_lt_one₀ zero_le ht.2.1 (Nat.succ_ne_zero n)
    have hy1 : V.1.valuation y < 1 := by rw [hvy]; exact lt_of_le_of_lt haR htn
    have hyV : y ∈ V.1 := (V.1.valuation_le_one_iff _).1 hy1.le
    obtain ⟨c, hc, hcR⟩ := aeval_add_taylor_second_order_place V ha hyV R
    obtain ⟨c', hc', hcR'⟩ := aeval_add_taylor_second_order_place V ha hyV (derivative R)
    have hlin : aeval a (derivative R) * y = -aeval a R := by
      rw [hy]; field_simp
    refine ⟨a + y, add_mem ha hyV, ?_, ?_, ?_⟩
    · have : a + y - w = (a - w) + y := by ring
      rw [this]
      exact Valuation.map_add_lt _ haw hy1
    · have hsmall : V.1.valuation (aeval a (derivative (derivative R)) * y + c' * y ^ 2) <
          V.1.valuation (aeval a (derivative R)) := by
        rw [ha']
        refine Valuation.map_add_lt _ ?_ ?_
        · rw [map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2
            (aeval_mem_place V ha _))) hy1
        · rw [map_mul, map_pow]
          refine lt_of_le_of_lt (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 hc')) ?_
          exact pow_lt_one₀ zero_le hy1 two_ne_zero
      rw [hcR', add_assoc, Valuation.map_add_eq_of_lt_left _ hsmall, ha']
    · rw [hcR, add_assoc, hlin, add_neg_cancel_left, map_mul, map_pow]
      calc V.1.valuation c * V.1.valuation y ^ 2 ≤ V.1.valuation y ^ 2 :=
            mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 hc)
        _ ≤ (V.1.valuation t ^ (n + 1)) ^ 2 := by rw [hvy]; exact pow_le_pow_left₀ zero_le haR 2
        _ = V.1.valuation t ^ (2 * n + 2) := by rw [← pow_mul]; ring_nf
        _ ≤ V.1.valuation t ^ (n + 1 + 1) :=
            pow_le_pow_right_of_le_one' ht.2.1.le (by omega)

theorem exists_representative_dx_div_dx_mem (V : Place k F) {t : F} (ht : IsUnif V t) (hdt : dx k F t ≠ 0) {w : F}
    (hw : w ∈ V.1) : ∃ c ∈ V.1, V.1.valuation (w - c) < 1 ∧ dx k F c / dx k F t ∈ V.1 := by
  obtain ⟨R, hR, hR'⟩ := exists_valuation_aeval_lt_one_derivative_eq_one V hw
  obtain ⟨M, hM⟩ := exists_pow_mul_dx_div_dx_mem V ht hdt
  obtain ⟨a, ha, haw, ha', haR⟩ := exists_newton_approximate_root V ht hw hR hR' M
  refine ⟨a, ha, by rw [Valuation.map_sub_swap]; exact haw, ?_⟩
  have ht0 : t ≠ 0 := ht.1
  have hvt : V.1.valuation t ≠ 0 := by simpa using ht0
  have htV : t ∈ V.1 := (V.1.valuation_le_one_iff _).1 ht.2.1.le
  set u := aeval a R / t ^ (M + 1) with hu
  have huV : u ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff, hu, map_div₀, map_pow,
      div_le_one₀ (pow_pos (zero_lt_iff.2 hvt) _)]
    exact haR
  have hRa : aeval a R = t ^ (M + 1) * u := by
    rw [hu]; field_simp
  have hd0 : aeval a (derivative R) ≠ 0 := by
    intro h; rw [h, map_zero] at ha'; exact zero_ne_one ha'
  have key : dx k F a / dx k F t =
      (dx k F (aeval a R) / dx k F t) * (aeval a (derivative R))⁻¹ := by
    rw [Derivation.map_aeval, smul_eq_mul]
    field_simp
  have key2 : dx k F (aeval a R) / dx k F t =
      ((M + 1 : ℕ) : F) * t ^ M * u + t * (t ^ M * (dx k F u / dx k F t)) := by
    rw [hRa, Derivation.leibniz, Derivation.leibniz_pow, Nat.add_sub_cancel]
    simp only [smul_eq_mul, nsmul_eq_mul]
    field_simp
    ring
  rw [key, key2]
  refine mul_mem (add_mem (mul_mem (mul_mem (natCast_mem _ _) (pow_mem htV _)) huV)
    (mul_mem htV (hM u huV))) ?_
  rw [← V.1.valuation_le_one_iff, map_inv₀, ha', inv_one]

theorem exists_mul_dx_eq_dx_add_pow_mul (V : Place k F) {t : F} (ht : IsUnif V t) (hdt : dx k F t ≠ 0) :
    ∀ (N : ℕ) (h : F), h ∈ V.1 → ∃ G w : F, w ∈ V.1 ∧
      h * dx k F t = dx k F G + t ^ N * w * dx k F t := by
  intro N
  induction N with
  | zero => intro h hh; exact ⟨0, h, hh, by simp⟩
  | succ N ih =>
    intro h hh
    obtain ⟨G, w, hw, hG⟩ := ih h hh
    obtain ⟨c, hc, hwc, hdc⟩ := exists_representative_dx_div_dx_mem V ht hdt hw
    have ht0 : t ≠ 0 := ht.1
    have hvt : V.1.valuation t ≠ 0 := by simpa using ht0
    have hw' : (w - c) / t ∈ V.1 := by
      rw [← V.1.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 hvt)]
      exact ht.2.2 _ hwc
    have hN : ((N : k) + 1) ≠ 0 := Nat.cast_add_one_ne_zero N
    have hN' : algebraMap k F ((N : k) + 1) ≠ 0 := (_root_.map_ne_zero _).2 hN
    rw [map_add, map_one, map_natCast] at hN'
    refine ⟨G + algebraMap k F (1 / ((N : k) + 1)) * (c * t ^ (N + 1)),
      (w - c) / t - algebraMap k F (1 / ((N : k) + 1)) * (dx k F c / dx k F t),
      sub_mem hw' (mul_mem (V.2.1 _) hdc), ?_⟩
    rw [hG]
    simp only [map_add, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]
    simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, map_div₀,
      map_one, map_add, map_natCast]
    field_simp
    push_cast
    ring

theorem resF_mul_dx_eq_zero_of_isUnif (V : Place k F) {t h : F} (ht : IsUnif V t) (hdx : dx k F t ≠ 0)
    (hh : h ∈ V.1) : placeResidue V (h * dx k F t) = 0 := by
  have hx0 : algebraMap (RatFunc k) F RatFunc.X ≠ 0 := (_root_.map_ne_zero _).2 RatFunc.X_ne_zero
  have hx2 : V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (by simpa using hx0)
  have hvd : V.1.valuation (dx k F t) ≠ 0 := by simpa using hdx
  obtain ⟨N₁, hN₁⟩ := cutex_arch V t (dx k F t)⁻¹ ht.2.1 (inv_ne_zero hdx)
  obtain ⟨N₂, hN₂⟩ := cutex_arch V t ((algebraMap (RatFunc k) F RatFunc.X ^ 2)⁻¹ * (dx k F t)⁻¹)
    ht.2.1 (mul_ne_zero (inv_ne_zero (pow_ne_zero 2 hx0)) (inv_ne_zero hdx))
  obtain ⟨G, w, hw, hG⟩ := exists_mul_dx_eq_dx_add_pow_mul V ht hdx (N₁ + N₂) h hh
  have hwv : V.1.valuation w ≤ 1 := (V.1.valuation_le_one_iff _).2 hw
  have htN₁ : V.1.valuation t ^ (N₁ + N₂) ≤ (V.1.valuation (dx k F t))⁻¹ := by
    have := le_trans (pow_le_pow_right_of_le_one' ht.2.1.le (Nat.le_add_right N₁ N₂)) hN₁
    rwa [map_inv₀] at this
  have htN₂ : V.1.valuation t ^ (N₁ + N₂) ≤
      (V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) ^ 2)⁻¹ *
        (V.1.valuation (dx k F t))⁻¹ := by
    have := le_trans (pow_le_pow_right_of_le_one' ht.2.1.le (Nat.le_add_left N₂ N₁)) hN₂
    rwa [map_mul, map_inv₀, map_inv₀, map_pow] at this
  rw [hG, resF_add_eq, resF_dx_eq_zero, zero_add]
  apply dlog_resF_eq_zero_of_mem
  · rw [← V.1.valuation_le_one_iff, map_mul, map_mul, map_pow]
    calc V.1.valuation t ^ (N₁ + N₂) * V.1.valuation w * V.1.valuation (dx k F t)
        ≤ (V.1.valuation (dx k F t))⁻¹ * 1 * V.1.valuation (dx k F t) :=
          mul_le_mul' (mul_le_mul' htN₁ hwv) le_rfl
      _ = 1 := by rw [mul_one, inv_mul_cancel₀ hvd]
  · rw [← V.1.valuation_le_one_iff, map_mul, map_mul, map_mul]
    simp only [map_pow]
    calc V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) ^ 2 *
          (V.1.valuation t ^ (N₁ + N₂) * V.1.valuation w * V.1.valuation (dx k F t))
        ≤ V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) ^ 2 *
          ((V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) ^ 2)⁻¹ *
            (V.1.valuation (dx k F t))⁻¹ * 1 * V.1.valuation (dx k F t)) :=
          mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' htN₂ hwv) le_rfl)
      _ = 1 := by
          rw [mul_one, mul_assoc, inv_mul_cancel₀ hvd, mul_one, mul_inv_cancel₀ hx2]

theorem placeResidue_eq_zero_of_isRegularAt (V : Place k F) {f : F} (h : IsRegularAt V f) :
    placeResidue V f = 0 := by
  obtain ⟨t, ht, hdx, hf⟩ := h
  have e : f = f / dx k F t * dx k F t := by field_simp
  rw [e]
  exact resF_mul_dx_eq_zero_of_isUnif V ht hdx hf

end FunField

end AbsoluteGrothendieck.ResiduesAndForms.P.Res
