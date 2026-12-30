import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part11

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G PowerSeries
open scoped Pointwise
def initialCoeffSubring {E : Type} [Field E] (W : ValuationSubring E) (N : ℕ) : Subring (PowerSeries E) where
  carrier := {f | ∀ n < N, coeff n f ∈ W}
  mul_mem' := fun {f g} a b n l => by
    rw [coeff_mul]
    refine sum_mem fun i m => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 m
    exact mul_mem (a _ (by omega)) (b _ (by omega))
  one_mem' := fun n _ => by
    rw [coeff_one]; split_ifs
    exacts [one_mem _, zero_mem _]
  add_mem' := fun {f g} a b n l => by rw [map_add]; exact add_mem (a n l) (b n l)
  zero_mem' := fun n _ => by rw [map_zero]; exact zero_mem _
  neg_mem' := fun {f} a n l => by rw [map_neg]; exact neg_mem (a n l)
theorem p4_C {E : Type} [Field E] {W : ValuationSubring E} (N : ℕ) {a : E} (h : a ∈ W) : C a ∈ initialCoeffSubring W N := fun n _ => by
  rw [coeff_C]; split_ifs
  exacts [h, zero_mem _]
theorem mem_initialCoeffSubring_of_X_pow_dvd {E : Type} [Field E] (W : ValuationSubring E) {N : ℕ} {f : PowerSeries E} (h : PowerSeries.X ^ N ∣ f) : f ∈ initialCoeffSubring W N := fun n l => by
  rw [X_pow_dvd_iff.1 h n l]; exact zero_mem _
section
variable {p : ℕ} (X : CharPTower p)
theorem p4_k {W : ValuationSubring X.E} (h : IsPlaceTrivialOnConstants X.k W) (N : ℕ) (f : PowerSeries X.k) : map (algebraMap X.k X.E) f ∈ initialCoeffSubring W N := fun n _ => by
  rw [coeff_map]; exact h.2 _ (isAlgebraic_algebraMap _)
theorem place_smul_of_place₂ {W : ValuationSubring X.E} (h : IsPlaceTrivialOnConstants X.k W) (γ : X.F) : IsPlaceTrivialOnConstants X.k (γ • W) := by
  refine ⟨fun e => h.1 (top_unique fun a _ => ?_), fun a m => ?_⟩
  · rw [← ValuationSubring.smul_mem_pointwise_smul_iff (g := γ), e]; trivial
  · rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    exact h.2 _ (m.algHom (MulSemiringAction.toAlgHom X.k X.E γ⁻¹))
def p4_g (γ : X.F) : PowerSeries X.E →+* PowerSeries X.E := map (MulSemiringAction.toRingHom X.F X.E γ)
theorem p4_co (γ : X.F) (f : PowerSeries X.E) (n : ℕ) : coeff n (p4_g X γ f) = γ • coeff n f := by
  rw [p4_g, coeff_map]; rfl
theorem powerSeriesAction_map_algebraMap (γ : X.F) (f : PowerSeries X.k) : p4_g X γ (map (algebraMap X.k X.E) f) = map (algebraMap X.k X.E) f := by
  ext n; rw [p4_co, coeff_map, smul_algebraMap]
theorem powerSeriesAction_C₂ (γ : X.F) (a : X.E) : p4_g X γ (C a) = C (γ • a) := by rw [p4_g, map_C]; rfl
theorem p4_gm (γ : X.F) {W : ValuationSubring X.E} {N : ℕ} {f : PowerSeries X.E} (h : f ∈ initialCoeffSubring W N) : p4_g X γ f ∈ initialCoeffSubring (γ • W) N := fun n l => by
  rw [p4_co]; exact ValuationSubring.smul_mem_pointwise_smul_iff.2 (h n l)
theorem p4_e {W : ValuationSubring X.E} {s : X.E} (h : X.IsParameterAtPlace W s) (ev : ∀ a ∈ W, ∃ c, X.HasValueAtPlace₈ W a c) {u : PowerSeries X.E} (u1 : constantCoeff u = 1)
    (r : ∀ n, coeff n (u * PowerSeries.mk fun i => s⁻¹ ^ i) ∈ W) : ∃ e : (PowerSeries X.k)ˣ, ∀ N, u + map (algebraMap X.k X.E) (PowerSeries.X * e.1) * C s⁻¹ ∈ initialCoeffSubring W N := by
  set w := u * PowerSeries.mk fun i => s⁻¹ ^ i with hw
  have : ∀ n, ∃ c, X.HasValueAtPlace₈ W (coeff n w) c ∧ (n = 0 → c = 1) := fun n => by
    rcases n with _ | n
    · refine ⟨1, ?_, fun _ => rfl⟩
      simp [CharPTower.HasValueAtPlace₈, hw, u1]
    · obtain ⟨c, e⟩ := ev _ (r (n + 1)); exact ⟨c, e, by simp⟩
  choose c c1 c2 using this
  have un : IsUnit (PowerSeries.mk c) := by rw [isUnit_iff_constantCoeff]; simp [c2 0 rfl]
  have ge : (PowerSeries.mk fun i => s⁻¹ ^ i) * (1 - PowerSeries.X * C s⁻¹) = 1 := by
    rw [mul_sub, mul_one, ← mul_assoc]
    ext n
    rcases n with _ | n
    · simp
    · rw [map_sub, coeff_mul_C, coeff_succ_mul_X, coeff_mk, coeff_mk, coeff_one, pow_succ]; simp
  have e : u + map (algebraMap X.k X.E) (PowerSeries.X * PowerSeries.mk c) * C s⁻¹ = w - PowerSeries.X * ((w - map (algebraMap X.k X.E) (PowerSeries.mk c)) * C s⁻¹) := by
    rw [map_mul, map_X]
    have : u = w * (1 - PowerSeries.X * C s⁻¹) := by rw [hw, mul_assoc, ge, mul_one]
    linear_combination this
  refine ⟨un.unit, fun N => ?_⟩
  rw [IsUnit.unit_spec, e]
  refine sub_mem (fun n _ => r n) (mul_mem (by simpa using p4_k X h.1 N PowerSeries.X) fun n _ => ?_)
  rw [coeff_mul_C, map_sub, coeff_map, coeff_mk, ← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀]
  exact mul_inv_le_one_of_le₀ (h.2.2.2 _ (c1 n)) zero_le
end
theorem p4_of (p1 : P1) : P4 := by
  intro p X V hp ok W s u χ U N φ c pa tu _ ix hU po
  obtain ⟨a1, a2, -⟩ := p1 p X V hp ok
  have fr := ok.2.2.2.2.2.2.2.1
  have : U.FiniteIndex := ⟨ix⟩
  have : Fintype (V.toSubgroup ⧸ U) := Fintype.ofFinite _
  obtain ⟨e, he⟩ := p4_e X pa (a1 W pa.1).2.1 tu.1 fun n => (tu.2.2 W n pa.1).1 ⟨1, one_mem _, (one_smul _ _).symm⟩
  set A := PowerSeries.map (algebraMap X.k X.E) with hA
  have gu : ∀ γ : V.toSubgroup, p4_g X γ.1 u = A (χ γ) * u := fun γ => by ext n; rw [p4_co, tu.2.1]
  have iv : ∀ γ, χ γ⁻¹ * χ γ = 1 := fun γ => by rw [← map_mul, inv_mul_cancel, map_one]
  have cg : ∀ a b : V.toSubgroup, a⁻¹ * b ∈ U → PowerSeries.X ^ N ∣ A (χ a⁻¹) - A (χ b⁻¹) := fun a b m => by
    have := map_dvd A ((hU _ m).mul_right (χ b⁻¹))
    rwa [map_pow, hA, map_X, ← hA, sub_mul, ← map_mul, mul_inv_cancel_right, one_mul, map_sub] at this
  set B := u + A (PowerSeries.X * e.1) * ∑ q : V.toSubgroup ⧸ U, A (χ q.out⁻¹) * C (q.out.1 • φ) with hB
  have out : ∀ (W' : ValuationSubring X.E) (h : V.toSubgroup), IsPlaceTrivialOnConstants X.k W' → (∀ γ : V.toSubgroup, h⁻¹ * γ ∈ U → W' ≠ γ.1 • W) → h.1 • φ ∈ W' := fun W' h pl n => by
    rw [← ValuationSubring.mem_inv_pointwise_smul_iff]
    refine (po.1 _ (place_smul_of_place₂ X pl _)).2 ?_
    rintro _ ⟨δ, m, rfl⟩ q
    refine n (h * δ) (by rwa [inv_mul_cancel_left]) ?_
    rw [inv_smul_eq_iff] at q
    rw [q, Subgroup.coe_mul, mul_smul]; rfl
  have rg : ∀ W', IsPlaceTrivialOnConstants X.k W' → B ∈ initialCoeffSubring W' N := fun W' pl => by
    by_cases o : ∃ γ ∈ V.toSubgroup, W' = γ • W
    · obtain ⟨γ, m, rfl⟩ := o
      lift γ to V.toSubgroup using m
      have h1 := mul_mem (p4_k X pl N (χ γ⁻¹)) (p4_gm X γ.1 (he N))
      rw [map_add, map_mul, gu, powerSeriesAction_map_algebraMap, powerSeriesAction_C₂, smul_inv'', pa.2.1 _ trivial, mul_add, ← mul_assoc, ← hA, ← map_mul, iv, map_one, one_mul] at h1
      set q : V.toSubgroup ⧸ U := QuotientGroup.mk γ with hq
      have mq : q.out⁻¹ * γ ∈ U := QuotientGroup.eq.1 q.out_eq
      have h2 : q.out.1 • φ - s⁻¹ ∈ γ.1 • W := by
        have := (po.1 _ (place_smul_of_place₂ X pa.1 (q.out⁻¹ * γ).1)).1 ⟨_, ⟨_, mq, rfl⟩, rfl⟩
        rw [Subgroup.coe_mul, mul_smul, Subgroup.coe_inv, ValuationSubring.mem_inv_pointwise_smul_iff, smul_sub, smul_inv'', pa.2.1 _ trivial] at this
        exact this
      classical
      have h3 : ∑ r ∈ Finset.univ.erase q, A (χ r.out⁻¹) * C (r.out.1 • φ) ∈ initialCoeffSubring (γ.1 • W) N := sum_mem fun r m => mul_mem (p4_k X pl N _) (p4_C N (out _ _ pl fun δ d t => by
        have := fr W (γ.1⁻¹ * δ.1) pa.1 (by rw [mul_smul, ← t, inv_smul_smul])
        rw [inv_mul_eq_one, Subtype.coe_inj] at this
        subst this
        exact Finset.ne_of_mem_erase m (r.out_eq.symm.trans (QuotientGroup.eq.2 d))))
      have h4 := add_mem h1 (mul_mem (p4_k X pl N (PowerSeries.X * e.1)) (add_mem (add_mem h3 (mul_mem (p4_k X pl N (χ q.out⁻¹)) (p4_C N h2))) (mem_initialCoeffSubring_of_X_pow_dvd _ ((cg _ _ mq).mul_right (C s⁻¹)))))
      rw [hB, ← Finset.sum_erase_add _ _ (Finset.mem_univ q)]
      convert h4 using 1
      rw [map_sub, ← hA]; ring
    · push Not at o
      exact add_mem (fun n _ => (tu.2.2 W' n pl).2 o) (mul_mem (p4_k X pl N _) (sum_mem fun r _ => mul_mem (p4_k X pl N _) (p4_C N (out _ _ pl fun δ _ => o _ δ.2))))
  have : ∀ n, ∃ b, (n < N → coeff n B = algebraMap X.k X.E b) ∧ (n = 0 → b = 1) := fun n => by
    rcases n with _ | n
    · refine ⟨1, fun _ => ?_, fun _ => rfl⟩
      simp [hB, hA, tu.1]
    · by_cases l : n + 1 < N
      · obtain ⟨b, h⟩ := a2 _ fun W' pl => rg W' pl _ l
        exact ⟨b, fun _ => h, by simp⟩
      · exact ⟨0, fun h => (l h).elim, by simp⟩
  choose b b1 b2 using this
  have un : IsUnit (PowerSeries.mk b) := by rw [isUnit_iff_constantCoeff]; simp [b2 0 rfl]
  have d1 : PowerSeries.X ^ N ∣ B - A (PowerSeries.mk b) := X_pow_dvd_iff.2 fun n l => by rw [map_sub, b1 n l, hA, coeff_map, coeff_mk, sub_self]
  refine ⟨un.unit, e, fun γ => ?_⟩
  have d2 : PowerSeries.X ^ N ∣ p4_g X γ.1 B - A (PowerSeries.mk b) := X_pow_dvd_iff.2 fun n l => by
    rw [map_sub, p4_co, b1 n l, hA, coeff_map, coeff_mk, smul_algebraMap, sub_self]
  have mu : ∀ q : V.toSubgroup ⧸ U, (γ • q).out⁻¹ * γ * q.out ∈ U := fun q => by
    rw [mul_assoc]; exact QuotientGroup.eq.1 ((γ • q).out_eq.trans (MulAction.Quotient.mk_smul_out U γ q).symm)
  have mv : ∀ q : V.toSubgroup ⧸ U, γ.1 • q.out.1 • φ = (γ • q).out.1 • φ + algebraMap X.k X.E (c ((γ • q).out⁻¹ * γ * q.out).1) := fun q => by
    rw [← smul_algebraMap (γ • q).out.1, ← smul_add, ← po.2 ((γ • q).out⁻¹ * γ * q.out).1 ⟨_, mu q, rfl⟩, smul_smul, smul_smul]
    simp [mul_assoc]
  have d3 : PowerSeries.X ^ N ∣ ∑ q : V.toSubgroup ⧸ U, (A (χ γ) * A (χ (γ • q).out⁻¹) - A (χ q.out⁻¹)) * C ((γ • q).out.1 • φ) := Finset.dvd_sum fun q _ => by
    refine Dvd.dvd.mul_right ?_ _
    have := cg (γ⁻¹ * (γ • q).out) q.out (by simpa using mu q)
    rwa [mul_inv_rev, inv_inv, map_mul, map_mul, mul_comm] at this
  have re : ∑ q : V.toSubgroup ⧸ U, A (χ q.out⁻¹) * C (q.out.1 • φ) = ∑ q : V.toSubgroup ⧸ U, A (χ (γ • q).out⁻¹) * C ((γ • q).out.1 • φ) :=
    (Equiv.sum_comp (MulAction.toPerm γ) fun q : V.toSubgroup ⧸ U => A (χ q.out⁻¹) * C (q.out.1 • φ)).symm
  have gB : p4_g X γ.1 B = A (χ γ) * B + A (PowerSeries.X * e.1) * (A (∑ q : V.toSubgroup ⧸ U, c ((γ • q).out⁻¹ * γ * q.out).1 • χ q.out⁻¹) -
      ∑ q : V.toSubgroup ⧸ U, (A (χ γ) * A (χ (γ • q).out⁻¹) - A (χ q.out⁻¹)) * C ((γ • q).out.1 • φ)) := by
    rw [hB, map_add, map_mul, gu, map_sum, hA, powerSeriesAction_map_algebraMap, ← hA, re, mul_add, add_assoc, mul_left_comm, ← mul_add, map_sum, Finset.mul_sum _ _ (A (χ γ)), ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, hA, powerSeriesAction_map_algebraMap, powerSeriesAction_C₂, mv, smul_eq_C_mul, map_mul, map_C, map_add]
    ring
  have d4 := dvd_add (dvd_sub (d1.mul_left (A (χ γ))) d2) ((d3.mul_left (A (PowerSeries.X * e.1))).neg_right)
  rw [finsum_eq_sum_of_fintype, IsUnit.unit_spec, X_pow_dvd_iff]
  intro n l
  apply (algebraMap X.k X.E).injective
  rw [map_zero, ← coeff_map, ← X_pow_dvd_iff.1 d4 n l, gB, ← hA, map_sub A, map_mul A, map_mul A _ (∑ _, _), map_sub A, map_one]
  congr 1
  ring
end ProPGrothendieck.CurveTowers.S
