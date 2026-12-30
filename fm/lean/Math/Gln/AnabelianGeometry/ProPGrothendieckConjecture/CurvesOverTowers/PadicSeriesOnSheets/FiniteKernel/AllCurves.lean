import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Part01
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.Reduction.Places
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.Finiteness.Part02

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves Metric Polynomial
open scoped Pointwise
theorem ncard_torsion_ker_cyclotomic_eq_pow_totient {q n r c : ℕ} {M : Type} [AddCommGroup M] (o : Module.End ℤ M) (hq : q.Prime) (nd : ¬ q ∣ n) (n1 : 1 < n) (hc : ∀ d, d ∣ n → {x : M | q • x = 0 ∧ (o ^ d) x = x}.ncard = q ^ (r * d + c)) :
    {x : M | q • x = 0 ∧ aeval o (cyclotomic n ℤ) x = 0}.ncard = q ^ (r * n.totient) := by
  have := Fact.mk hq
  have n0 : 0 < n := one_pos.trans n1
  have key d (hd : d ∣ n) : Nat.card (f3_K o q (cyclotomic d ℤ)) = q ^ (r * d.totient + if d = 1 then c else 0) := by
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      have d0 : 0 < d := Nat.pos_of_dvd_of_pos hd n0
      have e := prod_cyclotomic_eq_X_pow_sub_one d0 ℤ
      have h1 := card_kernel_prod_of_separable_reduction o d.divisors (cyclotomic · ℤ) (e ▸ f3_sep fun h => nd (h.trans hd))
      have h2 : Nat.card (f3_K o q (X ^ d - 1)) = q ^ (r * d + c) := by
        rw [← hc d hd]; exact Nat.card_congr (CompatibilityTheory.Equiv.setCongr (Set.ext fun x => (f3_m o).trans (by simp [sub_eq_zero])))
      have h3 : r * d + c = ∑ i ∈ d.divisors, (r * i.totient + if i = 1 then c else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Nat.sum_totient]; simp [d0.ne']
      rw [e, h2, h3, ← Finset.prod_pow_eq_pow_sum, ← Nat.insert_self_properDivisors d0.ne', Finset.prod_insert Nat.self_notMem_properDivisors, Finset.prod_insert Nat.self_notMem_properDivisors,
        Finset.prod_congr rfl fun i hi => ih i (Nat.mem_properDivisors.1 hi).2 ((Nat.mem_properDivisors.1 hi).1.trans hd)] at h1
      exact (Nat.eq_of_mul_eq_mul_right (Finset.prod_pos fun _ _ => pow_pos hq.pos _) h1).symm
  exact (key n dvd_rfl).trans (by simp [n1.ne'])
def uuS : Prop := ForallCharactersAndVertexData fun p _ _ A U q _ χ _ _ v => ∀ r (ξ : AddChar RatModInt₂ (Qb p)) i h, IsResidueReductionMap p r → Function.Injective ξ → IsPrimaryTorsionCharacter U q h → (∃! c, IsReducedClassOfCharacter U (v i) r ξ h c) ∧ ∀ c, IsReducedClassOfCharacter U (v i) r ξ h c → (∀ h' c', IsPrimaryTorsionCharacter U q h' → IsReducedClassOfCharacter U (v i) r ξ h' c' → IsReducedClassOfCharacter U (v i) r ξ (h + h') (c + c')) ∧
  ∀ g j τ, IsInertiaFixingCharacter A χ g → (v i).ShiftsReductionBy g j → InducesDivisorClassMap (fun x => (x.1, x.2 + 1)) τ → IsReducedClassOfCharacter U (v i) r ξ (cj RatModInt₂ g h) ((τ ^ j) c)
theorem sheetPlaces_property_holds : uuS := by
  intro p _ X hp A U q n χ o k v hq nd hm le ke _ _ vx r ξ i f rd _ hf
  obtain ⟨H, h⟩ := s2_mk hp hm le ke (vx i).1 rd
  obtain ⟨π, hπ⟩ := h.rq
  have ei {f : X.Au → RatModInt₂} {w} (e : ∀ s ∈ U.J, s w = X.c (ξ (f s)) * w) (s : X.Au) j : ∃ a ≠ 0, s w = X.c a * w := ⟨_, (ξ.val_isUnit _).ne_zero, e s j⟩
  refine ⟨existsUnique_of_exists_of_unique ?_ ?_, ?_⟩
  · obtain ⟨K, u, z⟩ := hf.1.2.2 {0} rfl
    have z' s (j : s ∈ K) : ξ (f s) = 1 := by rw [show f s = 0 from z s j, ξ.map_zero_eq_one]
    obtain ⟨w, w0, e⟩ := l1_rad hp h.vx.1 (le.1.1.trans h.vx.2.1) (fun s a g c => by rw [hf.1.1 s a g c, ξ.map_add_eq_mul]) u z'
    obtain ⟨d, hd⟩ := h.exists_isSheetOrderFunction_of_fixed w0 (ei e) u fun s j => by rw [e s (u.1 j), z' s j, map_one, one_mul]
    exact ⟨_, w, _, w0, e, (h.dv hπ (ei e)).2 ⟨d, hd, rfl⟩, rfl⟩
  · rintro _ _ ⟨w, E, w0, e, d, rfl⟩ ⟨w', E', w1, e', d', rfl⟩
    obtain ⟨a, ha, rfl⟩ := (h.dv hπ (ei e)).1 d
    obtain ⟨c, hc, rfl⟩ := (h.dv hπ (ei e')).1 d'
    have j s (j : s ∈ U.J) : s (w / w') = w / w' := by rw [map_div₀, e s j, e' s j, mul_div_mul_left _ _ ((_root_.map_ne_zero _).2 (ξ.val_isUnit _).ne_zero)]
    exact QuotientAddGroup.eq_iff_sub_mem.2 (h.pr (div_ne_zero w0 w1) j ((h.dv hπ fun s k => ⟨1, one_ne_zero, by simpa using j s k⟩).2
      ⟨a - c, fun W => by rw [map_div₀, ha W, hc W, Finsupp.sub_apply, zpow_sub₀ (h.v0 _ _)], (map_sub (Finsupp.mapDomain.addMonoidHom π) a c).symm⟩))
  · rintro _ ⟨w, E, w0, e, d, rfl⟩
    constructor
    · rintro f' _ - ⟨w', E', w1, e', d', rfl⟩
      obtain ⟨a, ha, rfl⟩ := (h.dv hπ (ei e)).1 d
      obtain ⟨c, hc, rfl⟩ := (h.dv hπ (ei e')).1 d'
      have j s (j : s ∈ U.J) : s (w * w') = X.c (ξ ((f + f') s)) * (w * w') := by rw [map_mul, e s j, e' s j, Pi.add_apply, ξ.map_add_eq_mul, map_mul, mul_mul_mul_comm]
      exact ⟨_, _, mul_ne_zero w0 w1, j, (h.dv hπ (ei j)).2 ⟨a + c, fun W => by rw [map_mul, ha W, hc W, Finsupp.add_apply, zpow_add₀ (h.v0 _ _)], Finsupp.mapDomain_add.symm⟩, rfl⟩
    · rintro g j τ ig ⟨gp, ac⟩ mv
      obtain ⟨m, W, l, x, rfl, a, c⟩ := d
      have P {Y} : g • Y ∈ (v i).P ↔ Y ∈ (v i).P := by nth_rw 1 [← gp]; exact Set.smul_mem_smul_set_iff
      have ni s (u : s ∈ U.J) : g * s * g⁻¹ ∈ U.J := (h.nu ig).1 (by simpa [mul_assoc])
      refine ⟨g w, _, (_root_.map_ne_zero _).2 w0, fun s u => ?_, ⟨m, fun t => g • W t, l, fun t => a3_p 1 (by simp) j (x t), rfl, fun t => ⟨P.2 (a t).1, ?_, ?_, fun t' s u z => (a t).2.2.2 t' _ ((h.nu ig).2 u) (by simp [mul_smul, show s • g • W t = _ from z])⟩, fun Y y => ?_⟩, ?_⟩
      · obtain ⟨N, z⟩ := hf.2
        have := congrArg g (e _ ((h.nu ig).2 u))
        rw [map_mul, ← c_res_eq_apply_c, inertia_fixes_root_of_unity_of_not_dvd ig.2.1 (n := q ^ N) (fun d => nd (((Nat.prime_dvd_prime_iff_eq Fact.out hq).1 ((Fact.out : p.Prime).dvd_of_dvd_pow d)) ▸ dvd_mul_left _ _)) (by rw [← ξ.map_nsmul_eq_pow, show _ • f _ = 0 from congrFun z _, ξ.map_zero_eq_one])] at this
        simpa [cj] using this
      · rw [(s2_eq rd (h.yn (P.2 (a t).1)).1 (h.yn (a t).1).1).2 (ac _ (a t).1).1, h.ad (h.yn (a t).1).2.1 (ac _ (a t).1).2]; simp [a3_p, (a t).2.1]
      · have u1 := h.up (fun s => (h.nu ig).2) (a t).1 (P.2 (a t).1)
        have u2 := (apply_mem_smul_valuationSubring_iff (s := g)).2 (h.up (g := g⁻¹) ni (P.2 (a t).1) (by simpa using (a t).1))
        have := (valuation_smul_eq_one_iff (s := g)).2 (h.oe.1 (a t).2.2.1)
        have n0 : (g • W t).valuation (g ((v i).t - X.c (X.ev (W t) (v i).t))) ≠ 0 := by simpa [-map_sub] using sub_const_ne_zero_of_transcendental₂ h.vx.1 _
        rw [inv_smul_smul, map_div₀, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, ← ValuationSubring.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 n0)] at u2
        rw [← ValuationSubring.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 (h.v0 _ _))] at u1
        rw [map_div₀, map_div₀, map_zpow₀, map_zpow₀, le_antisymm u1 u2] at this
        exact eq_of_div_eq_one this
      · obtain ⟨Y, rfl⟩ := MulAction.surjective g Y
        exact (c Y (P.1 y)).imp valuation_smul_eq_one_iff.2 fun ⟨t, s, u, z⟩ => ⟨t, _, ni s u, by simp [mul_smul, z]⟩
      · simp only [QuotientAddGroup.mk_sum, map_sum]
        exact Finset.sum_congr rfl fun t _ => by rw [← mul_one (l t), ← smul_eq_mul, ← Finsupp.smul_single, ← Finsupp.smul_single, QuotientAddGroup.mk_zsmul, QuotientAddGroup.mk_zsmul, map_zsmul, classMap_reduction_aux mv]
end ProPGrothendieck.CurvesOverTowers
