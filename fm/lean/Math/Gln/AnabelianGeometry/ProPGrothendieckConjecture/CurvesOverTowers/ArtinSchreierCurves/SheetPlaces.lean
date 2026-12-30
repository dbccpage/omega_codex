import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.ArtinSchreierCurves.ReducedDivisors

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.N
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves Metric Polynomial
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {κ : ArtinSchreierExponent₂ p} {X : ClosedCurveField p} {A U : CurveWithCusps X} {v : SheetVertexData X} {N : ℕ} {χ : X.Au → ZMod N} {r : Qb p → PrimeFieldAlgClosure p} {a b : Qb p} {W : X.ValuationRings} {s : X.Au} {w : X.Ω} {x : ArtinSchreierPoint₂ κ}
variable {H : Subgroup X.Au} (h : VertexSubgroupDataOfExponent κ A U v χ r H)
include h
namespace VertexSubgroupDataOfExponent
theorem v0 (W : X.ValuationRings) (a : Qb p) : W.valuation (v.t - X.c a) ≠ 0 := by simpa using sub_const_ne_zero_of_transcendental₂ h.vx.1 _
theorem oe {n : ℤ} {a} : W.valuation w = W.valuation (v.t - X.c a) ^ n ↔ W.valuation (w / (v.t - X.c a) ^ n) = 1 := by rw [map_div₀, map_zpow₀, div_eq_one_iff_eq (zpow_ne_zero _ (h.v0 W a))]
theorem sheetPlace_valuation_eq_pow_smul (ei : ∀ s ∈ U.J, ∃ a ≠ 0, s w = X.c a * w) (k : W ∈ v.P) (j : s ∈ U.J) {n : ℤ} (e : W.valuation w = W.valuation (v.t - X.c (X.ev W v.t)) ^ n) : (s • W).valuation w = (s • W).valuation (v.t - X.c (X.ev (s • W) v.t)) ^ n := by
  obtain ⟨a, a0, q⟩ := ei s j
  have := (valuation_smul_eq_one_iff (s := s)).2 (h.oe.1 e)
  rw [map_div₀ s, map_zpow₀, map_sub, q, (mem_Fx_insert_Cs_iff.1 (h.lh (h.uh j))).1, (mem_Fx_insert_Cs_iff.1 (h.lh (h.uh j))).2, mul_div_assoc, map_mul, valuation_c_eq_one (Pl_smul_valuationSubring k.1.1 s) a0, one_mul] at this
  rw [(h.mv (h.uh j) k).2]; exact h.oe.2 this
theorem rq : ∃ π : sheetPlaceOrbits U v → ArtinSchreierPoint₂ κ, ∀ W : v.P, vR (κ := κ) v r W (π ⟦W⟧) := by
  choose π e using fun c : sheetPlaceOrbits U v => (h.yn c.out.2).2.2
  refine ⟨π, fun W => ⟨W.2, ?_⟩⟩
  obtain ⟨s, j, q⟩ := s4_q.1 (Quotient.out_eq (⟦W⟧ : sheetPlaceOrbits U v))
  rw [(e _).2, ← q, SheetVertexData.S, SheetVertexData.S, (h.mv (h.uh j) W.2).2, ← ev_smul_apply_of_fixes_c W.2.1.1 (mem_Fx_insert_Cs_iff.1 (h.lh (h.uh j))).2 (h.vx.2.2.2.1 _ W.2).2.1, h.yj j]
theorem dv {π : sheetPlaceOrbits U v → ArtinSchreierPoint₂ κ} (hπ : ∀ W : v.P, vR (κ := κ) v r W (π ⟦W⟧)) (ei : ∀ s ∈ U.J, ∃ a ≠ 0, s w = X.c a * w) {E} : IsDivisorReductionOfExponent U v r w E ↔ ∃ o, IsSheetOrderFunction U v w o ∧ E = o.mapDomain π := by
  classical
  constructor
  · rintro ⟨k, W, n, x, rfl, a, c⟩
    refine ⟨∑ i, Finsupp.single ⟦⟨W i, (a i).1⟩⟧ (n i), fun Y => ?_, by
      rw [Finsupp.mapDomain_finsetSum]; exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.mapDomain_single, ← show x i = π _ from Subtype.ext ((a i).2.1.trans (hπ ⟨_, (a i).1⟩).2.symm)]⟩
    rw [Finsupp.finsetSum_apply]
    by_cases q : ∃ i, ∃ s ∈ U.J, s • W i = Y
    · obtain ⟨i, s, j, e⟩ := q
      rw [(s4_q (b := ⟨W i, (a i).1⟩)).2 ⟨s, j, e⟩, Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun i' _ ne => Finsupp.single_eq_of_ne fun z => (s4_q.1 z).elim fun g u => ne ((a i').2.2.2 i g u.1 u.2), Finsupp.single_eq_same, ← e]
      exact h.sheetPlace_valuation_eq_pow_smul ei (a i).1 j (a i).2.2.1
    · rw [Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne fun z => q ⟨i, s4_q.1 z⟩, zpow_zero, (c Y Y.2).resolve_right q]
  · rintro ⟨o, a, rfl⟩
    let e := o.support.equivFin.symm
    refine ⟨_, fun i => (e i).1.out, fun i => o (e i), fun i => π (e i), (Finset.sum_coe_sort _ _).symm.trans (e.sum_comp _).symm, fun i => ⟨Subtype.prop _, by simpa using (hπ (e i).1.out).2, by simpa using a (e i).1.out,
      fun j s g q => e.injective (Subtype.ext (by simpa using (s4_q.2 ⟨s, g, q⟩).symm))⟩, fun Y y => (em (o (⟦⟨Y, y⟩⟧) = 0)).imp (fun z => by simpa [z] using a ⟨Y, y⟩) fun z => ⟨e.symm ⟨_, Finsupp.mem_support_iff.2 z⟩, (s4_q (a := ⟨Y, y⟩)).1 (by simp)⟩⟩
theorem sheetPlace_exists_isSheetOrderFunction (w0 : w ≠ 0) (ei : ∀ s ∈ U.J, ∃ a ≠ 0, s w = X.c a * w) {K} (o : U.IsCoveringGroup K) (fx : ∀ s ∈ K, s w = w) : ∃ o, IsSheetOrderFunction U v w o := by
  choose n e using fun c : sheetPlaceOrbits U v => exists_valuation_eq_valuation_sub_zpow h.hp h.vx.1 (o.1.trans (h.uh.trans h.lh)) o.2.1 c.out.2.1 (fun s g q => o.2.2 _ c.out.2.1.1 (h.le.2 ▸ (h.vx.2.2.2.1 _ c.out.2).1) s (h.un c.out.2 s g q) q) fx w0
  obtain ⟨F, l, f, c⟩ := exists_finite_orbit_representatives_places h.hp h.vx.1 (show Set.Finite _ from ((ev_holds₂ p X h.hp).2 _ h.vx.1).2.2 w w0) (A := {W ∈ v.P | W.valuation w ≠ 1}) (fun W k => ⟨k.1.1.1, k.1.1.2.1, fun q => k.2 (q W ⟨k.1.1.1, k.1.1.2.1, rfl⟩)⟩) v.y v.y
  refine ⟨.ofSupportFinite n (((f.preimage Subtype.val_injective.injOn).image (Quotient.mk _)).subset fun z m => ?_), fun W => ?_⟩
  · obtain ⟨Y, y, s, g, q, d, -⟩ := c z.out ⟨z.out.2, fun u => m ((zpow_eq_one_iff_right₀ zero_le (valuation_sub_placeValue_lt_one z.out.2.1.1 z.out.2.1.2.1).ne).1 ((e z).symm.trans u))⟩
    refine ⟨⟨Y, (l y).1⟩, y, (s4_q.2 ⟨s, by_contra fun u => ?_, q⟩).symm.trans z.out_eq⟩
    obtain ⟨i, i0, t⟩ := h.tr (h.sh.2.2.2.2 s g Y (l y).1 (q ▸ z.out.2)) u
    have := t Y (l y).1
    rw [← ev_smul_apply_of_fixes_c (l y).1.1.1 (mem_Fx_insert_Cs_iff.1 g).2 (h.vx.2.2.2.1 _ (l y).1).2.1, d] at this
    exact i0 (left_eq_add.1 this)
  · obtain ⟨s, j, q⟩ := s4_q.1 (Quotient.out_eq (⟦W⟧ : sheetPlaceOrbits U v)).symm
    rw [← q]; exact h.sheetPlace_valuation_eq_pow_smul ei (Subtype.prop _) j (e _)
theorem nu {g} (i : IsInertiaFixingCharacter A χ g) : g⁻¹ * s * g ∈ U.J ↔ s ∈ U.J := by rw [h.ke, h.ke, show χ (g⁻¹ * s * g) = χ s from congrFun i.2.2 s]; exact and_congr_left' ((normalizes_inv i.1).1 s)
theorem up {g} (i : ∀ s ∈ U.J, g⁻¹ * s * g ∈ U.J) (k : W ∈ v.P) (k' : g • W ∈ v.P) : g (v.t - X.c (X.ev W v.t)) / (v.t - X.c (X.ev (g • W) v.t)) ∈ g • W := by
  rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
  refine div_le_one_of_le₀ (valuation_le_valuation_sub_ev h.hp h.vx.1 (h.uh.trans h.lh) (l1_cs U).2 k'.1 (h.un k') (fun s j => g.symm_apply_eq.1 ?_) (valuation_smul_apply_lt_one_iff.2 (valuation_sub_placeValue_lt_one k.1.1 k.1.2.1))) zero_le
  exact (map_sub (g⁻¹ * s * g) _ _).trans (by simp only [mem_Fx_insert_Cs_iff.1 (h.lh (h.uh (i s j)))])
end VertexSubgroupDataOfExponent
omit h
def ForallArtinSchreierVertexData (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (_ _ : CurveWithCusps X) (_ n : ℕ), (X.Au → ZMod (n * p)) → X.Au → ∀ k, (Fin k → SheetVertexData X) → (Fin k → ArtinSchreierExponent₂ p) → Prop) : Prop := ForallCurvesWithCusps fun p _ X A => ∀ U q n χ o k (v : Fin k → SheetVertexData X) (κ : Fin k → ArtinSchreierExponent₂ p), q.Prime → ¬ q ∣ n * p →
  A.IsHomExtendedByZero (pure 0) χ → A.IsCoveringWithSameCusps U → (∀ s, s ∈ U.J ↔ s ∈ A.J ∧ χ s = 0) → o ∈ A.J → χ o = 1 → (∀ i, IsArtinSchreierVertexOfOrder A (κ i).ν (v i) χ ∧ ∀ j, ∀ s ∈ A.J, ∀ W ∈ (v i).P, s • W ∈ (v j).P → i = j) → T p X A U q n χ o k v κ
def uuS : Prop := ForallArtinSchreierVertexData fun p _ _ A U q _ χ _ _ v κ => ∀ r (ξ : AddChar RatModInt₂ (Qb p)) i h, IsResidueReductionMap p r → Function.Injective ξ → IsPrimaryTorsionCharacter U q h → (∃! c : ArtinSchreierClassGroup (κ i), IsReducedArtinSchreierClass U (v i) r ξ h c) ∧ ∀ c : ArtinSchreierClassGroup (κ i), IsReducedArtinSchreierClass U (v i) r ξ h c → (∀ h' c', IsPrimaryTorsionCharacter U q h' → IsReducedArtinSchreierClass U (v i) r ξ h' c' → IsReducedArtinSchreierClass U (v i) r ξ (h + h') (c + c')) ∧
  ∀ g j τ, IsInertiaFixingCharacter A χ g → (v i).ShiftsReductionBy g j → InducesArtinSchreierClassMap (fun x => (x.1, x.2 + 1)) τ → IsReducedArtinSchreierClass U (v i) r ξ (cj RatModInt₂ g h) ((τ ^ j) c)
theorem sheetPlaces_property_holds : uuS := by
  intro p _ X hp A U q n χ o k v κ hq nd hm le ke _ _ vx r ξ i f rd _ hf
  obtain ⟨H, h⟩ := s2_mk hp hm le ke (vx i).1 rd
  obtain ⟨π, hπ⟩ := h.rq
  have ei {f : X.Au → RatModInt₂} {w} (e : ∀ s ∈ U.J, s w = X.c (ξ (f s)) * w) (s : X.Au) j : ∃ a ≠ 0, s w = X.c a * w := ⟨_, (ξ.val_isUnit _).ne_zero, e s j⟩
  refine ⟨existsUnique_of_exists_of_unique ?_ ?_, ?_⟩
  · obtain ⟨K, u, z⟩ := hf.1.2.2 {0} rfl
    have z' s (j : s ∈ K) : ξ (f s) = 1 := by rw [show f s = 0 from z s j, ξ.map_zero_eq_one]
    obtain ⟨w, w0, e⟩ := l1_rad hp h.vx.1 (le.1.1.trans h.vx.2.1) (fun s a g c => by rw [hf.1.1 s a g c, ξ.map_add_eq_mul]) u z'
    obtain ⟨d, hd⟩ := h.sheetPlace_exists_isSheetOrderFunction w0 (ei e) u fun s j => by rw [e s (u.1 j), z' s j, map_one, one_mul]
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
      refine ⟨g w, _, (_root_.map_ne_zero _).2 w0, fun s u => ?_, ⟨m, fun t => g • W t, l, fun t => a3_p j (x t), rfl, fun t => ⟨P.2 (a t).1, ?_, ?_, fun t' s u z => (a t).2.2.2 t' _ ((h.nu ig).2 u) (by simp [mul_smul, show s • g • W t = _ from z])⟩, fun Y y => ?_⟩, ?_⟩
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
        exact Finset.sum_congr rfl fun t _ => by rw [← mul_one (l t), ← smul_eq_mul, ← Finsupp.smul_single, ← Finsupp.smul_single, QuotientAddGroup.mk_zsmul, QuotientAddGroup.mk_zsmul, map_zsmul, (a3_tau mv).1]
end ProPGrothendieck.CurvesOverTowers.N
