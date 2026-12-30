import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CurveFamilies
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.InertiaGenerators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.PlaceConjugacy
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.KodairaSpencer.Places

noncomputable section
namespace ProPGrothendieck.CurveFamilyReduction
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Classical
open ProPGrothendieck.SenTheoryCharts IntermediateField
open scoped Pointwise
theorem exists_valuation_pow_eq_of_isAlgebraic₂ {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (V : ValuationSubring Ω) {a : Ω} (ha : IsAlgebraic L a) (a0 : a ≠ 0) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ c : L, c ≠ 0 ∧ V.valuation a ^ n = V.valuation (algebraMap L Ω c) := by
  obtain ⟨q, q0, hq⟩ := ha
  let t : ℕ → Ω := fun i => algebraMap L Ω (q.coeff i) * a ^ i
  have v0 : V.valuation a ≠ 0 := by simpa using a0
  have key : ∀ i ∈ q.support, ∀ j ∈ q.support, i < j → V.valuation (t i) = V.valuation (t j) → ∃ n : ℕ, n ≠ 0 ∧ ∃ c : L, c ≠ 0 ∧ V.valuation a ^ n = V.valuation (algebraMap L Ω c) := by
    intro i hi j hj l e
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le l.le
    have j0 := Polynomial.mem_support_iff.1 hj
    refine ⟨n, by omega, _, div_ne_zero (Polynomial.mem_support_iff.1 hi) j0, ?_⟩
    simp only [t, map_mul, map_pow, pow_add] at e
    rw [map_div₀, map_div₀, eq_div_iff (by simpa using j0)]
    refine mul_right_cancel₀ (pow_ne_zero i v0) ?_
    rw [e]; ac_rfl
  by_contra h
  obtain ⟨i, hi, hm⟩ := q.support.exists_max_image (fun i => V.valuation (t i)) (Polynomial.support_nonempty.2 q0)
  have t0 : V.valuation (t i) ≠ 0 := by simpa [t, a0] using Polynomial.mem_support_iff.1 hi
  have s : V.valuation (∑ j ∈ q.support.erase i, t j) < V.valuation (t i) := V.valuation.map_sum_lt t0 fun j hj => by
    obtain ⟨n, m⟩ := Finset.mem_erase.1 hj
    exact (hm j m).lt_of_ne fun e => h (n.lt_or_gt.elim (fun l => key j m i hi l e) fun l => key i hi j m l e.symm)
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, ← Finset.add_sum_erase _ _ hi] at hq
  rw [show ∑ j ∈ q.support.erase i, t j = -t i from eq_neg_of_add_eq_zero_right hq, Valuation.map_neg] at s
  exact s.false
theorem decompositionExistence_of_ev : SenTheoryCharts.PlaceValuesAndConjugacy → InertiaGeneratorExists := by
  intro _ p _ Y Z W V hV
  have v := ((W.plc V).1.1 hV).1
  obtain ⟨g, hL⟩ := exists_gn_of_fg_of_ne_bot (L := adjoin (Qb p) W.S) ⟨W.fin.1.toFinset, by simp⟩ W.fin.2.2
  have := isAlgebraic_of_gn hL
  have := isGalois_of_isAlgebraic_ambient (L := adjoin (Qb p) W.S)
  obtain ⟨b, hb⟩ := (pl_iff_exists_place_comap_eq₂ (L := adjoin (Qb p) W.S) V).1 v
  obtain ⟨w, hw⟩ := exists_isUnif_of_gn hL b
  obtain ⟨ε, e1, e2⟩ := exists_compatible_primitiveRoots₂ (Qb p)
  obtain ⟨_, _, _, -⟩ := hL
  obtain ⟨γ, n1, n2⟩ := stab (k := Qb p) W.X.Ω {m | m ≠ 0} ε V b w (fun E _ _ d hd => ne_zero_of_dvd_ne_zero Module.finrank_pos.ne' hd) e1 (fun m n _ h => e2 m n h) hb hw
  have kp := (n1 γ).1 (subset_closure (Subgroup.mem_zpowers γ))
  let s := (algEquivMulEquivFixing W.X _ γ).1
  have sV : s • V = V := smul_valuationSubring_eq_iff₂.2 fun f => (kp f).symm
  have sc : ∀ a, s (W.X.c a) = W.X.c a := fun a => γ.commutes (algebraMap (Qb p) _ a)
  obtain ⟨e, he, κ⟩ := W.unr V hV s (mem_Fx_iff_forall_apply_eq.2 (by
    rintro z (hz | ⟨a, rfl⟩)
    exacts [γ.commutes ⟨z, subset_adjoin _ _ hz⟩, sc a])) sV
  have ev : ∀ f ∈ V, W.X.ev V (γ f) = W.X.ev V f := fun f hf => by have := ev_smul_apply_of_fixes_c v sc hf; rwa [sV] at this
  set u : W.X.Ω := algebraMap _ _ w with hu
  have u0 : u ≠ 0 := by simpa [hu] using hw.1
  have u1 : V.valuation u < 1 := (place_valuation_lt_one_iff_of_comap_eq hb w).1 hw.2.1
  have up : 0 < V.valuation u := zero_lt_iff.2 (by simpa using u0)
  have ex : ∀ a : W.X.Ω, ∃ (n : ℕ) (m : ℤ), a ≠ 0 → n ≠ 0 ∧ V.valuation a ^ (n : ℤ) = V.valuation u ^ m := fun a => by
    by_cases a0 : a = 0
    · exact ⟨0, 0, fun h => absurd a0 h⟩
    obtain ⟨n, n0, c, c0, h⟩ := exists_valuation_pow_eq_of_isAlgebraic₂ V (Algebra.IsAlgebraic.isAlgebraic (R := adjoin (Qb p) W.S) a) a0
    have := ord_spec b hw c0
    rw [← map_zpow₀] at this
    refine ⟨n, ord b c, fun _ => ⟨n0, ?_⟩⟩
    rw [zpow_natCast, h, ← map_zpow₀, hu, ← map_zpow₀]
    exact le_antisymm ((place_valuation_le_iff_of_comap_eq hb _ _).1 this.le) ((place_valuation_le_iff_of_comap_eq hb _ _).1 this.ge)
  choose n m hn using ex
  have uq : ∀ a ≠ 0, ∀ i j : ℤ, V.valuation a ^ i = V.valuation u ^ j → (i : ℚ) * (m a / n a) = j := fun a a0 i j h => by
    have : V.valuation u ^ (m a * i) = V.valuation u ^ (j * n a) := by rw [zpow_mul, zpow_mul, ← (hn a a0).2, ← h, ← zpow_mul, ← zpow_mul, mul_comm]
    have h2 : ((m a * i : ℤ) : ℚ) = (j * n a : ℤ) := congrArg _ (zpow_right_injective₀ up u1.ne this)
    have : (n a : ℚ) ≠ 0 := by exact_mod_cast (hn a a0).1
    push_cast at h2
    field_simp
    linarith
  have ka : ∀ a ≠ 0, γ a / a ∈ V ∧ W.X.ev V (γ a / a) = ε (n a) ^ m a := fun a a0 => by
    obtain ⟨n0, h⟩ := hn a a0
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq u (Nat.pos_of_ne_zero n0)
    have r0 : r ≠ 0 := fun c => u0 (by rw [← hr, c, zero_pow n0])
    obtain ⟨a1, a2⟩ := (mem_and_ev_eq_iff_valuation_sub_c_lt_one v).2 (n2 r (n a) (by rw [← map_pow, hr]))
    obtain ⟨a3, a4⟩ := zpow_mem_and_ev_zpow v a1 (by rw [a2]; exact (e1 _ n0).ne_zero n0) (m a)
    have b1 : V.valuation (a / r ^ m a) = 1 := (pow_eq_one_iff_of_nonneg zero_le n0).1 (by
      rw [map_div₀, div_pow, ← zpow_natCast, h, map_zpow₀, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← map_pow, hr, div_self (zpow_ne_zero _ up.ne')])
    obtain ⟨b2, b3⟩ := (valuation_eq_one_iff_mem_and_ev_ne_zero v).1 b1
    obtain ⟨b4, b5⟩ := div_mem_and_ev_div v ((kp _).1 b2) b2 b3
    have : γ a / a = γ (a / r ^ m a) / (a / r ^ m a) * (γ r / r) ^ m a := by
      have := zpow_ne_zero (m a) r0
      have : γ r ^ m a ≠ 0 := zpow_ne_zero _ (by simpa using r0)
      rw [map_div₀, map_zpow₀, div_zpow]; field_simp
    rw [this]
    exact ⟨mul_mem b4 a3, by rw [place_ev_mul v b4 a3, b5, ev _ b2, div_self b3, one_mul, a4, a2]⟩
  refine ⟨e, fun a => m a / n a, κ, ?_⟩
  rw [he]
  refine ⟨fun a a0 c c0 => ?_, fun a a0 => ?_, ⟨fun f hf => ?_, fun a => ?_⟩, fun a a0 h => ?_, u, u0, γ.commutes w, by simpa using uq u u0 1 1 rfl⟩
  · have := uq _ (mul_ne_zero a0 c0) (n a * n c) (m a * n c + m c * n a) (by
      rw [map_mul, mul_zpow, zpow_mul, (hn a a0).2, mul_comm (n a : ℤ), zpow_mul, (hn c c0).2, zpow_add₀ up.ne', zpow_mul, zpow_mul])
    have h1 : (n a : ℚ) ≠ 0 := by exact_mod_cast (hn a a0).1
    have h2 : (n c : ℚ) ≠ 0 := by exact_mod_cast (hn c c0).1
    push_cast at this
    generalize (m (a * c) : ℚ) / n (a * c) = z at this ⊢
    field_simp
    linarith
  · obtain ⟨n0, h⟩ := hn a a0
    rw [← pow_lt_one_iff_of_nonneg zero_le n0, ← zpow_natCast, h, zpow_lt_one_iff_right_of_lt_one₀ up u1, div_pos_iff_of_pos_right (by exact_mod_cast Nat.pos_of_ne_zero n0), Int.cast_pos]
  · exact (ev_eq_zero_iff_valuation_lt_one v (sub_mem ((kp f).1 hf) hf)).1 (by rw [place_ev_sub v ((kp f).1 hf) hf, ev f hf, sub_self])
  · by_cases a0 : a = 0
    · simp [a0]
    have := (valuation_eq_one_iff_mem_and_ev_ne_zero v).2 ⟨(ka a a0).1, by rw [(ka a a0).2]; exact zpow_ne_zero _ ((e1 _ (hn a a0).1).ne_zero (hn a a0).1)⟩
    rw [map_div₀, div_eq_one_iff_eq (by simpa using a0)] at this
    exact this
  · have : W.X.ev V (γ a / a) = 1 := ev_eq_of_valuation_sub_c_lt_one v (by rw [map_one]; exact h)
    rw [(ka a a0).2, (e1 _ (hn a a0).1).zpow_eq_one_iff_dvd] at this
    obtain ⟨j, hj⟩ := this
    have h1 : (n a : ℚ) ≠ 0 := by exact_mod_cast (hn a a0).1
    exact ⟨j, by rw [hj]; push_cast; field_simp⟩
end ProPGrothendieck.CurveFamilyReduction
