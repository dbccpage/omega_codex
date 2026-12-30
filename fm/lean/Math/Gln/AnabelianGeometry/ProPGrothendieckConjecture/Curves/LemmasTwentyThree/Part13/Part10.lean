import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part09

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open IntermediateField PowerSeries ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂ PlaceLiesInLocalDisc)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v w : AbsoluteValue F ℝ} {D D' : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {W W' : ResidueDisc₂ F}
theorem c1_sz {s x : F} {ϖ : Qb p} (ϖ0 : ϖ ≠ 0) (ϖ1 : ‖ϖ‖ < 1) (e : ϖ • x = s) (hc : ∀ c : Qb p, ‖c‖ ≤ 1 → algebraMap _ F c ∈ W.A) (vc : ∀ c : Qb p, w (algebraMap _ F c) = ‖c‖)
    (le1 : ∀ a ∈ W.A, w a ≤ 1) (hx : ∀ a : Qb p, ‖a‖ ≤ 1 → w (x - algebraMap _ F a) = 1) (dk : IsDiscParameter₂ v D L W s) (dkw : IsDiscParameter₂ w D' L W' (x - 1)) (i : ∀ a ∈ W.A, a ∈ W'.A) (V : ValuationSubring F) :
    PlaceLiesInLocalDisc p W' V ↔ PlaceLiesInLocalDisc p W V ∧ ∃ c : Qb p, ‖c - 1‖ < 1 ∧ V.valuation (x - algebraMap _ _ c) < 1 := by
  obtain ⟨hs, φ, hX, hC, bd, -, -, dv⟩ := exists_disc_powerSeries_expansion hc dk
  obtain ⟨ptw, unw, mAw, -, -, hsw, -, -, -, exw, -⟩ := id dkw
  obtain ⟨pt, un, -, aW, fr, -, φ', -, -, -, ev⟩ := id dk
  have ws : w s = ‖ϖ‖ := by rw [← e, Algebra.smul_def, map_mul, vc, show w x = 1 by simpa using hx 0 (by simp), mul_one]
  have fw : ∀ V, PlaceLiesInLocalDisc p W' V → PlaceLiesInLocalDisc p W V ∧ ∃ c : Qb p, ‖c - 1‖ < 1 ∧ V.valuation (x - algebraMap _ _ c) < 1 := by
    rintro V ⟨pl, h⟩
    obtain ⟨c', k1, k2⟩ := h _ hsw
    refine ⟨⟨pl, fun a ha => ?_⟩, 1 + c', by simpa using k2 unw.2.1, by rw [map_add, map_one, ← sub_sub]; exact k1⟩
    obtain ⟨c₀, b₁, hc₀, hab⟩ := dv ⟨a, ha⟩
    obtain ⟨A0, hA0⟩ : ∃ A0, A0 = coeff 0 (φ ⟨a, ha⟩) := ⟨_, rfl⟩
    have n0 : ‖A0‖ ≤ 1 := hA0 ▸ bd _ 0
    rw [← hA0] at hc₀
    have ea : a = algebraMap _ F A0 + s * b₁.1 := by
      have := congrArg Subtype.val hab
      rwa [Subring.coe_add, Subring.coe_mul, hc₀] at this
    have sb : w (s * b₁.1) < 1 := by
      rw [map_mul, ws]
      exact (mul_le_of_le_one_right (norm_nonneg _) (le1 _ b₁.2)).trans_lt ϖ1
    obtain ⟨c₂, j1, j2⟩ := h _ (i _ (W.A.mul_mem hs b₁.2))
    refine ⟨A0 + c₂, ?_, fun wl => ?_⟩
    · rwa [show a - algebraMap _ F (A0 + c₂) = s * b₁.1 - algebraMap _ F c₂ by rw [map_add]; linear_combination ea]
    · have z : W.valuation (algebraMap _ F A0) < 1 := by
        have := W.W.valuation.map_sub_lt wl (valuation_mul_lt_one_of_lt_one_of_mem un.2.1 (aW _ b₁.2))
        rwa [show a - s * b₁.1 = algebraMap _ F A0 by linear_combination ea] at this
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (norm_lt_one_of_valuation_algebraMap_lt_one pt n0 z) (j2 (valuation_lt_one_of_abv_lt_one ptw sb)))
  refine ⟨fw V, fun ⟨sz, c, c1, hv⟩ => ?_⟩
  obtain ⟨V', sz', hv'⟩ := exw (c - 1) c1
  rw [show x - 1 - algebraMap _ F (c - 1) = x - algebraMap _ F c by rw [map_sub, map_one]; ring] at hv'
  obtain ⟨szW, -⟩ := fw V' sz'
  have cn : ‖c‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (c - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le c1.le le_rfl)
  have te : s - algebraMap _ F (ϖ * c) = algebraMap _ F ϖ * (x - algebraMap _ F c) := by rw [← e, Algebra.smul_def, map_mul, mul_sub]
  have tV : V.valuation (s - algebraMap _ F (ϖ * c)) < 1 := by rw [te, map_mul, place_valuation_const_eq_one₂ sz.1 ϖ0, one_mul]; exact hv
  have tV' : V'.valuation (s - algebraMap _ F (ϖ * c)) < 1 := by rw [te, map_mul, place_valuation_const_eq_one₂ sz'.1 ϖ0, one_mul]; exact hv'
  have tw : w (s - algebraMap _ F (ϖ * c)) = ‖ϖ‖ := by rw [te, map_mul, vc, hx c cn, mul_one]
  have E : ∀ a : W.A, ∃ β : Qb p, V.valuation (a.1 - algebraMap _ F β) < 1 ∧ V'.valuation (a.1 - algebraMap _ F β) < 1 ∧ (a.1 - algebraMap _ F β) / (s - algebraMap _ F (ϖ * c)) ∈ W.A := fun a => by
    obtain ⟨β, s1, v1, m1⟩ := (ev V (ϖ * c) sz tV).2 a
    obtain ⟨β', s2, v2, -⟩ := (ev V' (ϖ * c) szW tV').2 a
    obtain rfl := s1.unique s2
    exact ⟨β, v1, v2, m1⟩
  refine ⟨sz.1, fun a ha => ?_⟩
  obtain ⟨c₁, q1, q2⟩ := sz'.2 a ha
  exact ⟨c₁, valuation_lt_one_of_places_over_same_point sz.1 sz'.1 le1 (tw.trans_lt ϖ1) (w.pos_iff.1 (tw ▸ norm_pos_iff.2 ϖ0)) E tV tV' (fr _ (sub_mem ((mAw a).1 ha).1 (L.algebraMap_mem c₁))).1 q1, q2⟩
end ProPGrothendieck.CurveTowers.W
