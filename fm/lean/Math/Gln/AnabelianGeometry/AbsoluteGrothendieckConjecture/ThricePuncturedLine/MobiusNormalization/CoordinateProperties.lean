import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.MobiusNormalization.MobiusCoordinate

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.PuncturedLineInertia AbsoluteGrothendieck.PuncturedLineInertia.In
noncomputable section
variable {p : ℕ} [Fact p.Prime] {O : ValuationSubring (RatFuncAlgClosure p)} {d : Fin 3 → Option (Qb p)} {t : RatFuncAlgClosure p}

theorem lb_alg {z : RatFuncAlgClosure p} : IsAlgebraic ℚ_[p] z ↔ ∃ c : Qb p, cst p c = z := by
  have : IsScalarTower ℚ_[p] (Qb p) (RatFuncAlgClosure p) := IsScalarTower.of_algebraMap_eq fun c => rfl
  constructor
  · intro h
    have h1 : IsIntegral (Qb p) z := h.isIntegral.tower_top
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one (Qb p) z
      (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h1))
    exact ⟨c, by rw [← algebraMap_eq_const]; exact hc⟩
  · rintro ⟨c, rfl⟩
    rw [← algebraMap_eq_const]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) c).algebraMap

theorem lb_c1 : cst p 1 = 1 := by rw [← algebraMap_eq_const, map_one]
theorem lb_c0 : cst p 0 = 0 := by rw [← algebraMap_eq_const, map_zero]

theorem lb_z0 (hd : Function.Injective d) (h : lb_Mob d t) (hO : IsPlaceOverPoint₃ p O (d 0)) :
    O.valuation t = O.valuation (un p (d 0)) := by
  obtain ⟨κ, hκ, e⟩ := h.v0
  rw [e, map_mul, lb_vc hO.1 hκ, one_mul, lb_R hO fun e => absurd (hd e) (by decide)]

theorem lb_z1 (hd : Function.Injective d) (h : lb_Mob d t) (hO : IsPlaceOverPoint₃ p O (d 1)) :
    O.valuation (t - 1) = O.valuation (un p (d 1)) := by
  obtain ⟨κ, hκ, e⟩ := h.v1
  rw [e, map_mul, lb_vc hO.1 hκ, one_mul, lb_R hO fun e => absurd (hd e) (by decide)]

theorem lb_z2 (hd : Function.Injective d) (h : lb_Mob d t) (hO : IsPlaceOverPoint₃ p O (d 2)) :
    O.valuation t⁻¹ = O.valuation (un p (d 2)) := by
  obtain ⟨κ, hκ, e⟩ := h.v0
  rw [e, mul_inv, inv_div, map_mul, map_inv₀, lb_vc hO.1 hκ, inv_one, one_mul,
    lb_R hO fun e => absurd (hd e) (by decide)]

theorem const_eq_zero_of_valuation_lt_one₄ (hO : ∀ c : Qb p, cst p c ∈ O) {c : Qb p} (h : O.valuation (cst p c) < 1) : c = 0 := by
  by_contra hc
  rw [lb_vc hO hc] at h
  exact lt_irrefl _ h

theorem const_ne_mobiusCoord (hd : Function.Injective d) (h : lb_Mob d t) (c : Qb p) : cst p c ≠ t := by
  rintro rfl
  obtain ⟨O, hO⟩ := ((w84_Nu p).2 (d 0)).1
  obtain ⟨O', hO'⟩ := ((w84_Nu p).2 (d 1)).1
  have h0 := const_eq_zero_of_valuation_lt_one₄ hO.1 (lb_z0 hd h hO ▸ hO.2)
  have h1 := lb_z1 hd h hO'
  rw [← lb_c1, ← cst_sub₂] at h1
  have h2 := const_eq_zero_of_valuation_lt_one₄ hO'.1 (h1 ▸ hO'.2)
  rw [h0] at h2
  simp at h2

theorem lb_tr (hd : Function.Injective d) (h : lb_Mob d t) : Transcendental ℚ_[p] t := fun ha => by
  obtain ⟨c, hc⟩ := lb_alg.1 ha
  exact const_ne_mobiusCoord hd h c hc

theorem lb_tt (hd : Function.Injective d) (h : lb_Mob d t) : ∃ a b a' b' : ℚ_[p],
    tt p = (t * algebraMap ℚ_[p] (RatFuncAlgClosure p) a' - algebraMap ℚ_[p] (RatFuncAlgClosure p) a) /
      (t * algebraMap ℚ_[p] (RatFuncAlgClosure p) b' - algebraMap ℚ_[p] (RatFuncAlgClosure p) b) := by
  obtain ⟨a, b, a', b', h1, h2, h3⟩ := h.fm
  refine ⟨a, b, a', b', ?_⟩
  rw [eq_div_iff h2] at h3
  have key : ∀ u v : ℚ_[p], v ≠ 0 → t * algebraMap ℚ_[p] (RatFuncAlgClosure p) v - algebraMap ℚ_[p] (RatFuncAlgClosure p) u ≠ 0 := by
    intro u v hv e
    refine const_ne_mobiusCoord hd h (algebraMap ℚ_[p] (Qb p) (u / v)) ?_
    rw [← lb_q, map_div₀, div_eq_iff ((map_ne_zero _).2 hv)]
    exact (sub_eq_zero.1 e).symm
  have hne : t * algebraMap ℚ_[p] (RatFuncAlgClosure p) b' - algebraMap ℚ_[p] (RatFuncAlgClosure p) b ≠ 0 := by
    intro e
    rcases h1 with h1 | h1
    · exact key a a' h1 (by linear_combination tt p * e - h3)
    · exact key b b' h1 e
  rw [eq_div_iff hne]
  linear_combination h3

theorem fixes_mobiusCoord_of_fixes_coord (h : lb_Mob d t) (T : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p) (h1 : T (tt p) = tt p)
    (h2 : ∀ c : ℚ_[p], T (algebraMap ℚ_[p] (RatFuncAlgClosure p) c) = algebraMap ℚ_[p] (RatFuncAlgClosure p) c) : T t = t := by
  obtain ⟨a, b, a', b', -, -, h3⟩ := h.fm
  rw [h3]
  simp only [map_div₀, map_sub, map_mul, h1, h2]

theorem fixes_coord_of_fixes_mobiusCoord (hd : Function.Injective d) (h : lb_Mob d t) (T : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p) (h1 : T t = t)
    (h2 : ∀ c : ℚ_[p], T (algebraMap ℚ_[p] (RatFuncAlgClosure p) c) = algebraMap ℚ_[p] (RatFuncAlgClosure p) c) : T (tt p) = tt p := by
  obtain ⟨a, b, a', b', h3⟩ := lb_tt hd h
  rw [h3]
  simp only [map_div₀, map_sub, map_mul, h1, h2]

theorem lb_out (hd : Function.Injective d) (h : lb_Mob d t) (hO : ∀ c : Qb p, cst p c ∈ O) {a : Qb p}
    (h0 : a ≠ 0) (h1 : a ≠ 1) (hv : O.valuation (t - cst p a) < 1) :
    ∃ e : Option (Qb p), e ∉ Set.range d ∧ IsPlaceOverPoint₃ p O e := by
  rcases h.va a with e | ⟨κ, e, hκ, he⟩
  · exact absurd (sub_eq_zero.1 e).symm (const_ne_mobiusCoord hd h a)
  have hE : IsPlaceOverPoint₃ p O e := lb_S (e := d 2) hO (by rwa [he, map_mul, lb_vc hO hκ, one_mul] at hv)
  refine ⟨e, ?_, hE⟩
  rintro ⟨c, rfl⟩
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
  rcases hc with rfl | rfl | rfl
  · have h2 := O.valuation.map_sub_lt (lb_z0 hd h hE ▸ hE.2 : O.valuation t < 1) hv
    rw [sub_sub_cancel] at h2
    exact h0 (const_eq_zero_of_valuation_lt_one₄ hO h2)
  · have h2 := O.valuation.map_sub_lt (lb_z1 hd h hE ▸ hE.2 : O.valuation (t - 1) < 1) hv
    rw [sub_sub_sub_cancel_left, ← lb_c1, ← cst_sub₂] at h2
    exact h1 (sub_eq_zero.1 (const_eq_zero_of_valuation_lt_one₄ hO h2))
  · have h2 : O.valuation t⁻¹ < 1 := lb_z2 hd h hE ▸ hE.2
    have h3 := O.valuation.map_add_le hv.le ((O.valuation_le_one_iff _).2 (hO a))
    rw [sub_add_cancel] at h3
    have h4 : t ≠ 0 := fun e => const_ne_mobiusCoord hd h 0 (lb_c0.trans e.symm)
    have h5 := mul_lt_one_of_lt_of_le h2 h3
    rw [← map_mul, inv_mul_cancel₀ h4, map_one] at h5
    exact lt_irrefl _ h5

end
end AbsoluteGrothendieck.ThricePuncturedLine
