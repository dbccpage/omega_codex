import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ProjectiveLine.UnramifiedRoots

namespace AbsoluteGrothendieck.CrossedProductTowers.LN
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_root_of_unity_eq_algebraMap {K : Type} [Field K] [Algebra (Qb p) K] {N : ℕ} (hN : 0 < N) {z : K} (hz : z ^ N = 1) :
    ∃ ζ : Qb p, ζ ^ N = 1 ∧ z = algebraMap (Qb p) K ζ := by
  have h1 := (IsAlgClosed.splits (Polynomial.X ^ N - Polynomial.C 1 : Polynomial (Qb p))).eq_prod_roots_of_monic
    (Polynomial.monic_X_pow_sub_C 1 hN.ne')
  have h2 := congrArg (Polynomial.aeval z) h1
  rw [map_multiset_prod, Multiset.map_map] at h2
  simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, hz, sub_self] at h2
  rw [eq_comm, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h2
  obtain ⟨ζ, hζ, h3⟩ := h2
  refine ⟨ζ, (Polynomial.mem_nthRoots hN).1 hζ, ?_⟩
  simpa [sub_eq_zero] using h3

theorem un_ne_zero₂ (a : Option (Qb p)) : un p a ≠ 0 := by
  rw [un_eq_algebraMap_ratFunc]
  have := localCoordinate_sub_C_ne_zero p a 0
  rw [map_zero, sub_zero] at this
  exact (map_ne_zero_iff _ (algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p)).injective).2 this

theorem galois_apply_un (γ : RatFuncAbsGaloisGroup p) (a : Option (Qb p)) : γ (un p a) = un p a := by
  rw [un_eq_algebraMap_ratFunc]
  exact γ.commutes _

theorem kummer_apply_root_un_eq_of_inM {D : Set (Option (Qb p))} (h0 : some 0 ∈ D) (hi : none ∈ D) {a : Option (Qb p)} (ha : a ∈ D)
    {k : ℕ} {r : RatFuncAlgClosure p} (hr : r ^ p ^ k = un p a) {γ : RatFuncAbsGaloisGroup p} (hγ : FixesMaxProPUnramifiedOutside₂ p D γ) : γ r = r := by
  have hp : p.Prime := Fact.out
  have hN : 0 < p ^ k := pow_pos hp.pos k
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne'] at hr
    exact un_ne_zero₂ p a hr.symm
  have hz : ∀ g : RatFuncAbsGaloisGroup p, (g r / r) ^ p ^ k = 1 := fun g => by
    rw [div_pow, ← map_pow, hr, galois_apply_un, div_self (un_ne_zero₂ p a)]
  have hne : ∀ g : RatFuncAbsGaloisGroup p, g r / r ≠ 0 := fun g => div_ne_zero ((map_ne_zero_iff _ g.injective).2 hr0) hr0
  have hfix : ∀ g g' : RatFuncAbsGaloisGroup p, g (g' r / r) = g' r / r := fun g g' => by
    obtain ⟨ζ, -, h⟩ := exists_root_of_unity_eq_algebraMap p hN (hz g')
    rw [h, algebraMap_eq_const, galois_fixes_const₂]
  let χ : RatFuncAbsGaloisGroup p →* (RatFuncAlgClosure p)ˣ :=
    { toFun := fun g => Units.mk0 _ (hne g)
      map_one' := by ext; simp [hr0]
      map_mul' := fun g g' => by
        ext
        show g (g' r) / r = g r / r * (g' r / r)
        rw [← hfix g g', map_div₀]
        have : g r ≠ 0 := (map_ne_zero_iff _ g.injective).2 hr0
        field_simp }
  have hk : ∀ g, g ∈ χ.ker ↔ g r = r := fun g => by
    rw [MonoidHom.mem_ker, Units.ext_iff]
    exact div_eq_one_iff_eq hr0
  rw [← hk]
  refine hγ χ.ker inferInstance ?_ ?_ ?_
  · have : (χ.ker : Set (RatFuncAbsGaloisGroup p)) = {σ : RatFuncAbsGaloisGroup p | σ r = r} := Set.ext hk
    rw [this]
    exact open_eval (F := RatFunc (Qb p)) r fun w => w = r
  · haveI : NeZero (p ^ k) := ⟨hN.ne'⟩
    have hle : χ.range ≤ rootsOfUnity (p ^ k) (RatFuncAlgClosure p) := by
      rintro _ ⟨g, rfl⟩
      rw [mem_rootsOfUnity, Units.ext_iff]
      exact hz g
    haveI : Finite χ.range := Finite.of_injective _ (Subgroup.inclusion_injective hle)
    have hP : IsPGroup p χ.range := fun u => ⟨k, Subtype.ext (hle u.2)⟩
    rw [Subgroup.index_ker]
    exact IsPGroup.iff_card.1 hP
  · intro d hd O hO δ hδ
    rw [hk]
    have hf : δ (r ^ p ^ k) = r ^ p ^ k := by rw [hr, galois_apply_un]
    have hc : ∀ c : Qb p, algebraMap (Qb p) (RatFuncAlgClosure p) c ∈ O := fun c => algebraMap_eq_const p c ▸ hO.1 c
    cases d with
    | none => exact absurd hi hd
    | some b =>
      have hb : congruentToConstant O (tt p) b := by
        unfold congruentToConstant
        rw [algebraMap_eq_const]
        exact hO.2
      cases a with
      | none =>
        have hb0 : b ≠ 0 := fun h => hd (h ▸ h0)
        refine root_fixed_of_stabilizes_place p hO.1 hδ hN (inv_ne_zero hb0) ?_ hf
        rw [hr, ← algebraMap_eq_const]
        exact (congruentToConstant_inv hc hb0 hb).2
      | some a =>
        have hb0 : b - a ≠ 0 := sub_ne_zero.2 fun h => hd (h ▸ ha)
        refine root_fixed_of_stabilizes_place p hO.1 hδ hN hb0 ?_ hf
        rw [hr, ← algebraMap_eq_const, RingHom.map_sub, algebraMap_eq_const, algebraMap_eq_const]
        have : un p (some a) - (cst p b - cst p a) = un p (some b) := by
          show tt p - cst p a - _ = tt p - cst p b
          ring
        rw [this]
        exact hO.2

theorem ratFunc_mem_iff_of_same_point {O O' : ValuationSubring (RatFuncAlgClosure p)} {a : Option (Qb p)} (h : IsPlaceOverPoint₃ p O a) (h' : IsPlaceOverPoint₃ p O' a)
    (f : RatFunc (Qb p)) :
    algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) f ∈ O ↔ algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) f ∈ O' := by
  by_cases hf : f = 0
  · simp [hf]
  have key : ∀ O : ValuationSubring (RatFuncAlgClosure p), IsPlaceOverPoint₃ p O a →
      (algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) f ∈ O ↔ 0 ≤ lineOrd p a f) := fun O h => by
    rw [← O.valuation_le_one_iff, valuation_algebraMap_eq_uniformizer_pow p h hf]
    have h0 : 0 < O.valuation (un p a) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (un_ne_zero₂ p a))
    exact zpow_le_one_iff_right_of_lt_one₀ h0 h.2
  rw [key O h, key O' h']

theorem eq_of_ov_of_ov {O : ValuationSubring (RatFuncAlgClosure p)} {a b : Option (Qb p)} (h : IsPlaceOverPoint₃ p O a) (h' : IsPlaceOverPoint₃ p O b) : a = b := by
  have hc : ∀ c : Qb p, algebraMap (Qb p) (RatFuncAlgClosure p) c ∈ O := fun c => algebraMap_eq_const p c ▸ h.1 c
  have key : ∀ c, IsPlaceOverPoint₃ p O (some c) → IsPlaceOverPoint₃ p O none → False := fun c h1 h2 => by
    have h3 : O.valuation (tt p) ≤ 1 := congruentToConstant_valuation_le_one hc (c := c) (by unfold congruentToConstant; rw [algebraMap_eq_const]; exact h1.2)
    have h4 : O.valuation (tt p)⁻¹ < 1 := h2.2
    have h5 : tt p ≠ 0 := fun h0 => un_ne_zero₂ p none (show (tt p)⁻¹ = 0 by rw [h0, inv_zero])
    have h6 : O.valuation (tt p) * O.valuation (tt p)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h5, map_one]
    exact absurd h6 (mul_lt_one_of_nonneg_of_lt_one_right h3 zero_le h4).ne
  cases a with
  | none => cases b with
    | none => rfl
    | some b => exact (key b h' h).elim
  | some a => cases b with
    | none => exact (key a h h').elim
    | some b =>
      congr 1
      refine eq_of_congruentToConstant_algebraMap hc (O := O) ?_
      unfold congruentToConstant
      have : algebraMap (Qb p) (RatFuncAlgClosure p) a - algebraMap (Qb p) (RatFuncAlgClosure p) b = un p (some b) - un p (some a) := by
        rw [algebraMap_eq_const, algebraMap_eq_const]
        show _ = tt p - cst p b - (tt p - cst p a)
        ring
      rw [this]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h'.2 h.2)

end
end AbsoluteGrothendieck.CrossedProductTowers.LN
