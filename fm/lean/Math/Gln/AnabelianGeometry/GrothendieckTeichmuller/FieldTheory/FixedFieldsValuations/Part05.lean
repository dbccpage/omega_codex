import Gln.AnabelianGeometry.GrothendieckTeichmuller.FieldTheory.FixedFieldsValuations.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

theorem aeval_aut_apply_rat_poly (a : RatFuncAbsoluteGaloisGroup) (w : RatFuncClosure₂) (h : ℚ[X]) : aeval (a w) h = a (aeval w h) :=
  aeval_algHom_apply (a : RatFuncClosure₂ →+* RatFuncClosure₂).toRatAlgHom w h

theorem exists_aut_apply_eq_coe_Qb (a : RatFuncAbsoluteGaloisGroup) (c : Qb) : ∃ c' : Qb, a c = c' := by
  obtain ⟨p, hp, h0⟩ := mem_algebraicClosure_iff.1 c.2
  exact ⟨⟨a c, mem_algebraicClosure_iff.2 ⟨p, hp, by rw [aeval_aut_apply_rat_poly, h0, map_zero]⟩⟩, rfl⟩

theorem apply_aut_comm_of_fixed_by_Nu (a : RatFuncAbsoluteGaloisGroup) (H : ∀ g g' : GeometricGaloisGroup₂, g'.1 = a * g.1 * a⁻¹ → g⁻¹ * g' ∈ InertiaOutsideCusps) (x : RatFuncClosure₂)
    (hx : ∀ n ∈ InertiaOutsideCusps, n.1 x = x) (g : GeometricGaloisGroup₂) : g.1 (a x) = a (g.1 x) := by
  have hm : a⁻¹ * g.1 * a ∈ GeometricGaloisGroup₂ := by
    intro c
    obtain ⟨c', hc⟩ := exists_aut_apply_eq_coe_Qb a c
    have h2 : g.1 (a c) = a c := by rw [hc]; exact g.2 c'
    show a.symm (g.1 (a c)) = c
    rw [h2, AlgEquiv.symm_apply_apply]
  have h1 := hx _ (H ⟨_, hm⟩ g (by simp [mul_assoc]))
  have h2 : (a⁻¹ * g.1 * a).symm (g.1 x) = x := h1
  have h3 : g.1 x = a.symm (g.1 (a x)) := (AlgEquiv.symm_apply_eq (a⁻¹ * g.1 * a)).1 h2
  rw [h3, AlgEquiv.apply_symm_apply]

theorem transcendental_rat_tt : Transcendental ℚ tt := by
  rintro ⟨p, hp, h0⟩
  have h1 : aeval tt p = algebraMap (RatFunc ℚ) RatFuncClosure₂ (algebraMap ℚ[X] (RatFunc ℚ) (aeval X p)) :=
    aeval_algHom_apply ((algebraMap (RatFunc ℚ) RatFuncClosure₂).comp
      (algebraMap ℚ[X] (RatFunc ℚ))).toRatAlgHom X p
  rw [h1, aeval_X_left_apply] at h0
  simp [hp] at h0

theorem aeval_injective_of_aeval_eq_tt (w : RatFuncClosure₂) (h : ℚ[X]) (hw : aeval w h = tt) :
    Function.Injective (aeval w : Qb[X] →ₐ[Qb] RatFuncClosure₂) := by
  rw [← transcendental_iff_injective]
  intro ha
  haveI : Algebra.IsIntegral ℚ Qb := (algebraicClosure.isAlgebraic ℚ RatFuncClosure₂).isIntegral
  have h1 : IsIntegral ℚ w := isIntegral_trans w ha.isIntegral
  apply transcendental_rat_tt
  rw [← hw]
  exact (IsIntegral.of_mem_of_fg _ h1.fg_adjoin_singleton _ (aeval_mem_adjoin_singleton ℚ w)).isAlgebraic

theorem eval_eq_zero_of_mul_self_eq_X_sub_C_mul {K : Type} [Field K] (p q : K[X]) (e : K) (h : p * p = (X - C e) * q) :
    q.eval e = 0 := by
  have h1 := congrArg (eval e) h
  have h2 := congrArg (fun f => eval e (derivative f)) h
  simp at h1
  simp [h1] at h2
  exact h2.symm

theorem b2_baseBelyiImplication : baseBelyiImplication := by
  rintro ⟨-, av2, av3, -, av5, -⟩ hBY hFIX hGF a H α
  obtain ⟨h, hd, hc⟩ := hBY {0, 1, α} (Set.toFinite _)
  set k : Qb[X] := h.map (algebraMap ℚ Qb) with hk
  have hkd : 0 < k.natDegree := by rwa [hk, natDegree_map]
  have hke : ∀ u : RatFuncClosure₂, aeval u k = aeval u h := fun u => aeval_map_algebraMap _ _ _
  have hc' : ∀ z : Qb, z ∈ ({0, 1, α} : Set Qb) ∨ (derivative k).eval z = 0 →
      k.eval z = 0 ∨ k.eval z = 1 := by
    intro z hz
    rw [hk, derivative_map, eval_map_algebraMap] at hz
    rw [hk, eval_map_algebraMap]
    exact hc z hz
  obtain ⟨w, hw⟩ : ∃ w : RatFuncClosure₂, aeval w h = tt := by
    have hn : 0 < (h.map (algebraMap ℚ RatFuncClosure₂) - C tt).natDegree := by
      rwa [natDegree_sub_C, natDegree_map]
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_root _ (natDegree_pos_iff_degree_pos.1 hn).ne'
    refine ⟨w, ?_⟩
    rw [IsRoot, eval_sub, eval_C, eval_map_algebraMap] at hw
    exact sub_eq_zero.1 hw
  have inj := aeval_injective_of_aeval_eq_tt w h hw
  have hwk : aeval w k = tt := (hke w).trans hw
  have hwR : w ∈ IntegralOverRatPolynomial := (av5 k w hkd hwk w).2
    (isIntegral_algebraMap (x := (⟨w, Algebra.self_mem_adjoin_singleton ℚ w⟩ : Algebra.adjoin ℚ {w})))
  have hwN := hFIX k w hwk fun z hz => hc' z (Or.inr hz)
  obtain ⟨q, hq⟩ := hGF k w (a w) hwk
    (fun g hg => by rw [apply_aut_comm_of_fixed_by_Nu a H w hwN, hg]) (av3 a w hwR)
  have hq1 : q.natDegree = 1 := by
    have h1 : k.comp q = k := by
      apply inj
      rw [aeval_comp, hq, hke, aeval_aut_apply_rat_poly, hw, hwk]
      exact a.commutes _
    have h2 := congrArg natDegree h1
    rw [natDegree_comp] at h2
    exact Nat.eq_of_mul_eq_mul_left hkd (by rw [h2, mul_one])
  have key : ∀ e ∈ ({0, 1, α} : Set Qb), ∀ e' : Qb, a e = e' → q.eval e = e' := by
    intro e he e' hae
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (w - (e : RatFuncClosure₂)) (n := 2) two_pos
    have hrR : r ∈ IntegralOverRatPolynomial := IsIntegral.of_pow two_pos (by
      rw [hr]; exact IsIntegral.sub hwR (av2 e))
    have hrN := hFIX (k.comp (X ^ 2 + C e)) r (by
      rw [aeval_comp, map_add, map_pow, aeval_X, aeval_C, hr, ← hwk]
      congr 2
      exact sub_add_cancel _ _) (by
      intro z hz
      rw [eval_comp]
      apply hc'
      rw [derivative_comp, eval_mul, eval_comp] at hz
      rcases mul_eq_zero.1 hz with hz | hz
      · left
        have : z = 0 := by simpa using hz
        simpa [this] using he
      · exact Or.inr hz)
    obtain ⟨p, hp⟩ := hGF k w (r * a r) hwk (fun g hg => by
      have h1 : (g.1 r) ^ 2 = r ^ 2 := by
        rw [← map_pow, hr, map_sub, hg, g.2 e]
      rw [map_mul, apply_aut_comm_of_fixed_by_Nu a H r hrN]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
      · rw [h2]
      · rw [h2, map_neg, neg_mul_neg]) (IsIntegral.mul hrR (av3 a r hrR))
    have h3 : (a r) ^ 2 = a w - e' := by rw [← map_pow, hr, map_sub, hae]
    have h4 : p * p = (X - C e) * (q - C e') := by
      apply inj
      rw [map_mul, map_mul, map_sub, map_sub, hp, hq, aeval_X, aeval_C, aeval_C]
      show _ = (w - e) * (a w - e')
      rw [← hr, ← h3]; ring
    have h5 := eval_eq_zero_of_mul_self_eq_X_sub_C_mul _ _ _ h4
    rw [eval_sub, eval_C] at h5
    exact sub_eq_zero.1 h5
  obtain ⟨α', hα⟩ := exists_aut_apply_eq_coe_Qb a α
  have k0 := key 0 (by simp) 0 (by simp)
  have k1 := key 1 (by simp) 1 (by simp)
  have k2 := key α (by simp) α' hα
  obtain ⟨c, d, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hq1.le
  simp only [eval_add, eval_mul, eval_C, eval_X] at k0 k1 k2
  have : α' = α := by linear_combination -k2 + k0 + α * (k1 - k0)
  rw [hα, this]

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
