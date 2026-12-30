import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ConstantReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.Norm

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {u w : RatFunc k} {x : Option k} {a b : k}
theorem hasValueAt_add_ratFunc (h : RatFuncHasValueAt u x a) (h' : RatFuncHasValueAt w x b) : RatFuncHasValueAt (u + w) x (a + b) := by
  obtain ⟨P, hP⟩ := nrm_exists ({ F := RatFunc k } : CoordinatisedFunctionField k) x
  rw [ratFuncHasValueAt_iff_ev_place hP] at *
  rw [map_add, place_ev_add₂ P h.1 h'.1, h.2, h'.2]
  exact ⟨add_mem h.1 h'.1, rfl⟩
theorem hasValueAt_mul_ratFunc (h : RatFuncHasValueAt u x a) (h' : RatFuncHasValueAt w x b) : RatFuncHasValueAt (u * w) x (a * b) := by
  obtain ⟨P, hP⟩ := nrm_exists ({ F := RatFunc k } : CoordinatisedFunctionField k) x
  rw [ratFuncHasValueAt_iff_ev_place hP] at *
  rw [map_mul, place_ev_mul₂ P h.1 h'.1, h.2, h'.2]
  exact ⟨mul_mem h.1 h'.1, rfl⟩
theorem value_eq_of_ratFuncHasValueAt (h : RatFuncHasValueAt u x a) (h' : RatFuncHasValueAt u x b) : a = b := by
  obtain ⟨P, hP⟩ := nrm_exists ({ F := RatFunc k } : CoordinatisedFunctionField k) x
  rw [ratFuncHasValueAt_iff_ev_place hP] at *
  rw [← h.2, h'.2]
omit [CharZero k] [IsAlgClosed k] in
theorem hasValueAt_C_ratFunc (x : Option k) (a : k) : RatFuncHasValueAt (RatFunc.C a) x a := by
  cases x with
  | none => exact .inl rfl
  | some x => exact ⟨by simp, by simp⟩
omit [CharZero k] [IsAlgClosed k] in
theorem exists_ratFuncHasValueAt_div (A B : Polynomial k) (z : k) (h : B.eval z ≠ 0) : ∃ a, RatFuncHasValueAt (algebraMap _ _ A / algebraMap _ _ B) (some z) a :=
  ⟨_, fun e => h (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd A B) e), rfl⟩
omit [CharZero k] in
theorem exists_principalPart_ratFunc (S : k → Prop) (u : RatFunc k) : ∃ w : RatFunc k, RatFuncHasValueAt w none 0 ∧ (∀ z, ¬ S z → ∃ a, RatFuncHasValueAt w (some z) a) ∧
    ∀ z, (S z ∨ ∃ a, RatFuncHasValueAt u (some z) a) → ∃ a, RatFuncHasValueAt (u - w) (some z) a := by
  obtain ⟨d, e, hde, hm, hd, he⟩ : ∃ d e : Polynomial k, u.denom = d * e ∧ d.Monic ∧ (∀ z, ¬ S z → d.eval z ≠ 0) ∧ ∀ z, S z → e.eval z ≠ 0 := by
    refine ⟨((u.denom.roots.filter S).map fun a => Polynomial.X - Polynomial.C a).prod, ((u.denom.roots.filter fun z => ¬ S z).map fun a => Polynomial.X - Polynomial.C a).prod,
      ?_, Polynomial.monic_multisetProd_X_sub_C _, fun z hz => ?_, fun z hz => ?_⟩
    · rw [← Multiset.prod_add, ← Multiset.map_add, Multiset.filter_add_not]
      exact (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq u.monic_denom IsAlgClosed.card_roots_eq_natDegree).symm
    all_goals
      rw [Polynomial.eval_multiset_prod]
      refine Multiset.prod_ne_zero fun h => ?_
      simp only [Multiset.map_map, Multiset.mem_map, Multiset.mem_filter, Function.comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at h
      obtain ⟨y, hy, rfl⟩ := h
      tauto
  obtain ⟨s, t, hst⟩ : IsCoprime d e := (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k d e).2 fun z => by
    by_cases hz : S z
    · exact .inr (by simpa using he z hz)
    · exact .inl (by simpa using hd z hz)
  have h0 : e ≠ 0 := fun h => u.denom_ne_zero (by rw [hde, h, mul_zero])
  have h1 : algebraMap _ (RatFunc k) d ≠ 0 := RatFunc.algebraMap_ne_zero hm.ne_zero
  have h2 : algebraMap _ (RatFunc k) e ≠ 0 := RatFunc.algebraMap_ne_zero h0
  refine ⟨algebraMap _ _ ((u.num * t) %ₘ d) / algebraMap _ _ d, ?_, fun z hz => exists_ratFuncHasValueAt_div _ _ z (hd z hz), fun z hz => ?_⟩
  · by_cases hr : (u.num * t) %ₘ d = 0
    · exact .inl (by simp [hr])
    · refine .inr ?_
      rw [map_zero, sub_zero, div_eq_mul_inv, RatFunc.intDegree_mul (RatFunc.algebraMap_ne_zero hr) (inv_ne_zero h1), RatFunc.intDegree_inv,
        RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
      have := Polynomial.natDegree_lt_natDegree hr (Polynomial.degree_modByMonic_lt (u.num * t) hm)
      omega
  · have : u - algebraMap _ _ ((u.num * t) %ₘ d) / algebraMap _ _ d = algebraMap _ _ ((u.num * t) /ₘ d * e + u.num * s) / algebraMap _ _ e := by
      have h3 := congrArg (algebraMap _ (RatFunc k)) (Polynomial.modByMonic_add_div (u.num * t) d)
      have h4 := congrArg (algebraMap _ (RatFunc k)) hst
      have h5 := u.num_div_denom
      rw [hde] at h5
      simp only [map_add, map_mul, map_one] at h3 h4 h5 ⊢
      generalize algebraMap _ (RatFunc k) u.num = n at *
      subst h5
      field_simp
      linear_combination -n * h4 - algebraMap _ _ e * h3
    rw [this]
    refine exists_ratFuncHasValueAt_div _ _ z (hz.elim (he z) fun ⟨_, h, _⟩ e => h ?_)
    rw [hde, Polynomial.eval_mul, e, mul_zero]
end
section
variable {K k : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field k] [CharZero k] [IsAlgClosed k] {O : ValuationSubring K} {π : K → k} (h : IsResidueMap₂ O π)
include h
omit [CharZero K] [IsAlgClosed K] [CharZero k] [IsAlgClosed k] in
theorem mem_and_residue_eq_zero_of_inv_not_mem {a : K} (ha : a⁻¹ ∉ O) : a ∈ O ∧ π a = 0 := by
  have h1 := (O.mem_or_inv_mem a).resolve_right ha
  exact ⟨h1, by_contra fun h0 => ha (h.inv h1 h0).1⟩
theorem gaussReduction_C_of_values (r2 : ValuesInResidueClass) {c ρ : K} (hρ : ρ ≠ 0) (w : RatFunc K) (ξ₀ b : k)
    (hw : ∀ x ξ, cl O π c ρ x = some ξ → ξ ≠ ξ₀ → ∃ a, RatFuncHasValueAt w x a ∧ a ∈ O ∧ π a = b) : G0 O π c ρ w (RatFunc.C b) := by
  obtain ⟨β, hβ, rfl⟩ := h.sur b
  suffices G0 O π c ρ (w - RatFunc.C β) 0 by simpa using h.g0_add this (h.g0_C hβ)
  by_cases h0 : w - RatFunc.C β = 0
  · rw [h0]; exact h.g0_zero
  obtain ⟨a, ha, u', hu', hg⟩ := h.g0_scale c hρ h0
  by_cases hO : a ∈ O
  · exfalso
    obtain ⟨ξ, hξ⟩ := Infinite.exists_notMem_finset (insert ξ₀ u'.num.roots.toFinset)
    simp only [Finset.mem_insert, Multiset.mem_toFinset, Polynomial.mem_roots (RatFunc.num_ne_zero hu'), not_or, Polynomial.IsRoot.def] at hξ
    have hv : ∀ x, cl O π c ρ x = some ξ → ∃ a', RatFuncHasValueAt (RatFunc.C a * (w - RatFunc.C β)) x a' ∧ π a' = 0 := fun x hx => by
      obtain ⟨a', h1, h2, h3⟩ := hw x ξ hx hξ.1
      refine ⟨a * (a' + -β), by simpa [sub_eq_add_neg] using hasValueAt_mul_ratFunc (hasValueAt_C_ratFunc x a) (hasValueAt_add_ratFunc h1 (hasValueAt_C_ratFunc x (-β))), ?_⟩
      rw [h.mul _ hO _ (add_mem h2 (neg_mem hβ)), h.add _ h2 _ (neg_mem hβ), h.neg hβ, h3, add_neg_cancel, mul_zero]
    obtain ⟨b', h1, h2⟩ := r2 K k O π h c ρ _ u' (some ξ) hρ hg fun x hx => (hv x hx).imp fun _ h => h.1
    obtain ⟨y, hy, rfl⟩ := h.sur ξ
    have hx : cl O π c ρ (some (c + ρ * y)) = some (π y) := by
      have : (c + ρ * y - c) / ρ = y := by field_simp; ring
      simp only [cl, this, hy, if_true]
    obtain ⟨a', h3, h4⟩ := hv _ hx
    rw [(h2 _ _ hx h3).2, h1.2] at h4
    exact div_ne_zero hξ.2 h1.1 h4
  · obtain ⟨h1, h2⟩ := mem_and_residue_eq_zero_of_inv_not_mem h (a := a⁻¹) (by rwa [inv_inv])
    have := h.g0_mul (h.g0_C h1) hg
    rwa [h2, map_zero, zero_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul] at this
theorem exists_constant_residue_on_annulus (r2 : ValuesInResidueClass) {c ρ c' ρ' : K} (hρ : ρ ≠ 0) (hρ' : ρ' ≠ 0) {ξ₀ : k} (hc : ∀ x ξ, cl O π c' ρ' x = some ξ → cl O π c ρ x = some ξ₀)
    {u w : RatFunc K} {u₁ u₂ w' : RatFunc k} (h1 : G0 O π c ρ u u₁) (h2 : G0 O π c' ρ' u u₂) (h3 : G0 O π c' ρ' w w') (hw0 : RatFuncHasValueAt w none 0)
    (hw : ∀ x, cl O π c' ρ' x = none → ∃ a, RatFuncHasValueAt w x a) (hv : ∀ x, cl O π c ρ x = some ξ₀ → ∃ a, RatFuncHasValueAt (u - w) x a) :
    ∃ b, RatFuncHasValueAt u₁ (some ξ₀) b ∧ u₂ = w' + RatFunc.C b ∧ RatFuncHasValueAt w' none 0 ∧ ∀ x a, cl O π c ρ x = some ξ₀ → cl O π c' ρ' x = none → RatFuncHasValueAt u x a → a ∈ O ∧ π a = b := by
  obtain ⟨b₀, h4, h5⟩ := r2 K k O π h c' ρ' w w' none hρ' h3 hw
  obtain rfl : 0 = b₀ := h.zero.symm.trans (h5 none 0 rfl hw0).2
  have h6 := gaussReduction_C_of_values h r2 hρ w ξ₀ 0 fun x ξ hx hξ => by
    have : cl O π c' ρ' x = none := by
      cases e : cl O π c' ρ' x with
      | none => rfl
      | some η => exact absurd (Option.some.inj (hx.symm.trans (hc x η e))) hξ
    exact (hw x this).imp fun a ha => ⟨ha, h5 x a this ha⟩
  have h7 := h.g0_sub h1 h6
  rw [map_zero, sub_zero] at h7
  obtain ⟨b, h8, h9⟩ := r2 K k O π h c ρ _ _ (some ξ₀) hρ h7 hv
  have h10 := gaussReduction_C_of_values h r2 hρ' (u - w) 0 b fun x ξ hx _ => (hv x (hc x ξ hx)).imp fun a ha => ⟨ha, h9 x a (hc x ξ hx) ha⟩
  refine ⟨b, h8, h.g0_uniq hρ' h2 (by simpa using h.g0_add h3 h10), h4, fun x a hx hx' ha => ?_⟩
  obtain ⟨a₁, e1⟩ := hw x hx'
  obtain ⟨a₂, e2⟩ := hv x hx
  obtain rfl : a = a₁ + a₂ := value_eq_of_ratFuncHasValueAt ha (by simpa using hasValueAt_add_ratFunc e1 e2)
  obtain ⟨m1, p1⟩ := h5 x _ hx' e1
  obtain ⟨m2, p2⟩ := h9 x _ hx e2
  exact ⟨add_mem m1 m2, by rw [h.add _ m1 _ m2, p1, p2, zero_add]⟩
end
theorem rg3_of_rg2 : ValuesInResidueClass → ValuesInAnnulus := by
  intro r2 K _ _ _ k _ _ _ O π h c ρ c' ρ' u u₁ u₂ hρ hρ' hs hcc h1 h2 hu
  have hc : ∀ x ξ, cl O π c' ρ' x = some ξ → cl O π c ρ x = some (π ((c' - c) / ρ)) := by
    rintro (_ | x) ξ hx
    · simp [cl] at hx
    have hx' : (x - c') / ρ' ∈ O := by
      by_contra hn
      simp [cl, hn] at hx
    have hm : ρ' / ρ ∈ O := (O.valuation_le_one_iff _).1 hs.le
    have e : (x - c) / ρ = (x - c') / ρ' * (ρ' / ρ) + (c' - c) / ρ := by field_simp; ring
    simp only [cl, e, add_mem (mul_mem hx' hm) hcc, if_true]
    rw [h.add _ (mul_mem hx' hm) _ hcc, h.mul _ hx' _ hm, (h.ker _ hm).2 hs, mul_zero, zero_add]
  obtain ⟨w, hw0, hw1, hv1⟩ := exists_principalPart_ratFunc (fun z => cl O π c' ρ' (some z) ≠ none) u
  have hw : ∀ x, cl O π c' ρ' x = none → ∃ a, RatFuncHasValueAt w x a := by
    rintro (_ | x) hx
    · exact ⟨0, hw0⟩
    · exact hw1 x (not_not.2 hx)
  have hv : ∀ x, cl O π c ρ x = some (π ((c' - c) / ρ)) → ∃ a, RatFuncHasValueAt (u - w) x a := by
    rintro (_ | x) hx
    · simp [cl] at hx
    · exact hv1 x (or_iff_not_imp_left.2 fun e => hu _ hx (not_not.1 e))
  obtain ⟨w', h3⟩ : ∃ w', G0 O π c' ρ' w w' := by
    by_cases h0 : w = 0
    · exact ⟨0, h0 ▸ h.g0_zero⟩
    obtain ⟨a, ha, w', hw', hg⟩ := h.g0_scale c' hρ' h0
    by_cases hi : a⁻¹ ∈ O
    · have := h.g0_mul (h.g0_C hi) hg
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul] at this
      exact ⟨_, this⟩
    obtain ⟨m, p⟩ := mem_and_residue_eq_zero_of_inv_not_mem h hi
    obtain ⟨b, e1, e2, -⟩ := exists_constant_residue_on_annulus h r2 hρ hρ' hc (h.g0_mul (h.g0_C m) h1) (h.g0_mul (h.g0_C m) h2) hg (by simpa using hasValueAt_mul_ratFunc (hasValueAt_C_ratFunc none a) hw0)
      (fun x hx => let ⟨_, e⟩ := hw x hx; ⟨_, hasValueAt_mul_ratFunc (hasValueAt_C_ratFunc x a) e⟩) fun x hx => let ⟨_, e⟩ := hv x hx; ⟨_, mul_sub (RatFunc.C a) u w ▸ hasValueAt_mul_ratFunc (hasValueAt_C_ratFunc x a) e⟩
    rw [p, map_zero, zero_mul] at e1 e2
    rw [value_eq_of_ratFuncHasValueAt e1 (by simpa using hasValueAt_C_ratFunc _ (0 : k)), map_zero, add_zero] at e2
    exact absurd e2.symm hw'
  obtain ⟨b, e1, e2, e3, e4⟩ := exists_constant_residue_on_annulus h r2 hρ hρ' hc h1 h2 h3 hw0 hw hv
  exact ⟨b, e1, by simpa [e2] using hasValueAt_add_ratFunc e3 (hasValueAt_C_ratFunc none b), e4⟩
end ProPGrothendieck.NodalCurveReduction
