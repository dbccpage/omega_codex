import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.FieldClass

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Polynomial IntermediateField
variable {Ω : Type} [Field Ω] [CharZero Ω]
def by_R (S T : Set Ω) : Prop := ∃ f : ℚ[X], f.natDegree ≠ 0 ∧ ∀ c, c ∈ S ∨ aeval c (derivative f) = 0 → aeval c f ∈ T
theorem by_tr {S T U : Set Ω} : by_R S T → by_R T U → by_R S U := fun ⟨f, a, b⟩ ⟨g, a', b'⟩ => ⟨g.comp f, by simp [natDegree_comp, a, a'], fun c h => by
  rw [derivative_comp, map_mul, mul_eq_zero, aeval_comp, ← or_assoc] at h
  rw [aeval_comp]
  exact b' _ (h.imp_left (b c))⟩
theorem by_lin {S T : Set Ω} (a k : ℚ) (h : k ≠ 0) (m : ∀ c ∈ S, k * (c - a) ∈ T) : by_R S T := ⟨C k * (X - C a), by rw [natDegree_C_mul h, natDegree_X_sub_C]; exact one_ne_zero, fun c o => by
  simpa using m c (o.resolve_right (by simpa using h))⟩
omit [CharZero Ω] in
theorem valuation_eq_one_of_valuation_mul_eq_one (V : ValuationSubring Ω) {a b : Ω} (h : a ∈ V) (h' : b ∈ V) (e : V.valuation (a * b) = 1) : V.valuation a = 1 :=
  ((V.valuation_le_one_iff _).2 h).antisymm (e.ge.trans ((map_mul _ _ _).le.trans (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 h'))))
theorem by_deg (d : ℕ) : ∀ p : ℚ[X], p ≠ 0 → p.natDegree ≤ d → ∀ A : Finset ℚ, ∃ B : Finset ℚ, by_R ({c : Ω | aeval c p = 0} ∪ (↑) '' (A : Set ℚ)) ((↑) '' (B : Set ℚ)) := by
  have z : ∀ p : ℚ[X], p ≠ 0 → p.natDegree = 0 → ∀ A : Finset ℚ, ∃ B : Finset ℚ, by_R ({c : Ω | aeval c p = 0} ∪ (↑) '' (A : Set ℚ)) ((↑) '' (B : Set ℚ)) := fun p n h A =>
    ⟨A, by_lin 0 1 one_ne_zero fun c o => by
      rw [eq_C_of_natDegree_eq_zero h] at o n
      simpa using o.resolve_left (by simpa using n)⟩
  induction d with
  | zero => exact fun p n h => z p n (Nat.le_zero.1 h)
  | succ d ih =>
    intro p n h A
    by_cases h0 : p.natDegree = 0
    · exact z p n h0 A
    have n' : derivative p ≠ 0 := fun e => h0 (derivative_eq_zero.1 e)
    have := (AdjoinRoot.powerBasis n').finite
    let y := aeval (AdjoinRoot.root (derivative p)) p
    obtain ⟨B, hB⟩ := ih (minpoly ℚ y) (by
      cases subsingleton_or_nontrivial (AdjoinRoot (derivative p))
      · rw [minpoly.subsingleton]; exact one_ne_zero
      · exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral y)) ((minpoly.natDegree_le y).trans (by
      rw [(AdjoinRoot.powerBasis n').finrank, AdjoinRoot.powerBasis_dim]
      have := natDegree_derivative_lt h0
      omega)) (insert 0 (A.image p.eval))
    refine ⟨B, by_tr ⟨p, h0, ?_⟩ hB⟩
    rintro c ((o | ⟨a, m, rfl⟩) | o)
    · exact .inr ⟨0, by simp, Rat.cast_zero.trans (Eq.symm o)⟩
    · exact .inr ⟨p.eval a, by simpa using .inr ⟨a, m, rfl⟩, (aeval_algebraMap_apply_eq_algebraMap_eval a p).symm⟩
    · have := congrArg (AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ Ω) c o) (minpoly.aeval ℚ y)
      rw [← aeval_algHom_apply, ← aeval_algHom_apply, map_zero, AdjoinRoot.liftAlgHom_root _ (Algebra.ofId ℚ Ω) c o] at this
      exact .inl this
theorem by_num (d : ℕ) : ∀ B : Finset ℚ, B.card ≤ d → by_R ((↑) '' (B : Set ℚ) : Set Ω) {0, 1} := by
  induction d with
  | zero => exact fun B h => by_lin 0 1 one_ne_zero (by simp [Finset.card_eq_zero.1 (Nat.le_zero.1 h)])
  | succ d ih =>
    intro B h
    rcases B.eq_empty_or_nonempty with rfl | ne
    · exact ih _ (by simp)
    obtain ⟨a, ha, a1⟩ := B.exists_min_image id ne
    obtain ⟨c, hc, c1⟩ := B.exists_max_image id ne
    by_cases e : ∀ b ∈ B, b = a ∨ b = c
    · by_cases ac : c - a = 0
      · refine by_lin a 1 one_ne_zero ?_
        rintro _ ⟨b, m, rfl⟩
        rcases e b m with rfl | rfl <;> simp [sub_eq_zero.1 ac]
      · refine by_lin a _ (inv_ne_zero ac) ?_
        rintro _ ⟨b, m, rfl⟩
        rcases e b m with rfl | rfl
        · simp
        · exact .inr (show _ = (1 : Ω) by exact_mod_cast inv_mul_cancel₀ ac)
    push Not at e
    obtain ⟨b, hb, e1, e2⟩ := e
    have l1 : 0 < b - a := sub_pos.2 (e1.symm.lt_of_le (a1 b hb))
    have l2 : 0 < c - b := sub_pos.2 (e2.lt_of_le (c1 b hb))
    obtain ⟨m, hm⟩ := Int.eq_succ_of_zero_lt (Rat.num_pos.2 (div_pos l1 l2))
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero ((b - a) / (c - b)).den_ne_zero
    have r := ((b - a) / (c - b)).mul_den_eq_num
    rw [hm, hn, div_mul_eq_mul_div, div_eq_iff l2.ne'] at r
    let f : ℚ[X] := (X - C a) ^ (m + 1) * (X - C c) ^ (n + 1)
    refine by_tr ⟨f, ?_, fun x o => ?_⟩ (ih (B.image f.eval) (Nat.le_of_lt_succ ((Finset.card_image_le.lt_of_ne fun k => ?_).trans_le h)))
    · rw [((monic_X_sub_C a).pow _).natDegree_mul ((monic_X_sub_C c).pow _)]
      simp
    · obtain ⟨y, k, rfl⟩ : x ∈ ((↑) '' (B : Set ℚ) : Set Ω) := o.elim id fun o => by
        have r' := congrArg ((↑) : ℚ → Ω) r
        push_cast at r'
        have : (x - a) ^ m * (x - c) ^ n * (((m + n + 2 : ℕ) : Ω) * (x - b)) = 0 := by
          simp only [f, derivative_mul, derivative_X_sub_C_pow, map_add, map_mul, map_pow, map_sub, aeval_X, aeval_C, eq_ratCast, Nat.add_sub_cancel] at o
          push_cast at o ⊢
          linear_combination o - (x - a) ^ m * (x - c) ^ n * r'
        simp only [mul_eq_zero, pow_eq_zero_iff', sub_eq_zero, Nat.cast_eq_zero] at this
        rcases this with (k | k) | k | k
        exacts [⟨a, ha, k.1.symm⟩, ⟨c, hc, k.1.symm⟩, by omega, ⟨b, hb, k.symm⟩]
      exact ⟨f.eval y, Finset.mem_image_of_mem _ k, (aeval_algebraMap_apply_eq_algebraMap_eval y f).symm⟩
    · have := Finset.card_image_iff.1 k ha hc (by simp [f])
      linarith
theorem by_holds : ThreePointBranchedMap := by
  intro K Ω _ _ _ _ _ t a _ ha
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  replace ha : IsAlgebraic ℚ a := ha.extendScalars Int.cast_injective
  obtain ⟨B, hB⟩ := by_deg (Ω := Ω) _ _ (minpoly.ne_zero ha.isIntegral) le_rfl {0, 1}
  obtain ⟨f, d, h⟩ := by_tr hB (by_num _ B le_rfl)
  obtain ⟨x, rfl⟩ : ∃ x, aeval x f = t := by
    obtain ⟨x, e⟩ := IsAlgClosed.exists_root (f.map (algebraMap ℚ Ω) - C t) fun e => d (by simpa using natDegree_eq_of_degree_eq_some (n := 0) e)
    exact ⟨x, by simpa [sub_eq_zero] using e⟩
  refine ⟨x, aeval_map_algebraMap K x f ▸ algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ _), fun V v ht => ?_⟩
  have al : ∀ c, IsAlgebraic ℚ c → c ∈ V := fun c o => v.2 c (o.tower_top K)
  have un : ∀ c : ℚ, c ≠ 0 → V.valuation (algebraMap ℚ Ω c) = 1 := fun c o => valuation_eq_one_of_valuation_mul_eq_one V (al _ (isAlgebraic_algebraMap c)) (al _ (isAlgebraic_algebraMap c⁻¹)) (by rw [← map_mul, mul_inv_cancel₀ o, map_one, map_one])
  have tV : aeval x f ∈ V := by
    by_contra n
    rw [← V.valuation_le_one_iff, not_le] at n
    rw [map_mul, V.valuation.map_sub_eq_of_lt_right (by simpa using n)] at ht
    exact (one_lt_mul'' n n).ne' ht
  let ι : ℚ →+* V := (algebraMap ℚ Ω).codRestrict V fun c => al _ (isAlgebraic_algebraMap c)
  have ev : ∀ (g : ℚ[X]) (y : Ω), aeval y (g.map ι) = aeval y g := fun g y => eval₂_map _ _ _
  have ev' : ∀ (g : ℚ[X]) (y : V), ((g.map ι).eval y).1 = aeval y.1 g := fun g y => (aeval_algebraMap_apply_eq_algebraMap_eval y _).symm.trans (ev g _)
  have f0 : f ≠ 0 := by rintro rfl; simp at d
  have xV : x ∈ V := (fun ⟨y, e⟩ => (show y.1 = x from e) ▸ y.2) ((IsIntegrallyClosed.isIntegral_iff (R := V) (K := Ω) (x := x)).1 (IsIntegral.of_aeval_monic ((monic_mul_leadingCoeff_inv f0).map ι)
    (by rwa [natDegree_map, natDegree_mul_leadingCoeff_inv _ f0]) (by
      rw [ev, map_mul, aeval_C]
      exact isIntegral_algebraMap (R := V) (x := ⟨_, mul_mem tV (al _ (isAlgebraic_algebraMap _))⟩))))
  have key : ∀ c, IsAlgebraic ℚ c → aeval c f ∈ ({0, 1} : Set Ω) → V.valuation (x - c) = 1 := fun c o m => by
    obtain ⟨k, e⟩ := sub_dvd_eval_sub (⟨x, xV⟩ : V) ⟨c, al c o⟩ ((f * (1 - f)).map ι)
    replace e := congrArg Subtype.val e
    have z : aeval c (f * (1 - f)) = 0 := by rcases m with m | m <;> simp [Set.mem_singleton_iff.1 m]
    rw [AddSubgroupClass.coe_sub, ev', ev', z, sub_zero, map_mul, map_sub, map_one] at e
    exact valuation_eq_one_of_valuation_mul_eq_one V (sub_mem xV (al c o)) k.2 (e ▸ ht :)
  refine ⟨by simpa using key 0 isAlgebraic_zero (h _ (.inl (.inr ⟨0, by simp⟩))), V.valuation.map_sub_swap _ _ ▸ key 1 isAlgebraic_one (h _ (.inl (.inr ⟨1, by simp⟩))),
    key a ha (h _ (.inl (.inl (minpoly.aeval ℚ a)))), fun s hs => ?_⟩
  have n' : derivative f ≠ 0 := fun e => d (derivative_eq_zero.1 e)
  have du : V.valuation (aeval x (derivative f)) = 1 := by
    rw [(IsAlgClosed.splits _).aeval_eq_prod_aroots, map_mul, un _ (leadingCoeff_ne_zero.2 n'), one_mul, map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun _ m => ?_
    obtain ⟨c, o, rfl⟩ := Multiset.mem_map.1 m
    exact key c ⟨_, n', (mem_aroots.1 o).2⟩ (h _ (.inr (mem_aroots.1 o).2))
  have lt := hs x xV
  obtain ⟨k, e⟩ := (f.map ι).binomExpansion ⟨x, xV⟩ ⟨s x - x, (V.valuation_le_one_iff _).1 lt.le⟩
  replace e := congrArg Subtype.val e
  have st : aeval (s x) f = aeval x f := (aeval_algHom_apply (s.toRingEquiv.toRingHom.toRatAlgHom) x f).trans (s.commutes ⟨_, mem_adjoin_simple_self K _⟩)
  rw [derivative_map] at e
  push_cast at e
  rw [ev', ev', ev'] at e
  push_cast at e
  rw [add_sub_cancel, st] at e
  by_contra n
  have : aeval x (derivative f) = -(k * (s x - x)) := mul_right_cancel₀ (sub_ne_zero.2 n) (by linear_combination -e)
  rw [this, Valuation.map_neg, map_mul] at du
  exact ((mul_le_of_le_one_left' (V.valuation_le_one k)).trans_lt lt).ne du
end ProPGrothendieck.HyperbolicCurves
