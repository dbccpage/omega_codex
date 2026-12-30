import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ConductorInCovers.Ascent
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.ConductorDescent
open HE HR LocalFrobenius TwistingFormula ComapCoprimePartFixed FieldOfCover IntegralDerivations Characters₂ SeparableExtension RamificationIndexFormula NormOfDivisor ConductorAscent
variable {K : Type} [Field K] {l p : ℕ} [Fact l.Prime] {H U : Subgroup (GK K)} {s : ClosureValuationSubring K} {Z : ValuationSubringSet K} {χ : GK K → PadicAlgClosureIntegers₅ l} {n N N' e : ℕ}
  (k : LocalValuationFacts p K) (A : UniformizersAndApproximation K) (hH : IsOpenGaloisSubgroup₂ H) (hU : IsOpenGaloisSubgroup₂ U) (hl : U ≤ H) (hZ : Z.Finite)
include k A hH hU hl hZ
theorem exists_fixed_approximation_at_place (s : ClosureValuationSubring K) {a : Cl K} (ha : ProductFormulaTraceTheory.IsSeparableFixedBy U a) (M : ℕ) : ∃ z, ProductFormulaTraceTheory.IsSeparableFixedBy U z ∧ ∀ s' t, s' ≠ ⊤ → IsUniformizerFixedBy H s' t → below s' ∈ Z →
    s'.valuation (z - if mk U s' = mk U s then a else 0) < s'.valuation (t ^ M) := by
  have : ∀ s : ClosureValuationSubring K, ∃ t, ProductFormulaTraceTheory.IsSeparableFixedBy H t ∧ t ≠ 0 ∧ (s ≠ ⊤ → IsUniformizerFixedBy H s t) := fun s => by
    by_cases hs : s = ⊤
    · exact ⟨1, (fx _).2 (one_mem _), one_ne_zero, fun h => absurd hs h⟩
    obtain ⟨t, ht⟩ := (k.D H s hH hs).1
    exact ⟨t, ht.1, by simpa using ((k.L H hH).2 s hs t ht).1.ne', fun _ => ht⟩
  choose T T1 T2 T3 using this
  obtain ⟨z, h1, h2⟩ := (A U hU).2 Z hZ (fun o => if o = mk U s then a else 0) (fun o => T o.out ^ M) fun o =>
    ⟨(fx _).2 (by split_ifs; exacts [(fx _).1 ha, zero_mem _]), (fx _).2 (pow_mem ((fx _).1 (fixedBy_of_le hl (T1 _))) _), pow_ne_zero _ (T2 _)⟩
  refine ⟨z, h1, fun s' t u v w => (h2 s' u w).trans_eq ?_⟩
  obtain ⟨g, hg, e⟩ := (mk_eq (mk U s')).1 rfl
  rw [map_pow, map_pow, valuation_eq_of_uf v (uf_of_uf_act (hl hg) (e.symm ▸ T3 _ (out_ne u))), e]
variable [Fact p.Prime] [CharP K p] (hs : s ≠ ⊤) (hsZ : below s ∈ Z) (he : ee U s = e * ee H s) (hz : H.carrier ∩ InertiaOff₂ Z ⊆ U) (hχ : IsOpenKernelRepresentation H (InertiaOff₂ Z) (o1 χ))
  (hw : H.carrier ∩ WildInertiaOver p {below s} ⊆ U) (h : SymbolTrivialNearOne p U χ Z s (e * (n + 1)) N')
include hs hsZ he hz hχ hw h
theorem step {i : ℕ} (hi : n + 1 ≤ i) (ih : SymbolTrivialNearOne p H χ Z s (i + 1) N) : SymbolTrivialNearOne p H χ Z s i N := by
  intro y c hy o hc
  have := fi hU
  have := Fintype.ofFinite (H ⧸ U.subgroupOf H)
  have e0 : e ≠ 0 := left_ne_zero_of_mul (he ▸ (k.E U hU s hs).2.2.1)
  obtain ⟨⟨t, ht⟩, hD⟩ := k.D H s hH hs
  obtain ⟨-, -, -, hv⟩ := hD U hl e hU he
  have h0 := ((k.L H hH).2 s hs t ht).1
  have t0 : t ≠ 0 := by simpa using h0.ne'
  have ft : ∀ M : ℕ, ProductFormulaTraceTheory.IsSeparableFixedBy H (t ^ M) := fun M => (fx _).2 (pow_mem ((fx _).1 ht.1) M)
  obtain ⟨b, b1, b2, b3⟩ := tr0 k.E hU hl hs (tame k.E hH hU hs hw) ((fx _).2 (one_mem _)) ((fx _).2 (one_mem _)) one_ne_zero
  rw [mul_one, map_one] at b3
  obtain ⟨θ, θ1, θ2⟩ := exists_fixed_approximation_at_place k A hH hU hl hZ s b1 0
  have T1 := trc (ft 0) (pow_ne_zero _ t0) fun g hg => θ2 _ t (act_ne g hs) (uf_act_of_uf hg ht) (by rwa [below_act])
  have T2 := fixedBy_sum_cosets (H := H) θ1
  rw [pow_zero, map_one] at T1
  generalize ∑ q : H ⧸ U.subgroupOf H, ap q θ = T at T1 T2
  have T3 : s.valuation T = 1 := (Valuation.map_eq_of_sub_lt _ (T1.trans_eq b3.symm)).trans b3
  have T0 : T ≠ 0 := by rintro rfl; simp at T3
  have x1 : ProductFormulaTraceTheory.IsSeparableFixedBy H ((y - 1) / T) := (fx _).2 (div_mem (sub_mem ((fx _).1 hy) (one_mem _)) ((fx _).1 T2))
  have x2 : s.valuation ((y - 1) / T) ≤ s.valuation t ^ i := by
    have := hc s t hs ht hsZ
    rw [if_pos ((eqv H).refl s)] at this
    rwa [map_div₀, T3, div_one]
  have x3 := div_mul_cancel₀ (y - 1) T0
  generalize (y - 1) / T = x at x1 x2 x3
  have a1 : ProductFormulaTraceTheory.IsSeparableFixedBy U (x * b) := (fx _).2 (mul_mem ((fx _).1 (fixedBy_of_le hl x1)) ((fx _).1 b1))
  obtain ⟨z, z1, z2⟩ := exists_fixed_approximation_at_place k A hH hU hl hZ s a1 (i + N + N' + 1)
  have z3 := trc (ft _) (pow_ne_zero _ t0) fun g hg => z2 _ t (act_ne g hs) (uf_act_of_uf hg ht) (by rwa [below_act])
  have z4 : ∀ s' τ, s' ≠ ⊤ → IsUniformizerFixedBy H s' τ → below s' ∈ Z → s'.valuation z ≤ s'.valuation τ ^ if ∃ g ∈ U, act g s = s' then i else i + N + N' + 1 := fun s' τ u v w => by
    have := (z2 s' τ u v w).le
    simp only [eq_comm (a := mk U s'), mk_iff, map_pow] at this
    split_ifs at this ⊢ with j
    · obtain ⟨g, hg, rfl⟩ := j
      rw [← sub_add_cancel z (x * b)]
      refine Valuation.map_add_le _ (this.trans (pow_le_pow_right_of_le_one' v.2.1.le (by omega))) ?_
      rw [← zpow_natCast, alz, a1.2 _ (U.inv_mem hg), v.1.2 _ (H.inv_mem (hl hg)), valuation_eq_of_uf (uf_of_uf_act (hl hg) v) ht, zpow_natCast, map_mul]
      exact (mul_le_of_le_one_right' ((s.valuation_le_one_iff _).2 b2)).trans x2
    · rwa [sub_zero] at this
  have f1 : ProductFormulaTraceTheory.IsSeparableFixedBy U (1 + z) := (fx _).2 (add_mem (one_mem _) ((fx _).1 z1))
  have c1 : IsNearOneOver U Z s (e * (n + 1)) N' (1 + z) := fun s' τ u v w => by
    obtain ⟨t', ht'⟩ := (k.D H s' hH u).1
    rw [add_sub_cancel_left]
    refine (z4 s' t' u ht' w).trans ?_
    split_ifs with j
    · obtain ⟨g, hg, rfl⟩ := j
      rw [← map_pow, ← map_pow, ale, map_pow, map_pow, map_pow, map_pow, ht'.1.2 _ (H.inv_mem (hl hg)), v.1.2 _ (U.inv_mem hg), pow_mul,
        ← hv t' τ (uf_of_uf_act (hl hg) ht') (uf_of_uf_act hg v)]
      exact pow_le_pow_right_of_le_one' (uf_of_uf_act (hl hg) ht').2.1.le hi
    · exact (pow_le_pow_left' (v.2.2 _ (fixedBy_of_le hl ht'.1) ht'.2.1) _).trans (pow_le_pow_right_of_le_one' v.2.1.le (by omega))
  have u1 := valuation_eq_one_of_cn k hU c1 (Nat.mul_pos (Nat.pos_of_ne_zero e0) n.succ_pos)
  have n1 : 1 + z ≠ 0 := fun j => by simpa [j] using u1 s hs hsZ
  have w0 : ∏ q : H ⧸ U.subgroupOf H, ap q (1 + z) ≠ 0 := Finset.prod_ne_zero_iff.2 fun q _ => (_root_.map_ne_zero _).2 n1
  have w1 := fixedBy_prod_cosets (H := H) f1
  obtain ⟨c', o'⟩ := exists_isOrderFunction k hU f1 n1
  obtain ⟨d, od⟩ := exists_isOrderFunction k hH w1 w0
  have d1 := (nc k hH hU hl hz hχ f1 o' u1 od).symm.trans (h _ c' f1 o' c1)
  have w2 := fun s' τ u (v : IsUniformizerFixedBy H s' τ) w => valuation_prod_one_add_sub_le₂ s'.valuation Finset.univ (fun q : H ⧸ U.subgroupOf H => ap q z)
    (s'.valuation τ ^ if ∃ g ∈ H, act g s = s' then i else N + 1) (pow_le_one' v.2.1.le _) fun q => by
      have := z4 _ τ (act_ne q.out.1⁻¹ u) (uf_act_of_uf (H.inv_mem q.out.2) v) ((below_act _ s').symm ▸ w)
      rw [← zpow_natCast, alz, inv_inv, v.1.2 _ q.out.2, zpow_natCast] at this
      refine this.trans (pow_le_pow_right_of_le_one' v.2.1.le ?_)
      split_ifs with j j' j'
      · rfl
      · omega
      · exact absurd ((eqv H).trans (j'.imp fun g x => ⟨hl x.1, x.2⟩) ((eqv H).symm ⟨_, H.inv_mem q.out.2, rfl⟩)) j
      · omega
  simp only [show ∀ q : H ⧸ U.subgroupOf H, 1 + ap q z = ap q (1 + z) from fun q => by simp [ap]] at w2
  generalize ∏ q : H ⧸ U.subgroupOf H, ap q (1 + z) = w at *
  have u2 := valuation_eq_one_of_cn k hH (n := i) (N := N) (fun s' τ u v x => (w2 s' τ u v x).1) (by omega)
  have fw : ProductFormulaTraceTheory.IsSeparableFixedBy H (y - w) := (fx _).2 (sub_mem ((fx _).1 hy) ((fx _).1 w1))
  have w3 : s.valuation (y - w) ≤ s.valuation t ^ (i + 1) := sharp k hH hs ht fw (by
    have := (w2 s t hs ht hsZ).2
    rw [if_pos ((eqv H).refl s), ← pow_add] at this
    rw [Finset.sum_congr (f := fun q : H ⧸ U.subgroupOf H => ap q (x * b)) (g := fun q => x * ap q b) rfl fun q _ => by rw [ap, ap, map_mul, x1.2 _ q.out.2],
      ← Finset.mul_sum, map_pow] at z3
    have lt := fun j (hj : i < j) => pow_lt_pow_right_of_lt_one₀ h0 ht.2.1 hj
    have := s.valuation.map_sub_lt (s.valuation.map_sub_lt ((map_mul _ _ _).trans_lt (((mul_le_mul' x2 le_rfl).trans_lt
      (mul_lt_mul_of_pos_left T1 (pow_pos h0 i))).trans_eq (mul_one _))) (z3.trans (lt _ (by omega)))) (this.trans_lt (lt _ (by omega)))
    convert this using 2
    linear_combination -x3)
  have f2 : ProductFormulaTraceTheory.IsSeparableFixedBy H (y / w) := (fx _).2 (div_mem ((fx _).1 hy) ((fx _).1 w1))
  have o2 : IsOrderFunction H (y / w) (c - d) := ⟨by simp [o.1, od.1], fun s' τ u v => by
    rw [map_div₀, o.2 s' τ u v, od.2 s' τ u v, Pi.sub_apply, zpow_sub₀ ((k.L H hH).2 s' u τ v).1.ne']⟩
  have c2 : IsNearOneOver H Z s (i + 1) N (y / w) := fun s' τ u v x => by
    rw [div_sub_one w0, map_div₀, u2 s' u x, div_one]
    have a := hc s' τ u v x
    have a' := (w2 s' τ u v x).1
    split_ifs at a a' ⊢ with j
    · obtain ⟨g, hg, rfl⟩ := j
      rwa [← zpow_natCast, alz, fw.2 _ (H.inv_mem hg), v.1.2 _ (H.inv_mem hg), valuation_eq_of_uf (uf_of_uf_act hg v) ht, zpow_natCast]
    · simpa using s'.valuation.map_sub_le a a'
  rw [← sub_add_cancel c d, characterOfDivisor_add k hH hχ.1 (dv_of_od k hH f2 o2 (valuation_eq_one_of_cn k hH c2 (by omega))) (dv_of_od k hH w1 od u2), d1, ih _ _ f2 o2 c2, mul_one]
theorem down (R : ReciprocityOnCoversWithConductor l p K) : ∃ N, SymbolTrivialNearOne p H χ Z s (n + 1) N := by
  obtain ⟨N, hN⟩ := R H χ Z hH hZ hχ
  have : ∀ j, SymbolTrivialNearOne p H χ Z s (n + 1 + j) N → SymbolTrivialNearOne p H χ Z s (n + 1) N := fun j => by
    induction j with
    | zero => exact id
    | succ j ih => exact fun a => ih (step k A hH hU hl hZ hs hsZ he hz hχ hw h (Nat.le_add_right _ _) a)
  refine ⟨N, this N fun y c hy o hc => hN y c hy (ne_zero_of_isOrderFunction k hH o hs) o.1 fun s' t u v => ⟨o.2 s' t u v, fun w => ?_⟩⟩
  have := isNearOneOver_mono (n' := N + 1) hc (by omega) le_rfl s' t u v w
  rwa [ite_self, ← zpow_natCast] at this
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.ConductorDescent
