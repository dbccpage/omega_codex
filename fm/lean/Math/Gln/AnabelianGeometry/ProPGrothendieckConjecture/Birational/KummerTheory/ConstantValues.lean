import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.RootFixingStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (W : ValuationSubring Ω)
variable (k) in
def constantValueSubmonoid : Submonoid Ω where
  carrier := {z | ∃ c ≠ 0, W.valuation z = W.valuation (algebraMap k Ω c)}
  one_mem' := ⟨1, one_ne_zero, by rw [map_one (algebraMap k Ω)]⟩
  mul_mem' := fun ⟨c, a, e⟩ ⟨d, b, f⟩ => ⟨c * d, mul_ne_zero a b, by simp only [map_mul, e, f]⟩
theorem ab_ne {z : Ω} (h : z ∈ constantValueSubmonoid k W) : W.valuation z ≠ 0 := by
  obtain ⟨c, a, e⟩ := h
  simpa [e] using a
theorem ab_ind {A : Type} [CommRing A] [Algebra A Ω] (hA : ∀ a ≠ 0, algebraMap A Ω a ∈ constantValueSubmonoid k W) {j : ℕ} {t : Fin j → Ω}
    (h : IsMulIndependentModulo t fun a => ∃ c, W.valuation a = W.valuation (algebraMap k Ω c)) : AlgebraicIndependent A t := by
  classical
  refine algebraicIndependent_iff.2 fun P e => by_contra fun o => ?_
  let f : (Fin j →₀ ℕ) → Ω := fun m => algebraMap A Ω (P.coeff m) * ∏ i, t i ^ m i
  have t0 (m : Fin j →₀ ℕ) : W.valuation (∏ i, t i ^ m i) ≠ 0 := (map_ne_zero _).2 (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (h.1 i))
  obtain ⟨m, a, b⟩ := P.support.exists_max_image (fun m => W.valuation (f m)) (MvPolynomial.support_nonempty.2 o)
  have c : W.valuation (∑ d ∈ P.support, f d) = W.valuation (f m) := W.valuation.map_sum_eq_of_lt a fun d u => by
    obtain ⟨u1, u2⟩ := Finset.mem_sdiff.1 u
    refine (b d u1).lt_of_ne fun v => u2 (Finset.mem_singleton.2 ?_)
    obtain ⟨x, x0, ex⟩ := hA _ (MvPolynomial.mem_support_iff.1 a)
    obtain ⟨y, y0, ey⟩ := hA _ (MvPolynomial.mem_support_iff.1 u1)
    have := h.2 (fun i => (d i : ℤ) - m i) ⟨x / y, by
      simp only [zpow_sub₀ (h.1 _), zpow_natCast, Finset.prod_div_distrib, map_div₀]
      rw [div_eq_div_iff (t0 m) (by simpa using y0), ← ex, ← ey, mul_comm, ← map_mul, ← map_mul]
      exact v⟩
    ext i
    exact_mod_cast sub_eq_zero.1 (congrFun this i)
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at e
  rw [show ∑ d ∈ P.support, f d = 0 from e, map_zero, map_mul] at c
  exact mul_ne_zero (ab_ne W (hA _ (MvPolynomial.mem_support_iff.1 a))) (t0 m) c.symm
theorem ab_pol [IsAlgClosed k] {s : Ω} (m : s ∈ W) (h : ∀ c, ¬ W.valuation (s - algebraMap k Ω c) < 1) {q : Polynomial k} (o : q ≠ 0) : Polynomial.aeval s q ∈ constantValueSubmonoid k W := by
  rw [(IsAlgClosed.splits q).eq_prod_roots, map_mul, map_multiset_prod, Multiset.map_map, Polynomial.aeval_C]
  refine mul_mem ⟨_, Polynomial.leadingCoeff_ne_zero.2 o, rfl⟩ (multiset_prod_mem _ fun z u => ?_)
  obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 u
  simp only [Function.comp, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  by_cases v : algebraMap k Ω c ∈ W
  · exact ⟨1, one_ne_zero, by simpa using le_antisymm ((W.valuation_le_one_iff _).2 (sub_mem m v)) (not_lt.1 (h c))⟩
  · exact ⟨c, fun e => v (by simp [e]), W.valuation.map_sub_eq_of_lt_right (((W.valuation_le_one_iff _).2 m).trans_lt (not_le.1 (mt (W.valuation_le_one_iff _).1 v)))⟩
theorem ab_holds : ValuationIndependenceStatement := by
  intro k Ω _ _ _ _ W j t h
  refine ⟨ab_ind W (fun a o => ⟨a, o, rfl⟩) h, fun s m hs => ?_⟩
  have a : AlgebraicIndependent k fun _ : Unit => s := algebraicIndependent_unique_type_iff.2 fun ⟨q, o, e⟩ => ab_ne W (ab_pol W m hs o) (by rw [e, map_zero])
  have b : AlgebraicIndependent (Algebra.adjoin k (Set.range fun _ : Unit => s)) t := ab_ind W (fun ⟨z, u⟩ o => by
    have u' := u
    rw [Set.range_const, Algebra.adjoin_singleton_eq_range_aeval] at u'
    obtain ⟨q, rfl⟩ := u'
    exact ab_pol W m hs fun e => o (Subtype.ext (by simp [e]))) h
  have c := (AlgebraicIndependent.sumElim_iff.2 ⟨a, b⟩).comp (Fin.cons (.inr ()) .inl : Fin (j + 1) → Fin j ⊕ Unit) (Fin.cons_injective_iff.2 ⟨by simp, Sum.inl_injective⟩)
  convert c using 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i
end ProPGrothendieck.Birational₂
