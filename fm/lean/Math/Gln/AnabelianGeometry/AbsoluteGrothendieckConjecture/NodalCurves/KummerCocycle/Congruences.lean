import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.FractionalValuation

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [Algebra (Qb p) L] {O : ValuationSubring L}

theorem eq_cst (c : Qb p) : congruentToConstant O (algebraMap (Qb p) L c) c := by
  unfold congruentToConstant
  rw [sub_self, map_zero]
  exact zero_lt_one

theorem congruentToConstant_unique (hk : ∀ c : Qb p, algebraMap (Qb p) L c ∈ O) {x : L} {c d : Qb p} (hc : congruentToConstant O x c)
    (hd : congruentToConstant O x d) : c = d := by
  apply eq_of_congruentToConstant_algebraMap hk
  unfold congruentToConstant at *
  have : algebraMap (Qb p) L c - algebraMap (Qb p) L d =
      -(x - algebraMap (Qb p) L c) + (x - algebraMap (Qb p) L d) := by ring
  rw [this]
  exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) hd

theorem congruentToConstant_div (hk : ∀ c : Qb p, algebraMap (Qb p) L c ∈ O) {x y : L} {c d : Qb p} (hd : d ≠ 0)
    (hx : congruentToConstant O x c) (hy : congruentToConstant O y d) : congruentToConstant O (x / y) (c / d) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact congruentToConstant_mul hk hx (congruentToConstant_inv hk hd hy).2

theorem valuation_eq_one_of_pow₂ {z : L} {n : ℕ} (hn : n ≠ 0) (h : O.valuation (z ^ n) = 1) : O.valuation z = 1 := by
  rw [map_pow] at h
  exact (pow_eq_one_iff_of_nonneg zero_le hn).1 h

theorem exists_rootOfUnity_congruent_of_pow {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (V : Place (Qb p) M)
    {O : ValuationSubring (AlgebraicClosure M)} (hO : O.comap (algebraMap M (AlgebraicClosure M)) = V.1)
    {q : AlgebraicClosure M} {n : ℕ} (hn : n ≠ 0) (h : congruentToConstant O (q ^ n) (1 : Qb p)) :
    ∃ c : Qb p, c ^ n = 1 ∧ congruentToConstant O q c := by
  have hk := algebraMap_const_mem_of_comap_eq₂ V hO
  have hv := valuation_eq_one_of_pow₂ hn (congruentToConstant_valuation_eq_one hk one_ne_zero h)
  obtain ⟨c, -, hc⟩ := exists_ne_zero_congruentToConstant V hO hv
  exact ⟨c, congruentToConstant_unique hk (congruentToConstant_pow hk hc n) h, hc⟩

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
