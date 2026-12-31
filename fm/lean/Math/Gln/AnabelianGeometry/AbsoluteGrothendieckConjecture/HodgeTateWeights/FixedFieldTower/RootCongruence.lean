import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.FixedFieldTower.UnramifiedPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Statements

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.L0 Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime]
  {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M] {Ω : Type} [Field Ω] [Algebra M Ω]
  {D : Finset (Qb p)} {S : Finset (Place (Qb p) M)}

theorem exists_valuation_linearParameter_lt_one (V : Place (Qb p) M) (h : ¬ LiesOverInfty V) : ∃ c : Qb p, V.1.valuation (linearParameter M c) < 1 := by
  have h1 := (AbsoluteGrothendieck.ResiduesAndForms.C.Res.liesOverInfty_iff_holds V).not.1 h
  rw [not_not] at h1
  obtain ⟨q, hqm, hqi, hq⟩ := h1
  have hd : q.natDegree = 1 :=
    natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible (Qb p) hqi)
  have e := hqm.eq_X_add_C hd
  refine ⟨-q.coeff 0, ?_⟩
  rw [← liesOver_X_sub_C_iff_valuation_linearParameter_lt_one]
  have : X - C (-q.coeff 0) = q := by rw [e]; simp [sub_eq_add_neg]
  rw [this]
  exact hq

theorem linearParameter_sub (a c : Qb p) :
    linearParameter M a - algebraMap (Qb p) M (c - a) = linearParameter M c := by
  unfold linearParameter
  rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) M, RatFunc.algebraMap_eq_C, ← map_sub]
  congr 1
  rw [map_sub]
  ring

theorem exists_ne_zero_valuation_root_sub_const_lt_one (hL : CurveSurfaceGroup.IsBranchLocusOverLine D S) (V : Place (Qb p) M) (hV : V ∉ S) (a : Qb p) (ha : a ∈ D) (n : ℕ)
    (hn : 0 < n) (ζ : Qb p) (hζ : IsPrimitiveRoot ζ n) (r : Ω) (hr : r ^ n = algebraMap M Ω (linearParameter M a))
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap M Ω) = V.1) :
    ∃ b : Qb p, b ≠ 0 ∧ O.valuation (r - algebraMap M Ω (algebraMap (Qb p) M b)) < 1 := by
  set g : Qb p →+* Ω := (algebraMap M Ω).comp (algebraMap (Qb p) M) with hg
  have hinf : ¬ LiesOverInfty V := fun h => hV ((hL.2.1 V).2 (Or.inl h))
  have hla : ¬ LiesOver V (X - C a) := fun h => hV ((hL.2.1 V).2 (Or.inr ⟨a, ha, h⟩))
  obtain ⟨c, hc⟩ := exists_valuation_linearParameter_lt_one V hinf
  have hca : c ≠ a := by
    rintro rfl
    exact hla ((liesOver_X_sub_C_iff_valuation_linearParameter_lt_one V c).2 hc)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (c - a) hn
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hb
    exact hca (sub_eq_zero.1 hb.symm)
  have hcv : O.valuation (algebraMap M Ω (linearParameter M c)) < 1 := by
    rw [valuation_map_lt_one_iff_comap_valuation_lt_one, hO]
    exact hc
  have hζ' : IsPrimitiveRoot (g ζ) n := hζ.map_of_injective g.injective
  have hprod := congrArg (Polynomial.eval r) (X_pow_sub_C_eq_prod hζ' hn (a := g (c - a)) (α := g b)
    (by rw [← map_pow, hb]))
  rw [eval_sub, eval_pow, eval_X, eval_C, eval_prod] at hprod
  simp only [eval_sub, eval_X, eval_C] at hprod
  have hlhs : r ^ n - g (c - a) = algebraMap M Ω (linearParameter M c) := by
    rw [hr, ← linearParameter_sub a c, (algebraMap M Ω).map_sub]
    rfl
  rw [hlhs] at hprod
  by_contra hno
  push Not at hno
  have hall : ∀ i ∈ Finset.range n, 1 ≤ O.valuation (r - g ζ ^ i * g b) := fun i _ => by
    have := hno (ζ ^ i * b) (mul_ne_zero (pow_ne_zero _ (hζ.ne_zero hn.ne')) hb0)
    have e : g ζ ^ i * g b = algebraMap M Ω (algebraMap (Qb p) M (ζ ^ i * b)) := by
      rw [← map_pow, ← map_mul]; rfl
    rw [e]; exact this
  have h1 := Finset.one_le_prod' hall
  rw [← map_prod, ← hprod] at h1
  exact absurd hcv (not_lt.2 h1)

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
