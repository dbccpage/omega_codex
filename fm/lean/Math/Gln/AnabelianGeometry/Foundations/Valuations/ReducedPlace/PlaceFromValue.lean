import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReducedPlace.Statement
import Gln.AnabelianGeometry.Foundations.Curves.KummerChains.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.KummerRootOfUniformizer

noncomputable section

namespace PadicSections
namespace G
namespace ChainFieldPlaceByValue

theorem val_eval {k T : Type} [Field k] [Field T] (O : ValuationSubring T) (φ : k →+* T)
    (hφ : ∀ c : k, c ≠ 0 → O.valuation (φ c) = 1) (y : T) (c : k)
    (hy : O.valuation (y - φ c) < 1) (P : Polynomial k) (hP : P ≠ 0) :
    O.valuation (P.eval₂ φ y) = O.valuation (y - φ c) ^ (P.rootMultiplicity c) := by
  set m := P.rootMultiplicity c
  set P1 := P /ₘ (Polynomial.X - Polynomial.C c) ^ m
  have hdec : P = (Polynomial.X - Polynomial.C c) ^ m * P1 :=
    (Polynomial.pow_mul_divByMonic_rootMultiplicity_eq P c).symm
  have hP1 : P1.eval c ≠ 0 := Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero c hP
  have e1 : P.eval₂ φ y = (y - φ c) ^ m * P1.eval₂ φ y := by
    conv_lhs => rw [hdec]
    simp [Polynomial.eval₂_mul, Polynomial.eval₂_pow]
  have hu : O.valuation (P1.eval₂ φ y) = 1 := by
    have hφO : ∀ c : k, φ c ∈ O := fun c => by
      by_cases hc : c = 0
      · rw [hc, map_zero]; exact O.zero_mem
      · exact (O.valuation_le_one_iff _).1 (hφ c hc).le
    have hyO : y ∈ O := by
      have h1 : y = (y - φ c) + φ c := by ring
      rw [h1]
      exact O.add_mem _ _ ((O.valuation_le_one_iff _).1 hy.le) (hφO c)
    let φO : k →+* O := φ.codRestrict O.toSubring hφO
    let yO : O := ⟨y, hyO⟩
    obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub yO (φO c) (P1.map φO)
    have hcoe : ∀ x : O, (((P1.map φO).eval x : O) : T) = P1.eval₂ φ (x : T) := by
      intro x
      rw [Polynomial.eval_map]
      have := Polynomial.hom_eval₂ P1 φO O.subtype x
      have e : O.subtype.comp φO = φ := RingHom.ext fun _ => rfl
      rw [e] at this
      exact this
    have hq' : P1.eval₂ φ y - φ (P1.eval c) = (y - φ c) * (q : T) := by
      have := congrArg (fun x : O => (x : T)) hq
      simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul] at this
      rw [hcoe, hcoe] at this
      change P1.eval₂ φ y - P1.eval₂ φ (φ c) = (y - φ c) * (q : T) at this
      have e : P1.eval₂ φ (φ c) = φ (P1.eval c) := by
        rw [Polynomial.eval₂_at_apply]
      rw [e] at this
      exact this
    have hc1 := hφ _ hP1
    have hlt : O.valuation (P1.eval₂ φ y - φ (P1.eval c)) < O.valuation (φ (P1.eval c)) := by
      rw [hq', map_mul, hc1]
      calc O.valuation (y - φ c) * O.valuation (q : T) ≤ O.valuation (y - φ c) :=
            mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 q.2)
        _ < 1 := hy
    have e2 : P1.eval₂ φ y = φ (P1.eval c) + (P1.eval₂ φ y - φ (P1.eval c)) := by ring
    rw [e2, add_comm, Valuation.map_add_eq_of_lt_right _ hlt, hc1]
  rw [e1, map_mul, map_pow, hu, mul_one]

theorem mem_iff {k T : Type} [Field k] [Field T] (O : ValuationSubring T) (φ : k →+* T)
    (hφ : ∀ c : k, c ≠ 0 → O.valuation (φ c) = 1) (y : T) (c : k)
    (hy : O.valuation (y - φ c) < 1) (hy0 : y - φ c ≠ 0) (P Q : Polynomial k) (hP : P ≠ 0)
    (hQ : Q ≠ 0) :
    P.eval₂ φ y / Q.eval₂ φ y ∈ O ↔ Q.rootMultiplicity c ≤ P.rootMultiplicity c := by
  have hg0 : 0 < O.valuation (y - φ c) :=
    lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff _).2 hy0))
  rw [← O.valuation_le_one_iff, map_div₀, val_eval O φ hφ y c hy P hP, val_eval O φ hφ y c hy Q hQ,
    div_le_one₀ (pow_pos hg0 _)]
  exact pow_le_pow_iff_right_of_lt_one₀ hg0 hy

end ChainFieldPlaceByValue

open B GenusZeroSpecialisation HR MoebiusChainField in
theorem stableValueImpliesStableTrace_of (hC : NormalisedChainInTower) : StableValueImpliesStableTrace := by
  intro k _ _ l n a hl hl0 hn ha Wb s z Sz hz bb cb yb hne hyb h1 h2 x hx
  obtain ⟨hzM, -, -, -, hX, -, -⟩ := hC k l n a inferInstance hl hl0 hn ha z Sz hz
  have hst : ∀ c : k, algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) (algebraMap k (RatFunc k) c) =
      algebraMap k (AlgebraicClosure (RatFunc k)) c := fun c =>
    (IsScalarTower.algebraMap_apply k (RatFunc k) (AlgebraicClosure (RatFunc k)) c).symm
  set Y : AlgebraicClosure (RatFunc k) := (yb : AlgebraicClosure (RatFunc k)) with hYdef
  have hY0 : Y ≠ 0 := by rw [hyb]; exact one_div_ne_zero hne
  have hzY : z = algebraMap k _ bb + Y⁻¹ := by rw [hyb, one_div, inv_inv]; ring
  set F2 := IntermediateField.adjoin k {Y} with hF2
  have hzF : z ∈ F2 := by
    rw [hzY]
    exact add_mem (F2.algebraMap_mem bb) (inv_mem (IntermediateField.mem_adjoin_simple_self k Y))
  have hXF : algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) RatFunc.X ∈ F2 := by
    have hle : Subfield.closure (Set.range (algebraMap k (AlgebraicClosure (RatFunc k))) ∪ {z}) ≤
        F2.toSubfield := by
      rw [Subfield.closure_le]
      refine Set.union_subset ?_ ?_
      · rintro _ ⟨c, rfl⟩; exact F2.algebraMap_mem c
      · rintro _ rfl; exact hzF
    exact hle hX
  have hRat : ∀ f : RatFunc k, algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) f ∈ F2 := by
    have hpoly : ∀ p : Polynomial k,
        algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) (algebraMap (Polynomial k) (RatFunc k) p) ∈ F2 := by
      intro p
      induction p using Polynomial.induction_on with
      | C c => rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, hst]; exact F2.algebraMap_mem c
      | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
      | monomial m c _ =>
        rw [map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, ← RatFunc.algebraMap_eq_C, hst]
        exact mul_mem (F2.algebraMap_mem c) (pow_mem hXF _)
    intro f
    rw [← RatFunc.num_div_denom f, map_div₀]
    exact div_mem (hpoly _) (hpoly _)
  let F2' : IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k)) :=
    F2.toSubfield.toIntermediateField hRat
  have hle : IntermediateField.adjoin (RatFunc k) {z} ≤ F2' :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ rfl; exact hzF)
  have hxF : (x : AlgebraicClosure (RatFunc k)) ∈ F2 := hle hx
  obtain ⟨r, q, hrq⟩ := (IntermediateField.mem_adjoin_simple_iff k _).1 hxF
  let φ : k →+* MarkedLineTower l a := (algebraMap (RatFunc k) (MarkedLineTower l a)).comp (algebraMap k (RatFunc k))
  have hφc : ∀ c : k, ((φ c : MarkedLineTower l a) : AlgebraicClosure (RatFunc k)) = algebraMap k _ c := fun c => hst c
  have hcoe : ∀ p : Polynomial k, ((p.eval₂ φ yb : MarkedLineTower l a) : AlgebraicClosure (RatFunc k)) =
      Polynomial.aeval Y p := by
    intro p
    have := Polynomial.hom_eval₂ p φ (MarkedLineTower l a).val.toRingHom yb
    rw [Polynomial.aeval_def]
    have e : (MarkedLineTower l a).val.toRingHom.comp φ = algebraMap k (AlgebraicClosure (RatFunc k)) :=
      RingHom.ext hφc
    rw [e] at this
    exact this
  have hxe : x = r.eval₂ φ yb / q.eval₂ φ yb := by
    apply Subtype.ext
    rw [IntermediateField.coe_div, hcoe, hcoe]
    exact hrq
  have hsφ : (s : MarkedLineTower l a →+* MarkedLineTower l a).comp φ = φ := RingHom.ext fun c => s.commutes _
  have hsx : s x = r.eval₂ φ (s yb) / q.eval₂ φ (s yb) := by
    rw [hxe, map_div₀]
    have e1 := Polynomial.hom_eval₂ r φ (s : MarkedLineTower l a →+* MarkedLineTower l a) yb
    have e2 := Polynomial.hom_eval₂ q φ (s : MarkedLineTower l a →+* MarkedLineTower l a) yb
    rw [hsφ] at e1 e2
    simp only [RingHom.coe_coe] at e1 e2
    rw [e1, e2]
  have hφ1 : ∀ c : k, c ≠ 0 → Wb.1.valuation (φ c) = 1 := fun c hc => CanonicalGeneratorKummerRoot.const_val Wb c hc
  have hyc : yb - φ cb ≠ 0 := by
    intro h
    have hY : Y = algebraMap k _ cb := by
      rw [hYdef, ← hφc]; exact congrArg Subtype.val (sub_eq_zero.1 h)
    have hbot : F2 = ⊥ := by
      rw [hF2, IntermediateField.adjoin_simple_eq_bot_iff, hY]
      exact IntermediateField.algebraMap_mem _ _
    rw [hbot] at hXF
    obtain ⟨c', hc'⟩ := IntermediateField.mem_bot.1 hXF
    rw [← hst] at hc'
    have := (algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k))).injective hc'
    exact RatFunc.transcendental_X (this ▸ isAlgebraic_algebraMap c')
  have hsyc : s yb - φ cb ≠ 0 := by
    intro h
    apply hyc
    have : s yb = s (φ cb) := by rw [sub_eq_zero.1 h]; exact (s.commutes _).symm
    rw [s.injective this, sub_self]
  by_cases hq0 : q = 0
  · have hx0 : x = 0 := by rw [hxe, hq0]; simp
    rw [hx0, map_zero]
  by_cases hr0 : r = 0
  · have hx0 : x = 0 := by rw [hxe, hr0]; simp
    rw [hx0, map_zero]
  rw [hsx, hxe, ChainFieldPlaceByValue.mem_iff Wb.1 φ hφ1 (s yb) cb h2 hsyc r q hr0 hq0,
    ChainFieldPlaceByValue.mem_iff Wb.1 φ hφ1 yb cb h1 hyc r q hr0 hq0]

end G
end PadicSections
