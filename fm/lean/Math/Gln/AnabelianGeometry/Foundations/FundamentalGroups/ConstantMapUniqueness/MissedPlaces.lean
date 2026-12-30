import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.PowerRelationReduction

noncomputable section

namespace PadicSections
namespace G
namespace HitPointsOnLine

variable {p : ℕ} [Fact p.Prime]

local notation "LL" => HE.Cl (RatFunc (ZMod p))

theorem pow_prime_pow_mul_eq_self {z : LL} {n : ℕ} (h : z ^ (p ^ n) = z) : ∀ k : ℕ, z ^ (p ^ (n * k)) = z := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem kSub {x y : LL} (hx : x ∈ HE.kSet (K := RatFunc (ZMod p)) p)
    (hy : y ∈ HE.kSet (K := RatFunc (ZMod p)) p) : x - y ∈ HE.kSet (K := RatFunc (ZMod p)) p := by
  have : CharP LL p := charP_of_injective_algebraMap (algebraMap (ZMod p) LL).injective p
  obtain ⟨n, hn, hxn⟩ := hx
  obtain ⟨m, hm, hym⟩ := hy
  refine ⟨n * m, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [sub_pow_char_pow, pow_prime_pow_mul_eq_self hxn m, Nat.mul_comm, pow_prime_pow_mul_eq_self hym n]

theorem kInt {x : LL} (hx : x ∈ HE.kSet (K := RatFunc (ZMod p)) p) : IsIntegral ℤ x := by
  obtain ⟨n, hn, hxn⟩ := hx
  refine ⟨Polynomial.X ^ (p ^ n) - Polynomial.X, ?_, by simp [hxn]⟩
  apply Polynomial.monic_X_pow_sub
  refine Polynomial.degree_X_le.trans_lt ?_
  exact_mod_cast Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt

theorem kIntP {x : LL} (hx : x ∈ HE.kSet (K := RatFunc (ZMod p)) p) : IsIntegral (ZMod p) x :=
  (kInt hx).tower_top

theorem transcendental_ratFuncVariable : Transcendental (ZMod p) (HE.ratFuncVariableInClosure (F := ZMod p)) := by
  unfold HE.ratFuncVariableInClosure
  rw [transcendental_algebraMap_iff (algebraMap (RatFunc (ZMod p)) LL).injective]
  exact RatFunc.transcendental_X

theorem ratFuncVariable_not_isIntegral : ¬ IsIntegral ℤ (HE.ratFuncVariableInClosure (F := ZMod p)) := fun h =>
  transcendental_ratFuncVariable (h.tower_top (A := ZMod p)).isAlgebraic

theorem ratFuncVariable_sub_const_not_isIntegral {c : LL} (hc : c ∈ HE.kSet (K := RatFunc (ZMod p)) p) :
    ¬ IsIntegral ℤ (HE.ratFuncVariableInClosure (F := ZMod p) - c)⁻¹ := by
  intro h
  have h1 : IsAlgebraic (ZMod p) (HE.ratFuncVariableInClosure (F := ZMod p) - c)⁻¹ := (h.tower_top (A := ZMod p)).isAlgebraic
  have h2 : IsIntegral (ZMod p) (HE.ratFuncVariableInClosure (F := ZMod p) - c) := by
    have := h1.inv
    rw [inv_inv] at this
    exact this.isIntegral
  have h3 := h2.add (kIntP hc)
  rw [sub_add_cancel] at h3
  exact transcendental_ratFuncVariable h3.isAlgebraic

theorem pt {t : LL} (ht : ¬ IsIntegral ℤ t) :
    ∃ V : ValuationSubring LL, t ∉ V ∧ ∀ x, IsIntegral ℤ x → x ∈ V := by
  have hI : IsIntegrallyClosedIn (integralClosure ℤ LL).toSubring LL :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure ℤ LL) LL)
  have hxR : t ∉ (integralClosure ℤ LL).toSubring := fun h => ht h
  obtain ⟨V, hV, htV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxR
  exact ⟨V, htV, fun x hx => hV hx⟩

theorem ltOne {F : Type} [Field F] (V : ValuationSubring F) {y : F} (hy : y⁻¹ ∉ V) :
    V.valuation y < 1 := by
  rw [← V.valuation_le_one_iff, map_inv₀] at hy
  by_contra h
  exact hy (inv_le_one_of_one_le₀ (not_lt.1 h))

end HitPointsOnLine
end G
end PadicSections

namespace PadicSections
namespace G

theorem hitAtInfinityOrBothPoints_holds : HitAtInfinityOrBothPoints := by
  intro h2 _ _ _ _ p l _ hl hpl F K' _ _ _ _ _ hK th a hin _ c hc c0 hc0 hne
  have hzzK : HE.ratFuncVariableInClosure (F := ZMod p) ∈ HE.kz (F := ZMod p) p :=
    (HE.kz (F := ZMod p) p).algebraMap_mem RatFunc.X
  have hkK : ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, x ∈ HE.kz (F := ZMod p) p :=
    fun x hx => IntermediateField.subset_adjoin _ _ hx
  obtain ⟨Vc, hVc, hIc⟩ := HitPointsOnLine.pt (HitPointsOnLine.ratFuncVariable_sub_const_not_isIntegral hc)
  obtain ⟨Vd, hVd, hId⟩ := HitPointsOnLine.pt (HitPointsOnLine.ratFuncVariable_sub_const_not_isIntegral hc0)
  obtain ⟨Vi, hVi, hIi⟩ := HitPointsOnLine.pt (HitPointsOnLine.ratFuncVariable_not_isIntegral (p := p))
  let f := (HE.kz (F := ZMod p) p).val.toRingHom
  let uc : HE.kz (F := ZMod p) p := ⟨(HE.ratFuncVariableInClosure - c)⁻¹, inv_mem (sub_mem hzzK (hkK c hc))⟩
  let ud : HE.kz (F := ZMod p) p := ⟨(HE.ratFuncVariableInClosure - c0)⁻¹, inv_mem (sub_mem hzzK (hkK c0 hc0))⟩
  let uz : HE.kz (F := ZMod p) p := ⟨HE.ratFuncVariableInClosure, hzzK⟩
  have mc : uc ∉ Vc.comap f := by rw [ValuationSubring.mem_comap]; exact hVc
  have md : ud ∉ Vd.comap f := by rw [ValuationSubring.mem_comap]; exact hVd
  have mi : uz ∉ Vi.comap f := by rw [ValuationSubring.mem_comap]; exact hVi
  have tr : ∀ (V : ValuationSubring (HE.Cl (RatFunc (ZMod p)))) (W : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
      (u : HE.kz (F := ZMod p) p), u ∉ V.comap f → W.comap f = V.comap f → u.1 ∉ W := by
    intro V W u hu hW hm
    apply hu
    rw [← hW, ValuationSubring.mem_comap]
    exact hm
  have hcm : HE.ratFuncVariableInClosure - c ∈ Vc := (Vc.mem_or_inv_mem _).resolve_right hVc
  have hdm : HE.ratFuncVariableInClosure - c0 ∈ Vd := (Vd.mem_or_inv_mem _).resolve_right hVd
  have nCI : Vc.comap f ≠ Vi.comap f := by
    intro heq
    apply tr Vi Vc uz mi heq
    have := add_mem hcm (hIc c (HitPointsOnLine.kInt hc))
    simpa [uz] using this
  have nDI : Vd.comap f ≠ Vi.comap f := by
    intro heq
    apply tr Vi Vd uz mi heq
    have := add_mem hdm (hId c0 (HitPointsOnLine.kInt hc0))
    simpa [uz] using this
  have nCD : Vc.comap f ≠ Vd.comap f := by
    intro heq
    have hd : (HE.ratFuncVariableInClosure (F := ZMod p) - c0)⁻¹ ∉ Vc := tr Vd Vc ud md heq
    have v1 := HitPointsOnLine.ltOne Vc hVc
    have v2 := HitPointsOnLine.ltOne Vc hd
    have hdk : c0 - c ∈ HE.kSet (K := RatFunc (ZMod p)) p := HitPointsOnLine.kSub hc0 hc
    have hd0 : c0 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hinv : (c0 - c)⁻¹ ∈ Vc := hIc _ (HitPointsOnLine.kInt (ConstantMapPowerRelations.invMem hdk))
    have e : c0 - c = (HE.ratFuncVariableInClosure - c) - (HE.ratFuncVariableInClosure - c0) := by ring
    have v3 : Vc.valuation (c0 - c) < 1 := by
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt v1 v2)
    have v4 : Vc.valuation (c0 - c)⁻¹ ≤ 1 := (Vc.valuation_le_one_iff _).2 hinv
    have h1 : Vc.valuation (c0 - c) * Vc.valuation (c0 - c)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hd0, map_one]
    have : Vc.valuation (c0 - c) * Vc.valuation (c0 - c)⁻¹ ≤ Vc.valuation (c0 - c) := by
      exact mul_le_of_le_one_right' v4
    rw [h1] at this
    exact absurd v3 (not_lt.2 this)
  have nT : ∀ (V : ValuationSubring (HE.Cl (RatFunc (ZMod p)))) (u : HE.kz (F := ZMod p) p),
      u ∉ V.comap f → V.comap f ≠ ⊤ := by
    intro V u hu h
    apply hu
    rw [h]
    exact ValuationSubring.mem_top _
  have hS := h2 p l hl hpl F K' hK th a hin
  have hitAt : ∀ (V : ValuationSubring (HE.Cl (RatFunc (ZMod p)))) (e : HE.Cl (RatFunc (ZMod p)))
      (he : e ∈ HE.kz (F := ZMod p) p), e⁻¹ ∉ V → (∃ s W, IsInertialPair p th l s W ∧ W.comap f = V.comap f) →
      ∃ s W, IsInertialPair p th l s W ∧ W.valuation e < 1 := by
    rintro V e he hV ⟨s, W, hH, hW⟩
    refine ⟨s, W, hH, HitPointsOnLine.ltOne W ?_⟩
    exact tr V W ⟨e⁻¹, inv_mem he⟩ (by rw [ValuationSubring.mem_comap]; exact hV) hW
  by_cases hi : ∃ s W, IsInertialPair p th l s W ∧ W.comap f = Vi.comap f
  · left
    obtain ⟨s, W, hH, hW⟩ := hi
    refine ⟨s, W, hH, ?_⟩
    have hz : HE.ratFuncVariableInClosure (F := ZMod p) ∉ W := tr Vi W uz mi hW
    rw [← W.valuation_le_one_iff] at hz
    exact lt_of_not_ge hz
  · right
    constructor
    · by_cases hcH : ∃ s W, IsInertialPair p th l s W ∧ W.comap f = Vc.comap f
      · exact hitAt Vc _ (sub_mem hzzK (hkK c hc)) hVc hcH
      · exact absurd (hS ⟨nT Vc uc mc, hcH⟩ ⟨nT Vi uz mi, hi⟩) nCI
    · by_cases hdH : ∃ s W, IsInertialPair p th l s W ∧ W.comap f = Vd.comap f
      · exact hitAt Vd _ (sub_mem hzzK (hkK c0 hc0)) hVd hdH
      · exact absurd (hS ⟨nT Vd ud md, hdH⟩ ⟨nT Vi uz mi, hi⟩) nDI

end G
end PadicSections
