import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.SameDivisor

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace DivisorClassFunctionCount

open PadicSections.B PadicSections.G.PrincipalDivisorValuation PadicSections.G.FunctionsWithSameDivisor PadicSections.G.PuncturedLineFrobeniusOrbits

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem deg_add (D D' : HDiv ka K) : (D + D').deg = D.deg + D'.deg := by
  unfold HDiv.deg
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

theorem deg_sub (D D' : HDiv ka K) : (D - D').deg = D.deg - D'.deg := by
  unfold HDiv.deg
  exact Finsupp.sum_sub_index (fun _ _ _ => by ring)

def dv (hb : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) (a : K) : HDiv ka K :=
  if h : a ≠ 0 then (hb.2.2.2.2.1 a h).choose else 0

theorem isDivOf_principalDivisor₂ (hb : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {a : K} (ha : a ≠ 0) : IsDivOf ka K a (dv hb a) := by
  simp only [dv, dif_pos ha]; exact (hb.2.2.2.2.1 a ha).choose_spec

theorem div_const {c : ka} (hc : c ≠ 0) : IsDivOf ka K (algebraMap ka K c) 0 := by
  intro V t _
  rw [const_val hc V]; simp

def CongruentOneRiemannRochSet (S : Finset (HPlace ka K)) (D₀ : HDiv ka K) : Set K :=
  {a | a ≠ 0 ∧ InL D₀ a ∧ ∀ V ∈ S, V.1.valuation (a - 1) < 1}

variable (hb : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) {S : Finset (HPlace ka K)} {n : ℕ} {E : Finset (HDiv ka K)}
  (hE : IsEffectiveDivisorSetOfDegree S n E) {D₀ : HDiv ka K} (hD₀ : ∀ V ∈ D₀.support, V ∉ S) (hdeg : D₀.deg = (n : ℤ))
include hb hE hD₀ hdeg

theorem mem_fib {a : K} (ha : a ∈ CongruentOneRiemannRochSet S D₀) :
    D₀ + dv hb a ∈ E.filter (fun D => IsRayEquivalent S D D₀) := by
  rw [Finset.mem_filter]
  refine ⟨(hE _).2 ⟨?_, ?_, ?_⟩, ⟨a, ha.1, by simpa using isDivOf_principalDivisor₂ hb ha.1, ha.2.2⟩⟩
  · intro V
    have := (mem_riemannRoch_iff_of_isDivOf hb.1 (isDivOf_principalDivisor₂ hb ha.1) D₀).1 ha.2.1 V
    simpa using this
  · intro V hV
    have hVS : V ∉ S := by
      intro hS
      obtain ⟨t, ht⟩ := hb.1 V
      have h1 := (val_one_iff (isDivOf_principalDivisor₂ hb ha.1) ht).1 (val_one_of_near (ha.2.2 V hS))
      have h2 : D₀ V = 0 := by
        by_contra h; exact hD₀ V (Finsupp.mem_support_iff.2 h) hS
      exact (Finsupp.mem_support_iff.1 hV) (by simp [h1, h2])
    have := (hb.2.2.2.2.2.2.1 V).1
    exact ⟨hVS, by omega⟩
  · rw [deg_add, hdeg, hb.2.2.2.2.2.1 a (dv hb a) ha.1 (isDivOf_principalDivisor₂ hb ha.1)]; simp

omit hD₀ hdeg in
theorem exists_of_fib {D : HDiv ka K} (hD : D ∈ E.filter (fun D => IsRayEquivalent S D D₀)) :
    ∃ a ∈ CongruentOneRiemannRochSet S D₀, D₀ + dv hb a = D := by
  rw [Finset.mem_filter] at hD
  obtain ⟨hDE, a, ha0, hdiv, hnear⟩ := hD
  have e : dv hb a = D - D₀ := div_unique hb.1 (isDivOf_principalDivisor₂ hb ha0) hdiv
  refine ⟨a, ⟨ha0, (mem_riemannRoch_iff_of_isDivOf hb.1 hdiv D₀).2 fun V => ?_, hnear⟩, by rw [e]; abel⟩
  have := ((hE D).1 hDE).1 V
  simp only [Finsupp.sub_apply]; omega

omit hE hD₀ hdeg in
theorem eq_const_of {a b : K} (ha : a ∈ CongruentOneRiemannRochSet S D₀) (hb' : b ∈ CongruentOneRiemannRochSet S D₀)
    (h : D₀ + dv hb a = D₀ + dv hb b) : ∃ c : ka, a = algebraMap ka K c * b := by
  have h' : dv hb a = dv hb b := add_left_cancel h
  exact same_div hb hb'.1 (isDivOf_principalDivisor₂ hb ha.1) (h' ▸ isDivOf_principalDivisor₂ hb hb'.1)

omit hb hE hD₀ hdeg in
theorem eq_of_near {V : HPlace ka K} {a b : K} {c : ka} (e : a = algebraMap ka K c * b)
    (ha : V.1.valuation (a - 1) < 1) (hb1 : V.1.valuation (b - 1) < 1) : a = b := by
  by_cases hc : c = 1
  · rw [e, hc, map_one, one_mul]
  exfalso
  have hc' : c - 1 ≠ 0 := sub_ne_zero.2 hc
  have h1 := const_val (K := K) hc' V
  have e2 : algebraMap ka K (c - 1) = (a - 1) - algebraMap ka K c * (b - 1) := by
    rw [e, map_sub, map_one]; ring
  have h3 : V.1.valuation (algebraMap ka K c * (b - 1)) < 1 := by
    rw [map_mul]
    by_cases hc0 : c = 0
    · rw [hc0, map_zero, map_zero, zero_mul]; exact zero_lt_one
    · rw [const_val hc0 V, one_mul]; exact hb1
  rw [e2] at h1
  have := lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ha h3)
  rw [h1] at this
  exact lt_irrefl _ this

theorem card_ne (hS : S.Nonempty) :
    Nat.card (CongruentOneRiemannRochSet S D₀) = (E.filter (fun D => IsRayEquivalent S D D₀)).card := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_eq_of_bijective (fun a => ⟨D₀ + dv hb a.1, mem_fib hb hE hD₀ hdeg a.2⟩) ⟨?_, ?_⟩
  · rintro ⟨a, ha⟩ ⟨b, hb'⟩ h
    have h' : D₀ + dv hb a = D₀ + dv hb b := congrArg Subtype.val h
    obtain ⟨c, hc⟩ := eq_const_of hb ha hb' h'
    obtain ⟨V, hV⟩ := hS
    exact Subtype.ext (eq_of_near hc (ha.2.2 V hV) (hb'.2.2 V hV))
  · rintro ⟨D, hD⟩
    obtain ⟨a, ha, e⟩ := exists_of_fib hb hE hD
    exact ⟨⟨a, ha⟩, Subtype.ext e⟩

omit hE hD₀ hdeg in
theorem principalDivisor_const_mul {a : K} (ha : a ≠ 0) {c : ka} (hc : c ≠ 0) : dv hb (algebraMap ka K c * a) = dv hb a := by
  have h0 : algebraMap ka K c * a ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hc) ha
  have h := div_mul (div_const (K := K) hc) (isDivOf_principalDivisor₂ hb ha)
  rw [zero_add] at h
  exact div_unique hb.1 (isDivOf_principalDivisor₂ hb h0) h

omit hE hD₀ hdeg in
theorem mem_mul {a : K} (ha : a ∈ CongruentOneRiemannRochSet (∅ : Finset (HPlace ka K)) D₀) {c : ka} (hc : c ≠ 0) :
    algebraMap ka K c * a ∈ CongruentOneRiemannRochSet (∅ : Finset (HPlace ka K)) D₀ := by
  refine ⟨mul_ne_zero ((map_ne_zero _).2 hc) ha.1, ?_, by simp⟩
  have h := div_mul (div_const (K := K) hc) (isDivOf_principalDivisor₂ hb ha.1)
  refine (mem_riemannRoch_iff_of_isDivOf hb.1 h D₀).2 fun V => ?_
  have := (mem_riemannRoch_iff_of_isDivOf hb.1 (isDivOf_principalDivisor₂ hb ha.1) D₀).1 ha.2.1 V
  simpa using this

theorem card_empty (hS : S = ∅) :
    Nat.card (CongruentOneRiemannRochSet S D₀) = (E.filter (fun D => IsRayEquivalent S D D₀)).card * (Nat.card ka - 1) := by
  subst hS
  have sp := fun (D : (E.filter (fun D => IsRayEquivalent (∅ : Finset (HPlace ka K)) D D₀))) =>
    (exists_of_fib hb hE D.2).choose_spec
  rw [← Nat.card_eq_finsetCard, ← Nat.card_units, ← Nat.card_prod]
  symm
  refine Nat.card_eq_of_bijective
    (fun p => ⟨algebraMap ka K (p.2 : ka) * (exists_of_fib hb hE p.1.2).choose,
      mem_mul hb (sp p.1).1 p.2.ne_zero⟩) ⟨?_, ?_⟩
  · rintro ⟨D, c⟩ ⟨D', c'⟩ h
    have h' := congrArg Subtype.val h
    simp only at h'
    have hDD : D = D' := by
      apply Subtype.ext
      rw [← (sp D).2, ← (sp D').2, ← principalDivisor_const_mul hb (sp D).1.1 c.ne_zero,
        ← principalDivisor_const_mul hb (sp D').1.1 c'.ne_zero, h']
    subst hDD
    have hc := mul_right_cancel₀ (sp D).1.1 h'
    have : (c : ka) = c' := (algebraMap ka K).injective hc
    rw [Units.ext this]
  · rintro ⟨a, ha⟩
    let D : (E.filter (fun D => IsRayEquivalent (∅ : Finset (HPlace ka K)) D D₀)) :=
      ⟨D₀ + dv hb a, mem_fib hb hE hD₀ hdeg ha⟩
    obtain ⟨c, hc⟩ := eq_const_of hb ha (sp D).1 (by rw [(sp D).2])
    have hc0 : c ≠ 0 := by
      rintro rfl; apply ha.1; rw [hc, map_zero, zero_mul]
    exact ⟨⟨D, Units.mk0 c hc0⟩, Subtype.ext (by simp only [Units.val_mk0]; exact hc.symm)⟩

end DivisorClassFunctionCount
end G
end PadicSections
