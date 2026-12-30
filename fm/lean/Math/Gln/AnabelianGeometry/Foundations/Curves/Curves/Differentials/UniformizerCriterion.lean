import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.FormsResiduesStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

namespace PadicSections
namespace V

open B

section

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def MemLocalizedPrincipalIdeal (V : HPlace k F) (A : Subalgebra k F) (u z : F) : Prop :=
  ∃ S ∈ A, V.1.valuation S = 1 ∧ ∃ T ∈ A, z * S = u * T

variable {V : HPlace k F} {A : Subalgebra k F} {u : F}

theorem memLocalizedPrincipalIdeal_zero : MemLocalizedPrincipalIdeal V A u 0 :=
  ⟨1, A.one_mem, map_one _, 0, A.zero_mem, by simp⟩

theorem memLocalizedPrincipalIdeal_self : MemLocalizedPrincipalIdeal V A u u :=
  ⟨1, A.one_mem, map_one _, 1, A.one_mem, rfl⟩

theorem memLocalizedPrincipalIdeal_add {z₁ z₂ : F} (h₁ : MemLocalizedPrincipalIdeal V A u z₁) (h₂ : MemLocalizedPrincipalIdeal V A u z₂) :
    MemLocalizedPrincipalIdeal V A u (z₁ + z₂) := by
  obtain ⟨S₁, hS₁, hv₁, T₁, hT₁, e₁⟩ := h₁
  obtain ⟨S₂, hS₂, hv₂, T₂, hT₂, e₂⟩ := h₂
  refine ⟨S₁ * S₂, A.mul_mem hS₁ hS₂, by rw [map_mul, hv₁, hv₂, one_mul], T₁ * S₂ + T₂ * S₁,
    A.add_mem (A.mul_mem hT₁ hS₂) (A.mul_mem hT₂ hS₁), ?_⟩
  linear_combination S₂ * e₁ + S₁ * e₂

theorem memLocalizedPrincipalIdeal_neg {z : F} (h : MemLocalizedPrincipalIdeal V A u z) : MemLocalizedPrincipalIdeal V A u (-z) := by
  obtain ⟨S, hS, hv, T, hT, e⟩ := h
  exact ⟨S, hS, hv, -T, A.neg_mem hT, by linear_combination -e⟩

theorem memLocalizedPrincipalIdeal_mul {z a : F} (h : MemLocalizedPrincipalIdeal V A u z) (ha : a ∈ A) : MemLocalizedPrincipalIdeal V A u (z * a) := by
  obtain ⟨S, hS, hv, T, hT, e⟩ := h
  exact ⟨S, hS, hv, T * a, A.mul_mem hT ha, by linear_combination a * e⟩

theorem memLocalizedPrincipalIdeal_cancel {z a : F} (h : MemLocalizedPrincipalIdeal V A u (z * a)) (ha : a ∈ A)
    (hv : V.1.valuation a = 1) : MemLocalizedPrincipalIdeal V A u z := by
  obtain ⟨S, hS, hvS, T, hT, e⟩ := h
  exact ⟨a * S, A.mul_mem ha hS, by rw [map_mul, hv, hvS, one_mul], T, hT,
    by linear_combination e⟩

theorem memLocalizedPrincipalIdeal_sum {ι : Type} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, MemLocalizedPrincipalIdeal V A u (f i)) :
    MemLocalizedPrincipalIdeal V A u (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact memLocalizedPrincipalIdeal_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact memLocalizedPrincipalIdeal_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end

end V
end PadicSections

namespace PadicSections
namespace V

open B

section

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_sub_const_memLocalizedPrincipalIdeal {V : HPlace k F} {H : Set F} {u : F}
    (hgen : ∀ h ∈ H, ∃ c : k, MemLocalizedPrincipalIdeal V (Algebra.adjoin k H) u (h - algebraMap k F c)) :
    ∀ z ∈ Algebra.adjoin k H, ∃ c : k, MemLocalizedPrincipalIdeal V (Algebra.adjoin k H) u (z - algebraMap k F c) := by
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact hgen x hx
  | algebraMap r => exact ⟨r, by rw [sub_self]; exact memLocalizedPrincipalIdeal_zero⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨c₁, h₁⟩ := ihx
    obtain ⟨c₂, h₂⟩ := ihy
    refine ⟨c₁ + c₂, ?_⟩
    have e : x + y - algebraMap k F (c₁ + c₂) =
        (x - algebraMap k F c₁) + (y - algebraMap k F c₂) := by rw [map_add]; ring
    rw [e]; exact memLocalizedPrincipalIdeal_add h₁ h₂
  | mul x y hx hy ihx ihy =>
    obtain ⟨c₁, h₁⟩ := ihx
    obtain ⟨c₂, h₂⟩ := ihy
    refine ⟨c₁ * c₂, ?_⟩
    have e : x * y - algebraMap k F (c₁ * c₂) =
        (x - algebraMap k F c₁) * y + (y - algebraMap k F c₂) * algebraMap k F c₁ := by
      rw [map_mul]; ring
    rw [e]
    exact memLocalizedPrincipalIdeal_add (memLocalizedPrincipalIdeal_mul h₁ hy) (memLocalizedPrincipalIdeal_mul h₂ (Subalgebra.algebraMap_mem _ c₁))

theorem valuation_pos_of_isUnif₁₁ {V : HPlace k F} {t : F} (ht : IsUnif V t) : 0 < V.1.valuation t :=
  zero_lt_iff.2 (Voc_unif_ne_zero V ht)

theorem exists_valuation_eq_valuation_pow {V : HPlace k F} {A : Subalgebra k F} (hA : ∀ z ∈ A, z ∈ V.1) {u : F}
    (hu : V.1.valuation u < 1) (hu0 : u ≠ 0) {t : F} (ht : IsUnif V t)
    (hdiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (hdec : ∀ z ∈ A, ∃ c : k, MemLocalizedPrincipalIdeal V A u (z - algebraMap k F c)) :
    ∀ N : ℕ, ∀ z ∈ A, z ≠ 0 → V.1.valuation z = V.1.valuation t ^ (N : ℤ) →
      ∃ m : ℕ, V.1.valuation z = V.1.valuation u ^ m := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro z hz hz0 hvz
  by_cases h1 : V.1.valuation z = 1
  · exact ⟨0, by rw [h1, pow_zero]⟩
  have hlt : V.1.valuation z < 1 :=
    lt_of_le_of_ne ((V.1.valuation_le_one_iff _).2 (hA z hz)) h1
  obtain ⟨c, S, hS, hvS, T, hT, e⟩ := hdec z hz
  have hTle : V.1.valuation T ≤ 1 := (V.1.valuation_le_one_iff _).2 (hA T hT)
  have hc : c = 0 := by
    by_contra hc
    have hvc : V.1.valuation (algebraMap k F c) = 1 := CPDeg1_vconst V hc
    have h2 : V.1.valuation (z - algebraMap k F c) = 1 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by rw [hvc]; exact hlt), hvc]
    have h3 := congrArg V.1.valuation e
    rw [map_mul, map_mul, h2, hvS, one_mul] at h3
    have h4 : V.1.valuation u * V.1.valuation T ≤ V.1.valuation u := mul_le_of_le_one_right' hTle
    exact absurd (h3.le.trans h4) (not_le.2 hu)
  subst hc
  rw [map_zero, sub_zero] at e
  have hS0 : S ≠ 0 := fun h => by rw [h, map_zero] at hvS; exact zero_ne_one hvS
  have hT0 : T ≠ 0 := by
    intro h; rw [h, mul_zero] at e; exact mul_ne_zero hz0 hS0 e
  obtain ⟨Du, hDu⟩ := hdiv u hu0
  obtain ⟨DT, hDT⟩ := hdiv T hT0
  have hvu := hDu V t ht
  have hvT := hDT V t ht
  have h3 := congrArg V.1.valuation e
  rw [map_mul, map_mul, hvS, mul_one, hvz, hvu, hvT,
    ← zpow_add₀ (Voc_unif_ne_zero V ht)] at h3
  have hN := zpow_right_injective₀ (valuation_pos_of_isUnif₁₁ ht) ht.1.ne h3
  have hu1 : 1 ≤ Du V := by
    by_contra hneg
    have : V.1.valuation t ^ (0 : ℤ) ≤ V.1.valuation t ^ Du V :=
      (zpow_le_zpow_iff_right_of_lt_one₀ (valuation_pos_of_isUnif₁₁ ht) ht.1).2 (by omega)
    rw [zpow_zero, ← hvu] at this
    exact absurd hu (not_lt.2 this)
  have hT1 : 0 ≤ DT V := by
    have : V.1.valuation t ^ DT V ≤ V.1.valuation t ^ (0 : ℤ) := by rw [zpow_zero, ← hvT]; exact hTle
    exact (zpow_le_zpow_iff_right_of_lt_one₀ (valuation_pos_of_isUnif₁₁ ht) ht.1).1 this
  obtain ⟨m, hm⟩ := ih (DT V).toNat (by omega) T hT hT0 (by rw [hvT]; congr 1; omega)
  refine ⟨m + 1, ?_⟩
  have h5 := congrArg V.1.valuation e
  rw [map_mul, map_mul, hvS, mul_one, hm] at h5
  rw [h5, pow_succ']

end

end V
end PadicSections

namespace PadicSections
namespace V

open B

section

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem isUnif_of_local_criterion {V : HPlace k F} {H : Set F} (hreg : ∀ h ∈ H, h ∈ V.1) {u : F}
    (hu : V.1.valuation u < 1) (hu0 : u ≠ 0)
    (hfrac : ∀ f : F, ∃ r ∈ Algebra.adjoin k H, ∃ s ∈ Algebra.adjoin k H, f = r / s)
    (hgen : ∀ h ∈ H, ∃ c : k, MemLocalizedPrincipalIdeal V (Algebra.adjoin k H) u (h - algebraMap k F c))
    (hdiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) {t : F} (ht : IsUnif V t) :
    IsUnif V u := by
  have hA : ∀ z ∈ Algebra.adjoin k H, z ∈ V.1 := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx => exact hreg x hx
    | algebraMap r => exact V.2.1 r
    | add x y _ _ ihx ihy => exact V.1.add_mem _ _ ihx ihy
    | mul x y _ _ ihx ihy => exact V.1.mul_mem _ _ ihx ihy
  have hP := exists_valuation_eq_valuation_pow hA hu hu0 ht hdiv (exists_sub_const_memLocalizedPrincipalIdeal hgen)
  have hall : ∀ z ∈ Algebra.adjoin k H, z ≠ 0 → ∃ m : ℕ, V.1.valuation z = V.1.valuation u ^ m := by
    intro z hz hz0
    obtain ⟨D, hD⟩ := hdiv z hz0
    have hvz := hD V t ht
    have h0 : 0 ≤ D V := by
      have : V.1.valuation t ^ D V ≤ V.1.valuation t ^ (0 : ℤ) := by
        rw [zpow_zero, ← hvz]; exact (V.1.valuation_le_one_iff _).2 (hA z hz)
      exact (zpow_le_zpow_iff_right_of_lt_one₀ (valuation_pos_of_isUnif₁₁ ht) ht.1).1 this
    exact hP (D V).toNat z hz hz0 (by rw [hvz]; congr 1; omega)
  have ht0 : t ≠ 0 := fun h => Voc_unif_ne_zero V ht (by rw [h, map_zero])
  obtain ⟨r, hr, s, hs, hrs⟩ := hfrac t
  have hs0 : s ≠ 0 := by intro h; rw [h, div_zero] at hrs; exact ht0 hrs
  have hr0 : r ≠ 0 := by intro h; rw [h, zero_div] at hrs; exact ht0 hrs
  obtain ⟨m₁, hm₁⟩ := hall r hr hr0
  obtain ⟨m₂, hm₂⟩ := hall s hs hs0
  have hu0' : V.1.valuation u ≠ 0 := (Valuation.ne_zero_iff _).2 hu0
  have hupos : 0 < V.1.valuation u := zero_lt_iff.2 hu0'
  have hvt : V.1.valuation t = V.1.valuation u ^ ((m₁ : ℤ) - m₂) := by
    rw [hrs, map_div₀, hm₁, hm₂, zpow_sub₀ hu0', zpow_natCast, zpow_natCast]
  have hj : 1 ≤ (m₁ : ℤ) - m₂ := by
    by_contra hneg
    have : V.1.valuation u ^ (0 : ℤ) ≤ V.1.valuation u ^ ((m₁ : ℤ) - m₂) :=
      (zpow_le_zpow_iff_right_of_lt_one₀ hupos hu).2 (by omega)
    rw [zpow_zero, ← hvt] at this
    exact absurd ht.1 (not_lt.2 this)
  have h1 : V.1.valuation t ≤ V.1.valuation u := by
    rw [hvt]
    have := (zpow_le_zpow_iff_right_of_lt_one₀ hupos hu).2 hj
    rwa [zpow_one] at this
  have h2 : V.1.valuation u ≤ V.1.valuation t := ht.2 u hu
  have heq : V.1.valuation u = V.1.valuation t := le_antisymm h2 h1
  exact ⟨hu, fun a ha => by rw [heq]; exact ht.2 a ha⟩

end

end V
end PadicSections
