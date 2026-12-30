import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.FrobeniusTraces.OrbitSum

noncomputable section

namespace PadicSections
namespace G
namespace PermutationEigenvalues

open HR MulAction
open Classical

def toU (m : Multiset Qb) : Multiset Qbˣ :=
  m.map fun ρ => if h : ρ = 0 then 1 else Units.mk0 ρ h

def permEigenvalues {Z : Type} [Fintype Z] (σ : Equiv.Perm Z) : Multiset Qbˣ :=
  ∑ q : orbitRel.Quotient (Subgroup.zpowers σ) Z,
    toU (Polynomial.nthRoots (Function.minimalPeriod σ q.out) (1 : Qb))

theorem mem_nthRoots_ne {d : ℕ} (hd : 0 < d) {ρ : Qb} (h : ρ ∈ Polynomial.nthRoots d (1 : Qb)) :
    ρ ≠ 0 := by
  intro h0
  rw [Polynomial.mem_nthRoots hd, h0, zero_pow hd.ne'] at h
  exact zero_ne_one h

theorem exists_pow_eq_one_of_mem_permEigenvalues {Z : Type} [Fintype Z] (σ : Equiv.Perm Z) :
    ∀ ζ ∈ permEigenvalues σ, ∃ M : ℕ, 1 ≤ M ∧ ζ ^ M = 1 := by
  intro ζ hζ
  unfold permEigenvalues at hζ
  obtain ⟨q, -, hq⟩ := Multiset.mem_sum.mp hζ
  obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hq
  have hd := perm_minimalPeriod_pos σ q.out
  refine ⟨Function.minimalPeriod σ q.out, hd, ?_⟩
  have h0 := mem_nthRoots_ne hd hρ
  rw [dif_neg h0]
  ext
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
  exact (Polynomial.mem_nthRoots hd).mp hρ

theorem one_mem_permEigenvalues {Z : Type} [Fintype Z] [Nonempty Z] (σ : Equiv.Perm Z) : (1 : Qbˣ) ∈ permEigenvalues σ := by
  unfold permEigenvalues
  obtain ⟨x⟩ := ‹Nonempty Z›
  refine Multiset.mem_sum.mpr ⟨Quotient.mk _ x, Finset.mem_univ _, ?_⟩
  have hd := perm_minimalPeriod_pos σ (Quotient.mk (orbitRel (Subgroup.zpowers σ) Z) x).out
  refine Multiset.mem_map.mpr ⟨1, (Polynomial.mem_nthRoots hd).mpr (one_pow _), ?_⟩
  rw [dif_neg one_ne_zero]
  ext; simp

theorem map_coe_toU (m : Multiset Qb) (hm : ∀ ρ ∈ m, ρ ≠ 0) :
    (toU m).map (fun ζ : Qbˣ => (ζ : Qb)) = m := by
  unfold toU
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id m]
  apply Multiset.map_congr rfl
  intro ρ hρ
  simp [dif_neg (hm ρ hρ)]

theorem map_sum_sum {ι : Type} (t : Finset ι) (F : ι → Multiset Qbˣ) (g : Qbˣ → Qb) :
    ((∑ i ∈ t, F i).map g).sum = ∑ i ∈ t, ((F i).map g).sum := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add,
      Multiset.sum_add, ih]

theorem card_sum' {ι : Type} (t : Finset ι) (F : ι → Multiset Qbˣ) :
    Multiset.card (∑ i ∈ t, F i) = ∑ i ∈ t, Multiset.card (F i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.card_add, ih]

theorem card_orbit_eq {Z : Type} [Fintype Z] (σ : Equiv.Perm Z) (x : Z) :
    Fintype.card (orbit (Subgroup.zpowers σ) x) = Function.minimalPeriod σ x :=
  card_orbit_zpowers_eq_minimalPeriod σ x

theorem card_permEigenvalues {Z : Type} [Fintype Z] (σ : Equiv.Perm Z) :
    Multiset.card (permEigenvalues σ) = Fintype.card Z := by
  unfold permEigenvalues
  rw [card_sum']
  have h1 : ∀ q : orbitRel.Quotient (Subgroup.zpowers σ) Z,
      Multiset.card (toU (Polynomial.nthRoots (Function.minimalPeriod σ q.out) (1 : Qb))) =
        Function.minimalPeriod σ q.out := by
    intro q
    unfold toU
    rw [Multiset.card_map]
    exact card_nthRoots_eq_of_ne_zero _ (perm_minimalPeriod_pos σ q.out) 1 one_ne_zero
  simp_rw [h1]
  have h2 := sum_orbits_eq_sum_inv_card_orbit_smul σ (M := ℚ) (fun x => (Function.minimalPeriod σ x : ℚ))
    (fun x => by simp only [minimalPeriod_perm_apply])
  have h3 : ∀ x : Z, ((Fintype.card (orbit (Subgroup.zpowers σ) x) : ℚ)⁻¹) •
      (Function.minimalPeriod σ x : ℚ) = 1 := by
    intro x
    rw [card_orbit_eq, smul_eq_mul]
    have := perm_minimalPeriod_pos σ x
    field_simp
  simp_rw [h3] at h2
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h2
  exact_mod_cast h2

theorem sum_pow_permEigenvalues_eq_card_fixed {Z : Type} [Fintype Z] (σ : Equiv.Perm Z) (j : ℕ) :
    ((permEigenvalues σ).map fun ζ : Qbˣ => (ζ : Qb) ^ j).sum = (Fintype.card {x : Z // (σ ^ j) x = x} : Qb) := by
  unfold permEigenvalues
  rw [map_sum_sum]
  have h1 : ∀ q : orbitRel.Quotient (Subgroup.zpowers σ) Z,
      ((toU (Polynomial.nthRoots (Function.minimalPeriod σ q.out) (1 : Qb))).map
        fun ζ : Qbˣ => (ζ : Qb) ^ j).sum =
        if Function.minimalPeriod σ q.out ∣ j then (Function.minimalPeriod σ q.out : Qb) else 0 := by
    intro q
    have hd := perm_minimalPeriod_pos σ q.out
    have e1 : (toU (Polynomial.nthRoots (Function.minimalPeriod σ q.out) (1 : Qb))).map
        (fun ζ : Qbˣ => (ζ : Qb) ^ j) =
        (Polynomial.nthRoots (Function.minimalPeriod σ q.out) (1 : Qb)).map (· ^ j) := by
      rw [← map_coe_toU (Polynomial.nthRoots (Function.minimalPeriod σ q.out) (1 : Qb))
        (fun ρ hρ => mem_nthRoots_ne hd hρ), Multiset.map_map, map_coe_toU _
        (fun ρ hρ => mem_nthRoots_ne hd hρ)]
      rfl
    rw [e1, sum_pow_nthRoots_eq _ j hd 1]
    simp
  simp_rw [h1]
  have h2 := sum_orbits_eq_sum_inv_card_orbit_smul σ (M := Qb)
    (fun x => if Function.minimalPeriod σ x ∣ j then (Function.minimalPeriod σ x : Qb) else 0)
    (fun x => by simp only [minimalPeriod_perm_apply])
  rw [h2]
  have h3 : ∀ x : Z, ((Fintype.card (orbit (Subgroup.zpowers σ) x) : ℚ)⁻¹) •
      (if Function.minimalPeriod σ x ∣ j then (Function.minimalPeriod σ x : Qb) else 0) =
      if (σ ^ j) x = x then 1 else 0 := by
    intro x
    have hd := perm_minimalPeriod_pos σ x
    have hiff : (σ ^ j) x = x ↔ Function.minimalPeriod σ x ∣ j := by
      rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.IsPeriodicPt, Function.IsFixedPt,
        Equiv.Perm.iterate_eq_pow]
    rw [card_orbit_eq]
    by_cases h : Function.minimalPeriod σ x ∣ j
    · rw [if_pos h, if_pos (hiff.mpr h), Rat.smul_def]
      have : (Function.minimalPeriod σ x : Qb) ≠ 0 := by exact_mod_cast hd.ne'
      push_cast
      field_simp
    · rw [if_neg h, if_neg (fun h' => h (hiff.mp h')), smul_zero]
  simp_rw [h3]
  rw [Finset.sum_boole]
  congr 1
  rw [Fintype.card_subtype]

end PermutationEigenvalues
end G
end PadicSections
