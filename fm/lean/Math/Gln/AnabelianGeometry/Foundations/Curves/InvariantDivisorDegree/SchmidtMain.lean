import Gln.AnabelianGeometry.Foundations.Curves.InvariantDivisorDegree.LeastDegree

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldChebotarev

open AbsoluteGrothendieck.ClassGroupPTorsion

theorem degreeOneDivisorOfCounts_holds : DegreeOneDivisorOfCounts := by
  intro X τ Q g h hQ hfix ⟨x0, m0, hm0, hx0⟩ hw
  classical
  have hex : ∃ d : ℕ, 1 ≤ d ∧ ∃ D : X →₀ ℤ, Inv τ D ∧ dg D = d :=
    ⟨m0, hm0, nm τ m0 x0, SchmidtOrbitNorm.orbit_sum_invariant hx0, SchmidtOrbitNorm.dg_nm_eq τ m0 x0⟩
  obtain ⟨hδ1, D0, hD0, hdD0⟩ := Nat.find_spec hex
  have hmin : ∀ m : ℕ, 1 ≤ m → m < Nat.find hex → ¬ ∃ D : X →₀ ℤ, Inv τ D ∧ dg D = m :=
    fun m hm hlt hE => Nat.find_min hex hlt ⟨hm, hE⟩
  set δ := Nat.find hex with hδdef
  have hdvd := fun D (hD : Inv τ D) => SchmidtOrbitNorm.least_dvd δ hD0 hdD0 hmin hδ1 hD
  by_cases hδ : δ = 1
  · exact ⟨D0, hD0, by simp [hdD0, hδ]⟩
  exfalso
  have hδ2 : 2 ≤ δ := by omega
  have : NeZero δ := ⟨by omega⟩
  have : Fact (1 < δ) := ⟨hδ2⟩
  have hper : ∀ (x : X) (j : ℕ), 0 < j → (τ ^ j) x = x → δ ∣ j := fun x j hj hx => by
    have := hdvd _ (SchmidtOrbitNorm.orbit_sum_invariant hx)
    rw [SchmidtOrbitNorm.dg_nm_eq] at this
    exact_mod_cast this
  obtain ⟨φ, hφ⟩ := SchmidtOrbitPhase.phase τ δ hper
  have h01 : (0 : ZMod δ) ≠ 1 := zero_ne_one
  have hF0i : Inv (τ ^ δ) (D0.filter fun x => φ x = 0) := SchmidtDivisorFilter.filt_inv hφ hD0 0
  have hF0d : dg (D0.filter fun x => φ x = 0) = 1 :=
    SchmidtFilterCount.filt_deg hφ hD0 0 (a := 1) (by rw [hdD0]; simp)
  obtain ⟨hhδ, hwδ⟩ := hw δ (by omega)
  obtain ⟨hh1, hw1⟩ := hw 1 le_rfl
  have lowA : ∀ a : ℕ, 2 * g + 1 ≤ a → (Eff τ (δ * a)).Finite ∧
      (Q : ℤ) ^ (δ * a) ≤ ((Eff τ (δ * a)).ncard : ℤ) * (Q : ℤ) ^ g := by
    intro a ha
    have hle : a ≤ δ * a := Nat.le_mul_of_pos_left a (by omega)
    have e := hw1 (δ * a) (by omega) ⟨a • D0, by rw [pow_one]; exact SchmidtOrbitNorm.inv_nsmul hD0 a,
      by rw [zetaNorm_degree_nsmul, hdD0]; push_cast; ring⟩
    simp only [pow_one] at e
    obtain ⟨hc, hb⟩ := SchmidtCountBounds.low Q g (h 1) _ (δ * a) hQ hh1 (by omega) e
    exact ⟨Set.finite_of_ncard_pos hc, hb⟩
  set K := Q ^ (2 * g) * h δ * Q ^ δ with hK
  set M := 2 * g + 1 with hM
  set n := 2 * M + K with hn
  have eδ := hwδ n (by omega) ⟨n • (D0.filter fun x => φ x = 0), SchmidtOrbitNorm.inv_nsmul hF0i n,
    by rw [zetaNorm_degree_nsmul, hF0d, mul_one]⟩
  obtain ⟨hcδ, hubδ⟩ := SchmidtCountBounds.up Q g (h δ) _ δ n hQ (by omega) hhδ (by omega) eδ
  have hfin := Set.finite_of_ncard_pos hcδ
  let g' : ℕ → Finset (X →₀ ℤ) := fun a =>
    if hfa : (Eff τ (δ * a)).Finite then hfa.toFinset else ∅
  have hg' : ∀ a ∈ Finset.Icc M (n - M), (g' a : Set (X →₀ ℤ)) = Eff τ (δ * a) := fun a ha => by
    have hfa := (lowA a (Finset.mem_Icc.1 ha).1).1
    simp only [g', dif_pos hfa, Set.Finite.coe_toFinset]
  have hcard : ∀ a ∈ Finset.Icc M (n - M), (g' a).card = (Eff τ (δ * a)).ncard := fun a ha => by
    have hfa := (lowA a (Finset.mem_Icc.1 ha).1).1
    simp only [g', dif_pos hfa]
    exact (Set.ncard_eq_toFinset_card _ hfa).symm
  have hcnt := SchmidtFilterCount.count hφ h01 n M (by omega) g' hg' hfin
  have hterm : ∀ a ∈ Finset.Icc M (n - M), (Q : ℤ) ^ (δ * n) ≤
      (Q : ℤ) ^ (2 * g) * (((g' a).card * (g' (n - a)).card : ℕ) : ℤ) := fun a ha => by
    have ha' := Finset.mem_Icc.1 ha
    have hna : n - a ∈ Finset.Icc M (n - M) := Finset.mem_Icc.2 (by omega)
    rw [hcard a ha, hcard _ hna]
    obtain ⟨-, b1⟩ := lowA a ha'.1
    obtain ⟨-, b2⟩ := lowA (n - a) (by omega)
    have hsplit : (Q : ℤ) ^ (δ * n) = (Q : ℤ) ^ (δ * a) * (Q : ℤ) ^ (δ * (n - a)) := by
      rw [← pow_add, ← mul_add, Nat.add_sub_cancel' (by omega)]
    rw [hsplit]
    push_cast
    calc (Q : ℤ) ^ (δ * a) * (Q : ℤ) ^ (δ * (n - a))
        ≤ (((Eff τ (δ * a)).ncard : ℤ) * (Q : ℤ) ^ g) *
            (((Eff τ (δ * (n - a))).ncard : ℤ) * (Q : ℤ) ^ g) :=
          mul_le_mul b1 b2 (by positivity) (by positivity)
      _ = _ := by ring
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have hcnt' : (∑ a ∈ Finset.Icc M (n - M), (((g' a).card * (g' (n - a)).card : ℕ) : ℤ)) ≤
      ((Eff (τ ^ δ) n).ncard : ℤ) := by rw [← Nat.cast_sum]; exact_mod_cast hcnt
  have hk : n - M + 1 - M = K + 1 := by omega
  rw [hk] at hsum
  have hQn : (0 : ℤ) < (Q : ℤ) ^ (δ * n) := by positivity
  have s1 : ((K + 1 : ℕ) : ℤ) * (Q : ℤ) ^ (δ * n) ≤ (Q : ℤ) ^ (2 * g) * ((Eff (τ ^ δ) n).ncard : ℤ) :=
    hsum.trans (mul_le_mul_of_nonneg_left hcnt' (by positivity))
  have s2 : (Q : ℤ) ^ (2 * g) * ((Eff (τ ^ δ) n).ncard : ℤ) ≤
      (Q : ℤ) ^ (2 * g) * ((h δ : ℤ) * (Q : ℤ) ^ δ * (Q : ℤ) ^ (δ * n)) :=
    mul_le_mul_of_nonneg_left hubδ (by positivity)
  have s3 : ((K + 1 : ℕ) : ℤ) = (Q : ℤ) ^ (2 * g) * (h δ : ℤ) * (Q : ℤ) ^ δ + 1 := by
    rw [hK]; push_cast; ring
  rw [s3] at s1
  nlinarith

end FunctionFieldChebotarev
end G
end PadicSections
