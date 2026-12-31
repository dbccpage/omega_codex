import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.RangeStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.OrbitCardinality
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

noncomputable section

namespace PadicSections
namespace G
namespace OrbitSumPrimePowerCard

theorem dvd_pow_of_primes {N l : ℕ} (hN : N ≠ 0) (hl : l ≠ 0) (h : ∀ q, q.Prime → q ∣ N → q ∣ l) :
    N ∣ l ^ N := by
  rw [← Nat.factorization_le_iff_dvd hN (pow_ne_zero _ hl), Nat.factorization_pow]
  intro q
  simp only [Finsupp.smul_apply, smul_eq_mul]
  by_cases hq : q.Prime ∧ q ∣ N
  · have h1 : N.factorization q < N := Nat.factorization_lt q hN
    have h2 : 0 < l.factorization q := hq.1.factorization_pos_of_dvd hl (h q hq.1 hq.2)
    nlinarith
  · have : N.factorization q = 0 := by
      by_cases hp : q.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd (fun hd => hq ⟨hp, hd⟩)
      · exact Nat.factorization_eq_zero_of_not_prime N hp
    rw [this]; exact Nat.zero_le _

theorem card_dvd_pow {P : Type} [Group P] [Finite P] {l b : ℕ} (hl : l ≠ 0) (hP : ∀ g : P, g ^ (l ^ b) = 1) :
    ∃ m : ℕ, Nat.card P ∣ l ^ m := by
  refine ⟨Nat.card P, dvd_pow_of_primes Nat.card_pos.ne' hl (fun q hq hd => ?_)⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' q hd
  have : q ∣ l ^ b := hg ▸ orderOf_dvd_of_pow_eq_one (hP g)
  exact hq.dvd_of_dvd_pow this

end OrbitSumPrimePowerCard
end G
end PadicSections

namespace PadicSections
namespace G
namespace OrbitSumPrimePowerCard

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem orbit_dvd (hl : l ≠ 0) (H : Subgroup (towerGaloisGroup₂ k L A l S)) (x : twT k L A l S) :
    ∃ n : ℕ, (MulAction.orbit H x).ncard ∣ l ^ n := by
  classical
  have hf := finite_orbit_tower H x
  obtain ⟨b, hb⟩ := exists_l_pow_fixes_finset_tower k L A l S hf.toFinset
  have : Finite (MulAction.orbit H x) := hf.to_subtype
  let f := MulAction.toPermHom H (MulAction.orbit H x)
  have hP : ∀ g : f.range, g ^ (l ^ b) = 1 := by
    rintro ⟨_, ⟨h, rfl⟩⟩
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one, ← map_pow]
    ext y
    have hy := hb ((h : towerGaloisGroup₂ k L A l S)) y.1 (hf.mem_toFinset.2 y.2)
    simpa [f, Subgroup.smul_def, AlgEquiv.smul_def] using hy
  obtain ⟨n, hn⟩ := card_dvd_pow hl hP
  refine ⟨n, dvd_trans ?_ hn⟩
  rw [← MulAction.index_stabilizer, ← Subgroup.index_ker]
  apply Subgroup.index_dvd_of_le
  intro h hh
  rw [MonoidHom.mem_ker] at hh
  have := congrArg (fun e : Equiv.Perm (MulAction.orbit H x) =>
    ((e ⟨x, MulAction.mem_orbit_self x⟩ : MulAction.orbit H x) : twT k L A l S)) hh
  rw [MulAction.mem_stabilizer_iff]
  simpa [f] using this

end OrbitSumPrimePowerCard
end G
end PadicSections

namespace PadicSections
namespace G

open B OrbitSumPrimePowerCard

theorem orbitSumFixedPrimePowerCard_holds : OrbitSumFixedPrimePowerCard := by
  intro k L A _ _ _ _ _ l S x N hN
  classical
  by_cases hl : l = 0
  · refine ⟨0, 1, Fin.elim0, by simp [hl], fun i => i.elim0, fun τ _ => by simp⟩
  obtain ⟨m, hm⟩ := orbit_dvd hl N x
  have hf := finite_orbit_tower N x
  set T := hf.toFinset with hT
  have hcard : T.card = (MulAction.orbit N x).ncard := by
    rw [hT, Set.ncard_eq_toFinset_card _ hf]
  have hmem : ∀ y : T, ∃ h : N, h • x = (y : twT k L A l S) := fun y => hf.mem_toFinset.1 y.2
  let e : Fin T.card ≃ T := T.equivFin.symm
  let σ : Fin T.card → towerGaloisGroup₂ k L A l S := fun i => ((hmem (e i)).choose : towerGaloisGroup₂ k L A l S)
  have hσ : ∀ i, σ i x = ((e i : T) : twT k L A l S) := fun i => by
    have := (hmem (e i)).choose_spec
    simpa [σ, Subgroup.smul_def, AlgEquiv.smul_def] using this
  have hsum : ∑ i, σ i x = ∑ y ∈ T, y := by
    simp only [hσ]
    rw [Equiv.sum_comp e (fun y : T => (y : twT k L A l S))]
    exact Finset.sum_coe_sort T (fun y => y)
  refine ⟨T.card, m, σ, hcard ▸ hm, fun i => (hmem (e i)).choose.2, fun τ hτ => ?_⟩
  rw [hsum, map_sum]
  have hin : ∀ y ∈ T, τ y ∈ T := by
    intro y hy
    obtain ⟨h, hh⟩ := hf.mem_toFinset.1 hy
    refine hf.mem_toFinset.2 ⟨⟨τ, hτ⟩ * h, ?_⟩
    have hh' : h • x = y := hh
    show (⟨τ, hτ⟩ * h : N) • x = τ y
    rw [mul_smul, hh']; rfl
  have hin' : ∀ y ∈ T, τ.symm y ∈ T := by
    intro y hy
    obtain ⟨h, hh⟩ := hf.mem_toFinset.1 hy
    refine hf.mem_toFinset.2 ⟨⟨τ, hτ⟩⁻¹ * h, ?_⟩
    have hh' : h • x = y := hh
    show (⟨τ, hτ⟩⁻¹ * h : N) • x = τ.symm y
    rw [mul_smul, hh']; rfl
  exact Finset.sum_nbij' (fun y => τ y) (fun y => τ.symm y) hin hin'
    (fun y _ => by simp) (fun y _ => by simp) (fun y _ => rfl)

end G
end PadicSections
