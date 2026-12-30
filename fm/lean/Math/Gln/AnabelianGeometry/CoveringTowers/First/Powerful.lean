import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.First.Congruence

open scoped commutatorElement

section Ring

variable {R A G ι : Type*} [CommRing R] [Ring A] [Algebra R A] [Group G]

theorem exists_eq_add_smul_iff {M N : Matrix ι ι R} {π : R} :
    (∃ B : Matrix ι ι R, M = N + π • B) ↔ ∀ i j, π ∣ (M - N) i j := by
  refine ⟨by rintro ⟨B, rfl⟩; simp, fun h => ?_⟩
  choose B hB using h
  exact ⟨.of B, sub_eq_iff_eq_add'.1 (Matrix.ext hB)⟩

theorem exists_one_add_smul_pow (π : R) (B : A) (k : ℕ) :
    ∃ C : A, (1 + π • B) ^ k = 1 + (k * π) • B + π ^ 2 • C := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨C + (k : R) • (B * B) + π • (C * B), ?_⟩
    rw [pow_succ, hC]
    simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm]
    module

theorem map_commutator {r : G →* A} {g h : G} {c d π : R} {B C : A} (hg : r g = c • 1 + π • B)
    (hh : r h = d • 1 + π • C) : r ⁅g, h⁆ = 1 + π ^ 2 • ((B * C - C * B) * r (h * g)⁻¹) := by
  have : r (g * h) = r (h * g) + π ^ 2 • (B * C - C * B) := by
    simp only [map_mul, hg, hh, mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm]
    module
  rw [show ⁅g, h⁆ = g * h * (h * g)⁻¹ by simp [commutatorElement_def, mul_assoc], map_mul, this, add_mul,
    ← map_mul, mul_inv_cancel, map_one, smul_mul_assoc]

end Ring

open PadicInt

variable {p : ℕ} [Fact p.Prime] {G ι : Type*} [Group G]

theorem map_toZModPow_eq_iff {m : ℕ} {M N : Matrix ι ι ℤ_[p]} :
    M.map (toZModPow m) = N.map (toZModPow m) ↔ ∃ B : Matrix ι ι ℤ_[p], M = N + (p : ℤ_[p]) ^ m • B := by
  rw [exists_eq_add_smul_iff, ← Matrix.ext_iff]
  simp [← Ideal.mem_span_singleton, ← ker_toZModPow, sub_eq_zero]

variable [Fintype ι] [DecidableEq ι] (r : G →* Matrix ι ι ℤ_[p])

noncomputable def subgroup (m : ℕ) : Subgroup G := ((toZModPow m).mapMatrix.toMonoidHom.comp r).ker

theorem inv_mul_mem_iff {m : ℕ} {g h : G} :
    h⁻¹ * g ∈ subgroup r m ↔ ∃ B : Matrix ι ι ℤ_[p], r g = r h + (p : ℤ_[p]) ^ m • B :=
  (MonoidHom.eq_iff _).symm.trans map_toZModPow_eq_iff

theorem mem_iff {m : ℕ} {g : G} :
    g ∈ subgroup r m ↔ ∃ B : Matrix ι ι ℤ_[p], r g = 1 + (p : ℤ_[p]) ^ m • B := by
  simpa using inv_mul_mem_iff r (m := m) (g := g) (h := 1)

theorem subgroup_antitone : Antitone (subgroup r) := by
  intro m k h g
  simp only [mem_iff, exists_eq_add_smul_iff]
  exact fun hg i j => (pow_dvd_pow _ h).trans (hg i j)

theorem commutator_mem {m : ℕ} {g h : G} (hg : g ∈ subgroup r m) (hh : h ∈ subgroup r m) :
    ⁅g, h⁆ ∈ subgroup r (m * 2) := by
  rw [mem_iff, ← one_smul ℤ_[p] (1 : Matrix ι ι ℤ_[p])] at hg hh
  rw [mem_iff, pow_mul]
  exact ⟨_, map_commutator hg.choose_spec hh.choose_spec⟩

theorem exists_pow_surjective (D : Subgroup G) : ∃ m₀, ∀ m ≥ m₀, ∀ g ∈ D ⊓ subgroup r (m + 3),
    ∃ h ∈ D ⊓ subgroup r (m + 2), (h ^ p)⁻¹ * g ∈ subgroup r (m + 4) := by
  have pow {m : ℕ} {g : G} {B : Matrix ι ι ℤ_[p]} (hg : r g = 1 + (p : ℤ_[p]) ^ (m + 2) • B) :
      ∃ C : Matrix ι ι ℤ_[p], r (g ^ p) = 1 + (p : ℤ_[p]) ^ (m + 3) • C ∧
        C.map (toZModPow 1) = B.map (toZModPow 1) := by
    obtain ⟨C, hC⟩ := exists_one_add_smul_pow ((p : ℤ_[p]) ^ (m + 2)) B p
    refine ⟨_, ?_, map_toZModPow_eq_iff.2 ⟨(p : ℤ_[p]) ^ m • C, rfl⟩⟩
    rw [map_pow, hg, hC]
    module
  let V (m : ℕ) : Set (Matrix ι ι (ZMod (p ^ 1))) :=
    {b | ∃ g ∈ D, ∃ B : Matrix ι ι ℤ_[p], r g = 1 + (p : ℤ_[p]) ^ (m + 2) • B ∧ B.map (toZModPow 1) = b}
  have hV : Monotone V := monotone_nat_of_le_succ <| by
    rintro m _ ⟨g, hg, B, hB, rfl⟩
    exact ⟨g ^ p, pow_mem hg p, pow hB⟩
  obtain ⟨m₀, h₀⟩ := WellFoundedGT.monotone_chain_condition ⟨V, hV⟩
  refine ⟨m₀, fun m hm g hg => ?_⟩
  obtain ⟨B, hB⟩ := (mem_iff r).1 hg.2
  obtain ⟨h, hh, B', hB', e⟩ : B.map (toZModPow 1) ∈ V m :=
    ((h₀ (m + 1) (by omega)).symm.trans (h₀ m hm)).subset ⟨g, hg.1, B, hB, rfl⟩
  obtain ⟨C, hC, e'⟩ := pow hB'
  obtain ⟨Z, rfl⟩ := map_toZModPow_eq_iff.1 (e'.trans e).symm
  refine ⟨h, ⟨hh, (mem_iff r).2 ⟨_, hB'⟩⟩, (inv_mul_mem_iff r).2 ⟨Z, ?_⟩⟩
  rw [hB, hC]
  module

variable [TopologicalSpace G] {r}

theorem isClosed_subgroup (hr : Continuous r) (m : ℕ) : IsClosed (subgroup r m : Set G) := by
  have : CompactSpace (Matrix ι ι ℤ_[p]) := inferInstanceAs (CompactSpace (ι → ι → ℤ_[p]))
  convert (isCompact_range (f := fun B : Matrix ι ι ℤ_[p] => 1 + (p : ℤ_[p]) ^ m • B)
    (by fun_prop)).isClosed.preimage hr using 1
  exact Set.ext fun g => (mem_iff r).trans (exists_congr fun _ => eq_comm)

theorem exists_powerful [CompactSpace G] (hr : Continuous r) {D : Subgroup G} (hD : IsClosed (D : Set G)) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ ∀ U : Subgroup G, IsOpen (U : Set G) → D ⊓ r.ker ≤ U →
      (∀ g ∈ D ⊓ N, g ^ p ∈ U) → ⁅D ⊓ N, D ⊓ N⁆ ≤ U := by
  obtain ⟨m, hm⟩ := exists_pow_surjective r D
  refine ⟨subgroup r (m + 2), MonoidHom.normal_ker _, ?_, fun U hU hker hpow => ?_⟩
  · rw [subgroup, ← MonoidHom.ker_toHomUnits]
    infer_instance
  have anti {k l : ℕ} (h : k ≤ l) : D ⊓ subgroup r l ≤ D ⊓ subgroup r k :=
    inf_le_inf_left _ (subgroup_antitone r h)
  obtain ⟨k, hk⟩ : ∃ k, D ⊓ subgroup r (m + k + 3) ≤ U := by
    refine exists_subset_nhds_of_compactSpace (X := G) (U := U)
      (V := fun k => (D : Set G) ∩ subgroup r (m + k + 3))
      (Antitone.directed_ge fun k l h => anti (by omega)) (fun k => hD.inter (isClosed_subgroup hr _))
      (hU.mem_nhdsSet.2 fun g hg => hker ⟨(Set.mem_iInter.1 hg 0).1, ?_⟩)
    refine Matrix.ext fun i j => ext_of_toZModPow.1 fun k => ?_
    exact congr_fun₂ (map_toZModPow_eq_iff.2 ((mem_iff r).1
      (anti (k := k) (by omega) (Set.mem_iInter.1 hg k)).2)) i j
  induction k with
  | zero =>
    exact Subgroup.commutator_le.2 fun g hg h hh => hk <| anti (by omega)
      ⟨D.commutator_le_self (Subgroup.commutator_mem_commutator hg.1 hh.1), commutator_mem r hg.2 hh.2⟩
  | succ k ih =>
    refine ih fun g hg => ?_
    obtain ⟨h, hh, e⟩ := hm (m + k) (by omega) g hg
    simpa using U.mul_mem (hpow h (anti (by omega) hh))
      (hk ⟨D.mul_mem (D.inv_mem (D.pow_mem hh.1 p)) hg.1, e⟩)

end MainClauses.AnabelianReciprocity.Tower.First.Congruence
