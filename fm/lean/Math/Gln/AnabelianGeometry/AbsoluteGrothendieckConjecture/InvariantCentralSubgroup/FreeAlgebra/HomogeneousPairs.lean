import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.FreeAlgebra.FreenessCriterion

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
noncomputable section
variable (l : ℕ) [Fact l.Prime] {Y : Type} (wt : Y → ℕ)

theorem algebraMapInv_eq_zero_of_homogeneous {m : ℕ} (hm : 1 ≤ m) {u : T l Y} (hu : u ∈ HomogeneousSubmodule₂ l wt m) :
    (FreeAlgebra.algebraMapInv : T l Y →ₐ[ZMod l] ZMod l) u = 0 := by
  have : HomogeneousSubmodule₂ l wt m ≤ LinearMap.ker
      (FreeAlgebra.algebraMapInv : T l Y →ₐ[ZMod l] ZMod l).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw', rfl⟩
    change (FreeAlgebra.algebraMapInv : T l Y →ₐ[ZMod l] ZMod l) (word l w) = 0
    induction w using FreeMonoid.casesOn with
    | one =>
      have : (0 : ℕ) = m := hw'
      omega
    | of_mul y w =>
      rw [freeAlgebra_word_mul, map_mul]
      simp [word, FreeAlgebra.algebraMapInv]
  exact this hu

theorem exists_homogeneous_eq_mul_of_relation (hw : ∀ y : Y, 1 ≤ wt y) {m k : ℕ} {u v s t : T l Y} (hu : u ∈ HomogeneousSubmodule₂ l wt m)
    (hv : v ∈ HomogeneousSubmodule₂ l wt (m + k)) (hu0 : u ≠ 0) (ht : t ≠ 0) (h : u * s + v * t = 0) :
    ∃ c ∈ HomogeneousSubmodule₂ l wt k, v = u * c ∧ (k = 0 → ∃ β : ZMod l, v = β • u) := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one (ZMod l) hu0
  obtain ⟨D, h1, h2⟩ := prefixCutAlongLinearForm_holds l Y wt hw m φ
  have h3 := congrArg D h
  rw [map_add, (h2 0 u hu).2, (h2 k v hv).2, h1 u hu, hφ, map_one, one_mul, map_zero] at h3
  have h4 : (v - u * D v) * t = 0 := by
    rw [eq_neg_of_add_eq_zero_left h3] at h
    rw [← h]; noncomm_ring
  have h5 : v = u * D v := sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right ht)
  refine ⟨D v, (h2 k v hv).1, h5, fun hk => ⟨φ v, ?_⟩⟩
  subst hk
  rw [h1 v hv, ← Algebra.commutes, ← Algebra.smul_def] at h5
  exact h5

def FreeOrCommonPowers (m n : ℕ) (u v : T l Y) : Prop :=
  IsFreePair l u v ∨ ∃ (k p q : ℕ) (z : T l Y) (α β : ZMod l), 1 ≤ k ∧ z ∈ HomogeneousSubmodule₂ l wt k ∧
      m = k * p ∧ n = k * q ∧ u = α • z ^ p ∧ v = β • z ^ q

theorem freeOrCommonPowers_swap {m n : ℕ} {u v : T l Y} (h : FreeOrCommonPowers l wt m n u v) :
    FreeOrCommonPowers l wt n m v u := by
  rcases h with h | ⟨k, p, q, z, α, β, h1, h2, h3, h4, h5, h6⟩
  · exact Or.inl (isFreePair_swap l h)
  · exact Or.inr ⟨k, q, p, z, β, α, h1, h2, h4, h3, h6, h5⟩

theorem freeOrCommonPowers_step (hw : ∀ y : Y, 1 ≤ wt y) {m k : ℕ} {u v : T l Y} (hm : 1 ≤ m)
    (hu : u ∈ HomogeneousSubmodule₂ l wt m) (hv : v ∈ HomogeneousSubmodule₂ l wt (m + k)) (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (ih : 1 ≤ k → ∀ c ∈ HomogeneousSubmodule₂ l wt k, c ≠ 0 → FreeOrCommonPowers l wt m k u c) :
    FreeOrCommonPowers l wt m (m + k) u v := by
  by_cases h : ∀ s t : T l Y, u * s + v * t = 0 → s = 0 ∧ t = 0
  · exact Or.inl (isFreePair_of_independent_left_mul l u v FreeAlgebra.algebraMapInv (algebraMapInv_eq_zero_of_homogeneous l wt hm hu)
      (algebraMapInv_eq_zero_of_homogeneous l wt (by omega) hv) h)
  obtain ⟨s, t, hst, hne⟩ : ∃ s t : T l Y, u * s + v * t = 0 ∧ ¬ (s = 0 ∧ t = 0) := by
    by_contra hc
    exact h fun s t hst => by_contra fun hn => hc ⟨s, t, hst, hn⟩
  have ht : t ≠ 0 := by
    rintro rfl
    rw [mul_zero, add_zero] at hst
    exact hne ⟨(mul_eq_zero.mp hst).resolve_left hu0, rfl⟩
  obtain ⟨c, hc, hvc, h0⟩ := exists_homogeneous_eq_mul_of_relation l wt hw hu hv hu0 ht hst
  rcases Nat.eq_zero_or_pos k with hk | hk
  · obtain ⟨β, hβ⟩ := h0 hk
    exact Or.inr ⟨m, 1, 1, u, 1, β, hm, hu, by simp, by simp [hk], by simp, by simpa using hβ⟩
  · have hc0 : c ≠ 0 := by
      rintro rfl
      exact hv0 (by rw [hvc, mul_zero])
    rcases ih hk c hc hc0 with hf | ⟨j, p, q, z, α, β, h1, h2, h3, h4, h5, h6⟩
    · exact Or.inl (hvc ▸ isFreePair_self_mul l hf)
    · refine Or.inr ⟨j, p, p + q, z, α, α * β, h1, h2, h3, by rw [h3, h4, mul_add], h5, ?_⟩
      rw [hvc, h5, h6, smul_mul_smul_comm, pow_add]

theorem freeOrCommonPowers_of_homogeneous (hw : ∀ y : Y, 1 ≤ wt y) (N : ℕ) : ∀ (m n : ℕ) (u v : T l Y), m + n ≤ N →
    1 ≤ m → 1 ≤ n → u ∈ HomogeneousSubmodule₂ l wt m → v ∈ HomogeneousSubmodule₂ l wt n → u ≠ 0 → v ≠ 0 → FreeOrCommonPowers l wt m n u v := by
  induction N with
  | zero => intro m n u v h hm; omega
  | succ N ih =>
    intro m n u v h hm hn hu hv hu0 hv0
    rcases le_total m n with hmn | hmn
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      exact freeOrCommonPowers_step l wt hw hm hu hv hu0 hv0 fun hk c hc hc0 =>
        ih m k u c (by omega) hm hk hu hc hu0 hc0
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      exact freeOrCommonPowers_swap l wt (freeOrCommonPowers_step l wt hw hn hv hu hv0 hu0 fun hk c hc hc0 =>
        ih n k v c (by omega) hn hk hv hc hv0 hc0)

end

theorem homogeneousPairFreeOrPowers_holds (l : ℕ) [Fact l.Prime] : HomogeneousPairFreeOrPowers l := by
  intro Y wt hw m n u v hm hn hu hv hu0 hv0
  exact freeOrCommonPowers_of_homogeneous l wt hw (m + n) m n u v le_rfl hm hn hu hv hu0 hv0

end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
