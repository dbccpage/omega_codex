import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
import Gln.AnabelianGeometry.Foundations.EllipticCurves.RationalEndomorphisms.AdditiveAgreement
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open WeierstrassCurve.Affine

theorem fixes_field_mono {l : ℕ} [Fact l.Prime] {k k' : FinitePadicSubfield l} (h : k.1 ≤ k'.1) {σ : Au l} (hs : IsIsometryFixingField k' σ) : IsIsometryFixingField k σ :=
  ⟨hs.1, fun a ha => hs.2 a (h ha)⟩

theorem exists_field_forall_of_eventually {l : ℕ} [Fact l.Prime] {ι : Type} [Finite ι] (P : ι → Au l → Prop) (hP : ∀ i, HoldsOnOpenSubgroup₂ (P i)) :
    ∃ k₀ : FinitePadicSubfield l, ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 → ∀ σ, IsIsometryFixingField k' σ → ∀ i, P i σ := by
  choose K hK using hP
  have : ∀ i, FiniteDimensional ℚ_[l] (K i).1 := fun i => (K i).2
  refine ⟨⟨⨆ i, (K i).1, IntermediateField.finiteDimensional_iSup_of_finite⟩, fun k' hk σ hσ i => ?_⟩
  exact hK i σ (fixes_field_mono ((le_iSup (fun i => (K i).1) i).trans hk) hσ)

section P
variable {κ : Type} [Field κ] {a : κ}

theorem exists_coords_of_ne_zero {P : Pt a} (h : P ≠ 0) : ∃ x y, HasAffineCoordinates₂ P x y := by
  cases P with
  | zero => exact absurd rfl h
  | some x y hxy => exact ⟨x, y, hxy, rfl⟩

theorem ne_zero_of_coords₂ {P : Pt a} {x y : κ} (h : HasAffineCoordinates₂ P x y) : P ≠ 0 := by
  obtain ⟨h, rfl⟩ := h
  exact fun e => by cases e

theorem coords_eq_of_coords {P : Pt a} {x y x' y' : κ} (h : HasAffineCoordinates₂ P x y) (h' : HasAffineCoordinates₂ P x' y') : x = x' ∧ y = y' := by
  obtain ⟨h, rfl⟩ := h
  obtain ⟨h', e⟩ := h'
  simp only [Point.some.injEq] at e
  exact e
end P

section Q
variable {κ : Type} [Field κ] {a : κ} {l : ℕ} {ε : ℤˣ}

theorem supersingular_eq_zero_of_prime_smul_eq_zero (hS : IsSupersingularParameter l ε a) (Q : Pt a) (h : l • Q = 0) : Q = 0 := by
  by_contra hQ
  obtain ⟨x, y, hxy⟩ := exists_coords_of_ne_zero hQ
  have h1 := hS.2.2 κ (P := Q) x y hxy
  apply ne_zero_of_coords₂ h1
  rw [mul_smul, natCast_zsmul, h, smul_zero]

theorem supersingular_coords_pow_smul (hS : IsSupersingularParameter l ε a) : ∀ (j : ℕ) (P : Pt a) (x y : κ), HasAffineCoordinates₂ P x y →
    HasAffineCoordinates₂ ((((ε : ℤ) * l) ^ j) • P) (x ^ l ^ (2 * j)) (y ^ l ^ (2 * j)) := by
  intro j
  induction j with
  | zero => intro P x y h; simpa using h
  | succ j ih =>
    intro P x y h
    have h1 := hS.2.2 κ (P := (((ε : ℤ) * l) ^ j) • P) _ _ (ih P x y h)
    rw [pow_succ', mul_smul]
    have e : 2 * (j + 1) = 2 * j + 2 := by ring
    rw [e, pow_add, pow_mul, pow_mul]
    simpa only [← pow_mul] using h1

theorem supersingular_exists_nsmul_ne_zero [IsAlgClosed κ] (hl : l.Prime) (hS : IsSupersingularParameter l ε a) (N : ℕ) (hN : 0 < N) : ∃ P : Pt a, N • P ≠ 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨f, N', hdv, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' l hl.one_lt.ne'
  have hN' : 0 < N' := Nat.pos_of_ne_zero (by rintro rfl; simp at hN)
  have hit : ∀ (g : ℕ) (Q : Pt a), l ^ g • Q = 0 → Q = 0 := by
    intro g
    induction g with
    | zero => intro Q h; simpa using h
    | succ g ih => intro Q h; rw [pow_succ, mul_nsmul] at h; exact ih Q (supersingular_eq_zero_of_prime_smul_eq_zero hS _ h)
  have h1 : ∀ P : Pt a, N' • P = 0 := fun P => hit f _ (by have := hall P; rw [mul_comm, mul_nsmul] at this; exact this)
  have hcop : Nat.Coprime l N' := (Nat.Prime.coprime_iff_not_dvd hl).2 hdv
  set k := 2 * Nat.totient N' with hk
  have hmod : l ^ k ≡ 1 [MOD N'] := by
    have := (Nat.ModEq.pow_totient hcop).pow 2
    rw [one_pow, ← pow_mul, mul_comm] at this
    exact this
  have hle : 1 ≤ l ^ k := Nat.one_le_pow _ _ hl.pos
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hle).1 hmod.symm
  have hfix : ∀ P : Pt a, (((ε : ℤ) * l) ^ k) • P = P := by
    intro P
    have eε : ((ε : ℤ)) ^ k = 1 := by
      rcases Int.units_eq_one_or ε with h | h <;> simp [h, hk, pow_mul]
    rw [mul_pow, eε, one_mul]
    have e2 : ((l : ℤ) ^ k) = ((l ^ k : ℕ) : ℤ) := by push_cast; rfl
    rw [e2, natCast_zsmul]
    have e3 : l ^ k = 1 + N' * q := by omega
    rw [e3, add_nsmul, one_nsmul, mul_nsmul, h1, nsmul_zero, add_zero]
  have hq2 : 1 < l ^ (2 * k) := Nat.one_lt_pow (by simp [hk]; omega) hl.one_lt
  have hx : ∀ x : κ, x ^ l ^ (2 * k) = x := by
    intro x
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x * (x - 1) * (x - a)) (by norm_num : 0 < 2)
    have hc : HasAffineCoordinates₂ (Point.some x y (LtL_T0_A.legendre_nonsingular_of_equation hS.1 hy) : Pt a) x y := ⟨_, rfl⟩
    have h2 := supersingular_coords_pow_smul hS k _ x y hc
    rw [hfix] at h2
    exact (coords_eq_of_coords h2 hc).1
  have hne : ((Polynomial.X : Polynomial κ) ^ (l ^ (2 * k)) - Polynomial.X) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero κ hq2
  apply hne
  apply Polynomial.eq_zero_of_infinite_isRoot
  convert Set.infinite_univ (α := κ)
  ext x
  simp [hx x]
end Q

section D
variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] {a : K}

theorem exists_addMonoidHom_eq_pu (h2 : E2) (hF : IsFunField K L) (ha : IsLegendreParameter a) : ∃ φ : PtL a L →+ (Pic K L →+ Pt a), ∀ v, φ v = pu a v :=
  ⟨AddMonoidHom.mk' (fun v => pu a v) (fun v w => (h2 K L a hF ha v).2.1 w), fun _ => rfl⟩

theorem pu_nsmul₂ (h2 : E2) (hF : IsFunField K L) (ha : IsLegendreParameter a) (c : ℕ) (v : PtL a L) : pu a (c • v) = c • pu a v := by
  obtain ⟨φ, hφ⟩ := exists_addMonoidHom_eq_pu h2 hF ha
  rw [← hφ, ← hφ, map_nsmul]

theorem isDualBasisOfMaps_smul (h2 : E2) (hF : IsFunField K L) (ha : IsLegendreParameter a) {n : ℕ} {u u' : Fin n → PtL a L} {N : ℕ}
    (hD : IsDualBasisOfMaps a Set.univ Set.univ u u' N) (c : ℕ) (hc : 0 < c) : IsDualBasisOfMaps a Set.univ Set.univ u (fun i => c • u' i) (c * N) := by
  obtain ⟨hN, h1, h3⟩ := hD
  refine ⟨Nat.mul_pos hc hN, fun i => ⟨(h1 i).1, fun _ _ _ => ⟨trivial, trivial⟩, (h1 i).2.2.1, fun j P => ?_⟩, fun v hv x hx => ?_⟩
  · rw [pu_nsmul₂ h2 hF ha, AddMonoidHom.nsmul_apply, (h1 i).2.2.2 j P]
    split_ifs <;> simp [mul_nsmul']
  · have e : (c * N) • x - ∑ i, pl a (u i) (pu a (c • u' i) x) = c • (N • x - ∑ i, pl a (u i) (pu a (u' i) x)) := by
      simp only [pu_nsmul₂ h2 hF ha, AddMonoidHom.nsmul_apply, map_nsmul, smul_sub, Finset.smul_sum, mul_nsmul']
    rw [e, map_nsmul, h3 v hv x hx, smul_zero]

theorem isDualBasisOfMaps_dual_ne_zero {l : ℕ} {ε : ℤˣ} (hl : l.Prime) (hS : IsSupersingularParameter l ε a) (h2 : E2) (hF : IsFunField K L) {n : ℕ} {u u' : Fin n → PtL a L} {N : ℕ}
    (hD : IsDualBasisOfMaps a Set.univ Set.univ u u' N) (i : Fin n) : u' i ≠ 0 := by
  intro h0
  obtain ⟨P, hP⟩ := supersingular_exists_nsmul_ne_zero hl hS N hD.1
  apply hP
  have := (hD.2.1 i).2.2.2 i P
  rw [if_pos rfl, h0] at this
  rw [← this]
  obtain ⟨φ, hφ⟩ := exists_addMonoidHom_eq_pu h2 hF hS.1
  rw [← hφ, map_zero]
  rfl
end D
end PadicSections.G.LocalCurveModels
