import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.HermiteNormalForms

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.HermiteProductBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalHecke

lemma tri_mul {A : Type} [CommRing A] {n : ℕ} {X Y : Matrix (Fin n) (Fin n) A} {c d : Fin n → A}
    (hX : IsUpperTriangularWithDiag X c) (hY : IsUpperTriangularWithDiag Y d) : IsUpperTriangularWithDiag (X * Y) fun a => c a * d a := by
  constructor
  · intro a b hab
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rcases lt_or_ge k a with h | h
    · rw [hX.1 a k h, zero_mul]
    · rw [hY.1 k b (lt_of_lt_of_le hab h), mul_zero]
  · intro a
    rw [Matrix.mul_apply, Finset.sum_eq_single a, hX.2, hY.2]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [hX.1 a k h, zero_mul]
      · rw [hY.1 k a h, mul_zero]
    · intro h; exact absurd (Finset.mem_univ a) h

lemma prod_diag_eq_of_mem_hermite {n m : ℕ} {C : Fin n → Fin n → ℕ} (h : C ∈ HermiteNormalForms n m) : ∏ a, C a a = m := by
  unfold HermiteNormalForms at h
  exact (Finset.mem_filter.1 h).2.1

lemma hdiv (m : ℕ) : ∀ (c : ℕ) (t : ℤ), c ∣ m → (c : ℤ) ∣ ((t : ℤ) : ℤ) → (c : ℤ) ∣ t := by
  intro c t _ h
  simpa using h

lemma ex (h0 : HermiteFormTriangularDet) (hr : St_red) {n m m' : ℕ} (hm : m ≠ 0) (hm' : m' ≠ 0) {C C' : Fin n → Fin n → ℕ}
    (hC : C ∈ HermiteNormalForms n m) (hC' : C' ∈ HermiteNormalForms n m') :
    ∃ D : Fin n → Fin n → ℕ, D ∈ HermiteNormalForms n (m * m') ∧ (∀ a, D a a = C a a * C' a a) ∧
      ∃ u : Matrix (Fin n) (Fin n) ℤ, IsUpperUnipotent u ∧ u * cst ℤ C * cst ℤ C' = cst ℤ D := by
  have t1 := ((h0 n m C hC).1 ℤ).1
  have t2 := ((h0 n m' C' hC').1 ℤ).1
  have p1 := fun a => ((h0 n m C hC).2 hm).2 a |>.1
  have p2 := fun a => ((h0 n m' C' hC').2 hm').2 a |>.1
  have t3 : IsUpperTriangularWithDiag (cst ℤ C * cst ℤ C') fun a => (((fun a => C a a * C' a a) a : ℕ) : ℤ) := by
    have := tri_mul t1 t2
    simpa only [Nat.cast_mul] using this
  obtain ⟨u, D, hu, hD, hd, he⟩ := hr n ℤ (fun a => C a a * C' a a) _ (fun b => Nat.mul_pos (p1 b) (p2 b)) t3 (by
    intro b r
    have hp : (0 : ℤ) < ((C b b * C' b b : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos (p1 b) (p2 b)
    refine ⟨(r % ((C b b * C' b b : ℕ) : ℤ)).toNat, ?_, ?_⟩
    · have h1 := Int.emod_lt_of_pos r hp
      have h2 := Int.emod_nonneg r hp.ne'
      show _ < C b b * C' b b
      omega
    · rw [Int.toNat_of_nonneg (Int.emod_nonneg r hp.ne')]
      exact Int.dvd_self_sub_emod)
  rw [Finset.prod_mul_distrib, prod_diag_eq_of_mem_hermite hC, prod_diag_eq_of_mem_hermite hC'] at hD
  exact ⟨D, hD, hd, u, hu, by rw [mul_assoc]; exact he⟩

lemma same (hu : St_uni) (hq : HermiteNormalFormUniqueness) {n m : ℕ} (hm : m ≠ 0) {D E : Fin n → Fin n → ℕ} (hD : D ∈ HermiteNormalForms n m) (hE : E ∈ HermiteNormalForms n m)
    {u v P : Matrix (Fin n) (Fin n) ℤ} (h1 : IsUpperUnipotent u) (e1 : u * P = cst ℤ D) (e2 : v * P = cst ℤ E) : D = E := by
  obtain ⟨w, -, hw, -⟩ := (hu ℤ n u h1).2.2
  have : P = w * cst ℤ D := by rw [← e1, ← mul_assoc, hw, one_mul]
  exact (hq n m ℤ D E (v * w) hm (hdiv m) hD hE (by rw [mul_assoc, ← this, e2])).1

lemma inj (h0 : HermiteFormTriangularDet) (hq : HermiteNormalFormUniqueness) {n m m' : ℕ} (hm : m ≠ 0) (hm' : m' ≠ 0) (hc : m.Coprime m')
    {C C' D D' : Fin n → Fin n → ℕ} (hC : C ∈ HermiteNormalForms n m) (hC' : C' ∈ HermiteNormalForms n m') (hD : D ∈ HermiteNormalForms n m) (hD' : D' ∈ HermiteNormalForms n m')
    {u : Matrix (Fin n) (Fin n) ℤ} (e : u * cst ℤ C * cst ℤ C' = cst ℤ D * cst ℤ D') : C = D ∧ C' = D' := by
  have dC' : (cst ℤ C').det = (m' : ℤ) := ((h0 n m' C' hC').1 ℤ).2
  have dD : (cst ℤ D).det = (m : ℤ) := ((h0 n m D hD).1 ℤ).2
  obtain ⟨s, t, hst⟩ : ∃ s t : ℤ, s * m + t * m' = 1 := by
    have := Int.isCoprime_iff_gcd_eq_one.2 (show Int.gcd (m : ℤ) (m' : ℤ) = 1 by simpa [Int.gcd_natCast_natCast] using hc)
    exact this
  have hX : (s • (adjugate (cst ℤ D) * (u * cst ℤ C)) + t • (cst ℤ D' * adjugate (cst ℤ C'))) * cst ℤ C' = cst ℤ D' := by
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc (adjugate _), e, ← mul_assoc (adjugate _), adjugate_mul,
      mul_assoc (cst ℤ D'), adjugate_mul, dC', dD, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul, smul_smul,
      ← add_smul, hst, one_smul]
  have h2 := (hq n m' ℤ C' D' _ hm' (hdiv m') hC' hD' hX).1
  subst h2
  refine ⟨?_, rfl⟩
  have h3 : (m' : ℤ) • (u * cst ℤ C) = (m' : ℤ) • cst ℤ D := by
    have := congrArg (· * adjugate (cst ℤ C')) e
    simp only [mul_assoc, mul_adjugate, dC', mul_smul_comm, mul_one] at this
    exact this
  have h4 : u * cst ℤ C = cst ℤ D := smul_right_injective _ (show (m' : ℤ) ≠ 0 by exact_mod_cast hm') h3
  exact (hq n m ℤ C D u hm (hdiv m) hC hD h4).1

theorem main : St_uni → HermiteFormTriangularDet → St_red → HermiteNormalFormUniqueness → HermiteCoprimeFactorisation → HermiteCoprimeBijection := by
  intro hu h0 hr hq hS n m m' hm hm' hc
  have hmm : m * m' ≠ 0 := Nat.mul_ne_zero hm hm'
  have E : ∀ x : (Fin n → Fin n → ℕ) × (Fin n → Fin n → ℕ), ∃ D : Fin n → Fin n → ℕ, x ∈ HermiteNormalForms n m ×ˢ HermiteNormalForms n m' →
      D ∈ HermiteNormalForms n (m * m') ∧ (∀ a, D a a = x.1 a a * x.2 a a) ∧
      ∃ u : Matrix (Fin n) (Fin n) ℤ, IsUpperUnipotent u ∧ u * cst ℤ x.1 * cst ℤ x.2 = cst ℤ D := by
    intro x
    by_cases hx : x ∈ HermiteNormalForms n m ×ˢ HermiteNormalForms n m'
    · obtain ⟨D, hD⟩ := ex h0 hr hm hm' (Finset.mem_product.1 hx).1 (Finset.mem_product.1 hx).2
      exact ⟨D, fun _ => hD⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose F hF using E
  refine ⟨F, ⟨?_, ?_, ?_⟩, fun x hx => (hF x hx).2⟩
  · intro x hx
    exact (hF x (Finset.mem_coe.1 hx)).1
  · intro x hx y hy hxy
    have hx' := Finset.mem_coe.1 hx
    have hy' := Finset.mem_coe.1 hy
    obtain ⟨-, -, u, hu1, e1⟩ := hF x hx'
    obtain ⟨-, -, v, hv1, e2⟩ := hF y hy'
    obtain ⟨w, -, hw, -⟩ := (hu ℤ n v hv1).2.2
    have e : (w * u) * cst ℤ x.1 * cst ℤ x.2 = cst ℤ y.1 * cst ℤ y.2 := by
      have : w * (u * cst ℤ x.1 * cst ℤ x.2) = w * (v * cst ℤ y.1 * cst ℤ y.2) := by rw [e1, e2, hxy]
      simp only [← mul_assoc, hw, one_mul] at this
      exact this
    obtain ⟨a, b⟩ := inj h0 hq hm hm' hc (Finset.mem_product.1 hx').1 (Finset.mem_product.1 hx').2
      (Finset.mem_product.1 hy').1 (Finset.mem_product.1 hy').2 e
    exact Prod.ext a b
  · intro D hD
    obtain ⟨C, hC, C', hC', v, -, e2⟩ := hS n m m' D hm hm' hc (Finset.mem_coe.1 hD)
    have hx : (C, C') ∈ HermiteNormalForms n m ×ˢ HermiteNormalForms n m' := Finset.mem_product.2 ⟨hC, hC'⟩
    obtain ⟨h1, -, u, hu1, e1⟩ := hF (C, C') hx
    refine ⟨(C, C'), Finset.mem_coe.2 hx, ?_⟩
    exact same hu hq hmm h1 (Finset.mem_coe.1 hD) hu1 (P := cst ℤ C * cst ℤ C') (by rw [← mul_assoc]; exact e1)
      (by rw [← mul_assoc]; exact e2)

end GeneralLinearForms.Proofs₂.HermiteProductBijection
