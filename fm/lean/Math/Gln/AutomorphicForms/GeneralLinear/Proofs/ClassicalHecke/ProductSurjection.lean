import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassicalHecke.ProductReductionLemmas

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.HermiteProductSurjection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalHecke

lemma map_cst (R : Type) [CommRing R] {n : ℕ} (C : Fin n → Fin n → ℕ) :
    (Int.castRingHom R).mapMatrix (cst ℤ C) = cst R C := by
  ext a b
  simp [cst]

theorem main : St_uni → HermiteFormTriangularDet → St_red → HermiteCoprimeFactorisation := by
  intro hU hH hR n m m' D hm hm' hc hD
  have : NeZero m' := ⟨hm'⟩
  have hmm : m * m' ≠ 0 := mul_ne_zero hm hm'
  obtain ⟨hD1, hD2⟩ := hH n (m * m') D hD
  have hDpos : ∀ a, 0 < D a a := fun a => ((hD2 hmm).2 a).1
  have hprod : ∏ a, D a a = m * m' := (Finset.mem_filter.1 hD).2.1
  obtain ⟨hfac, hpc, hpc'⟩ := prods (fun a => D a a) m m' hc hprod
  set c : Fin n → ℕ := fun a => (D a a).gcd m with hcdef
  set c' : Fin n → ℕ := fun a => (D a a).gcd m' with hcdef'
  have hcpos : ∀ a, 0 < c a := fun a => Nat.gcd_pos_of_pos_left _ (hDpos a)
  have hcpos' : ∀ a, 0 < c' a := fun a => Nat.gcd_pos_of_pos_left _ (hDpos a)
  have hinv : ∀ a, ∃ e : ZMod m', (c a : ZMod m') * e = 1 := fun a =>
    (((ZMod.isUnit_iff_coprime (c a) m').2
      (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right _ _) hc)).exists_right_inv)
  choose e he using hinv
  set Y : Matrix (Fin n) (Fin n) (ZMod m') := diagonal e * cst (ZMod m') D with hY
  have hYt : IsUpperTriangularWithDiag Y (fun a => (c' a : ZMod m')) := by
    constructor
    · intro a b hab
      rw [hY, diagonal_mul, (hD1 (ZMod m')).1.1 a b hab, mul_zero]
    · intro a
      have hdd : cst (ZMod m') D a a = ((D a a : ℕ) : ZMod m') := (hD1 (ZMod m')).1.2 a
      show Y a a = (c' a : ZMod m')
      rw [hY, diagonal_mul, hdd]
      have : ((D a a : ℕ) : ZMod m') = (c a : ZMod m') * (c' a : ZMod m') := by
        rw [← Nat.cast_mul]; exact congrArg _ (hfac a)
      rw [this, ← mul_assoc, mul_comm (e a), he a, one_mul]
  obtain ⟨u', C', hu', hC', hC'd, huY⟩ := hR n (ZMod m') c' Y hcpos' hYt (fun b r => exists_lt_dvd_sub_zmod m' (c' b) (hcpos' b) r)
  rw [hpc'] at hC'
  obtain ⟨-, -, w', -, hw'u, -⟩ := hU (ZMod m') n u' hu'
  have hDR : cst (ZMod m') D = diagonal (fun a => (c a : ZMod m')) * w' * cst (ZMod m') C' := by
    rw [← huY, Matrix.mul_assoc, ← Matrix.mul_assoc w', hw'u, Matrix.one_mul, hY, ← Matrix.mul_assoc,
      diagonal_mul_diagonal]
    simp [he]
  obtain ⟨hC1, hC2⟩ := hH n m' C' hC'
  set P : Matrix (Fin n) (Fin n) ℤ := cst ℤ D * (cst ℤ C').adjugate with hP
  have hz : (Int.castRingHom (ZMod m')).mapMatrix P = 0 := by
    rw [hP, map_mul, RingHom.map_adjugate, map_cst, map_cst, hDR, Matrix.mul_assoc, Matrix.mul_adjugate,
      (hC1 (ZMod m')).2, ZMod.natCast_self, zero_smul, Matrix.mul_zero]
  have hdv : ∀ a b, (m' : ℤ) ∣ P a b := fun a b =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa using congrFun (congrFun hz a) b)
  choose X hX using hdv
  have hm'Z : (m' : ℤ) ≠ 0 := by exact_mod_cast hm'
  have hPX : P = (m' : ℤ) • (of X : Matrix (Fin n) (Fin n) ℤ) := by
    ext a b
    simp [hX a b]
  have hXC : (of X : Matrix (Fin n) (Fin n) ℤ) * cst ℤ C' = cst ℤ D := by
    have h1 : P * cst ℤ C' = (m' : ℤ) • cst ℤ D := by
      rw [hP, Matrix.mul_assoc, Matrix.adjugate_mul, (hC1 ℤ).2, Matrix.mul_smul, Matrix.mul_one]
    rw [hPX, Matrix.smul_mul] at h1
    exact smul_right_injective _ hm'Z h1
  have hC'0 : ∀ a, cst ℤ C' a a ≠ 0 := by
    intro a
    have hdd : cst ℤ C' a a = ((C' a a : ℕ) : ℤ) := (hC1 ℤ).1.2 a
    rw [hdd]
    exact_mod_cast ((hC2 hm').2 a).1.ne'
  obtain ⟨hXl, hXd⟩ := tri_of_mul _ _ _ (hC1 ℤ).1.1 hC'0 (hD1 ℤ).1.1 hXC
  have hXt : IsUpperTriangularWithDiag (of X : Matrix (Fin n) (Fin n) ℤ) (fun a => (c a : ℤ)) := by
    refine ⟨hXl, fun a => ?_⟩
    have h := hXd a
    have hd1 : cst ℤ C' a a = ((C' a a : ℕ) : ℤ) := (hC1 ℤ).1.2 a
    have hd2 : cst ℤ D a a = ((D a a : ℕ) : ℤ) := (hD1 ℤ).1.2 a
    rw [hd1, hd2, hC'd a] at h
    show (of X : Matrix (Fin n) (Fin n) ℤ) a a = (c a : ℤ)
    have h2 : ((D a a : ℕ) : ℤ) = (c a : ℤ) * (c' a : ℤ) := by
      rw [← Nat.cast_mul]; exact congrArg _ (hfac a)
    rw [h2] at h
    exact mul_right_cancel₀ (by exact_mod_cast (hcpos' a).ne') h
  obtain ⟨u, C, hu, hC, -, huX⟩ := hR n ℤ c _ hcpos hXt (fun b r => exists_lt_dvd_sub_int (c b) (hcpos b) r)
  rw [hpc] at hC
  obtain ⟨-, -, w, hw, hwu, -⟩ := hU ℤ n u hu
  refine ⟨C, hC, C', hC', w, hw, ?_⟩
  rw [← huX, ← Matrix.mul_assoc, hwu, Matrix.one_mul, hXC]

end GeneralLinearForms.Proofs₂.HermiteProductSurjection
