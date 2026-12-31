import Mathlib

noncomputable section

namespace PadicSections
namespace G

open MvPolynomial

theorem derivation_aeval_eq_sum_pderiv_smul {K A M : Type} [CommRing K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M] {n : ℕ}
    (D : Derivation K A M) (x : Fin n → A) (Q : MvPolynomial (Fin n) K) :
    D (aeval x Q) = ∑ j, aeval x (pderiv j Q) • D (x j) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have e1 : ∀ j, aeval x (pderiv j (p * X i)) • D (x j)
        = (x i * aeval x (pderiv j p)) • D (x j) + (if i = j then aeval x p • D (x j) else 0) := by
      intro j
      rw [pderiv_mul, pderiv_X, map_add, map_mul, map_mul, aeval_X, add_smul]
      congr 1
      · rw [mul_comm]
      · by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
    rw [Finset.sum_congr rfl (fun j _ => e1 j), Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true, map_mul, aeval_X, Derivation.leibniz, hp,
      Finset.smul_sum, smul_smul]
    rw [add_comm]

theorem eq_zero_of_sum_smul_eq_zero_of_det_ne_zero {F M : Type} [Field F] [AddCommGroup M] [Module F M] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (w : Fin n → M) (hA : A.det ≠ 0)
    (h : ∀ i, ∑ j, A i j • w j = 0) (k : Fin n) : w k = 0 := by
  have e : ∑ i, A.adjugate k i • (∑ j, A i j • w j) = A.det • w k := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have : ∀ j, ∑ i, (A.adjugate k i * A i j) • w j = (A.adjugate * A) k j • w j := by
      intro j; rw [Matrix.mul_apply, Finset.sum_smul]
    simp only [this, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have e2 : A.det • w k = 0 := by rw [← e]; simp [h]
  exact (smul_eq_zero.mp e2).resolve_left hA

theorem mem_range_of_jacobian_det_ne_zero {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed K] {n : ℕ}
    (Q : Fin n → MvPolynomial (Fin n) K) (ℓ : Fin n → L) (hQ : ∀ i, aeval ℓ (Q i) = 0)
    (hdet : (Matrix.of fun i j => aeval ℓ (pderiv j (Q i))).det ≠ 0) :
    ∀ j, ∃ b : K, algebraMap K L b = ℓ j := by
  set F := IntermediateField.adjoin K (Set.range ℓ) with hF
  let ℓ' : Fin n → F := fun j => ⟨ℓ j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hval : ∀ q : MvPolynomial (Fin n) K, F.val (aeval ℓ' q) = aeval ℓ q := by
    intro q; rw [MvPolynomial.comp_aeval_apply]; rfl
  have hQ' : ∀ i, aeval ℓ' (Q i) = 0 := by
    intro i; apply F.val.toRingHom.injective; simp only [AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_zero]; rw [hval]; exact hQ i
  set A : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => aeval ℓ' (pderiv j (Q i))
  have hA : A.det ≠ 0 := by
    intro h0
    apply hdet
    have := RingHom.map_det F.val.toRingHom A
    rw [h0, map_zero] at this
    rw [this]
    congr 1
    ext i j
    simp [A, RingHom.mapMatrix_apply]
    exact (hval _).symm
  let D := KaehlerDifferential.D K F
  have hD : ∀ j, D (ℓ' j) = 0 := by
    apply eq_zero_of_sum_smul_eq_zero_of_det_ne_zero A (fun j => D (ℓ' j)) hA
    intro i
    have := derivation_aeval_eq_sum_pderiv_smul D ℓ' (Q i)
    rw [hQ' i, map_zero] at this
    rw [this]; rfl
  have hall : ∀ x (hx : x ∈ F), D ⟨x, hx⟩ = 0 := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hD j
    | algebraMap r =>
      have : (⟨algebraMap K L r, IntermediateField.algebraMap_mem _ r⟩ : F) = algebraMap K F r := rfl
      rw [this]; exact D.map_algebraMap r
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, add_mem hx hy⟩ : F) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [this, map_add, ihx, ihy, add_zero]
    | inv x hx ih =>
      have : (⟨x⁻¹, inv_mem hx⟩ : F) = (⟨x, hx⟩ : F)⁻¹ := rfl
      rw [this, Derivation.leibniz_inv, ih, smul_zero]
    | mul x y hx hy ihx ihy =>
      have : (⟨x * y, mul_mem hx hy⟩ : F) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [this, Derivation.leibniz, ihx, ihy, smul_zero, smul_zero, add_zero]
  have hsub : Subsingleton (Ω[F⁄K]) := by
    have htop := KaehlerDifferential.span_range_derivation K F
    have hle : Submodule.span F (Set.range (KaehlerDifferential.D K F)) ≤ ⊥ := by
      rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      exact (hall x.1 x.2 : D x = 0)
    rw [htop] at hle
    exact ⟨fun a b => by
      have ha : a = 0 := (Submodule.mem_bot F).mp (hle Submodule.mem_top)
      have hb : b = 0 := (Submodule.mem_bot F).mp (hle Submodule.mem_top)
      rw [ha, hb]⟩
  have hU : Algebra.FormallyUnramified K F := ⟨hsub⟩
  have hE : Algebra.EssFiniteType K F :=
    IntermediateField.essFiniteType_iff.mpr
      (IntermediateField.fg_def.mpr ⟨Set.range ℓ, Set.finite_range ℓ, rfl⟩)
  have hS : Algebra.IsSeparable K F := (Algebra.FormallyUnramified.iff_isSeparable K F).mp hU
  have hbot : F = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic F
  intro j
  have hj : ℓ j ∈ F := IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  rw [hbot, IntermediateField.mem_bot] at hj
  exact hj

end G
end PadicSections
