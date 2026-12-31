import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.EquivariantLift.MatrixBasisExpansion

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

theorem scaledEigenProjection_eig2 {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι K) (ζ : K) (n e : ℕ) (v : ι → K) (hD : D ^ n = 1) (hz : ζ ≠ 0)
    (hζ : ζ ^ n = 1) :
    D *ᵥ ScaledEigenProjection D ζ⁻¹ n e v = ζ ^ e • ScaledEigenProjection D ζ⁻¹ n e v := by
  have hμ : (ζ⁻¹) ^ n = 1 := by rw [inv_pow, hζ, inv_one]
  have h := scaledEigenProjection_eig D ζ⁻¹ n e v hD hμ
  calc D *ᵥ ScaledEigenProjection D ζ⁻¹ n e v
      = ζ ^ e • (ζ⁻¹ ^ e • (D *ᵥ ScaledEigenProjection D ζ⁻¹ n e v)) := by
        rw [smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hz), one_smul]
    _ = ζ ^ e • ScaledEigenProjection D ζ⁻¹ n e v := by rw [h]

theorem vectorScalarExt_mem_primitiveSubmodule {p : ℕ} [Fact p.Prime] {g : ℕ} {k : Type} [Field k]
    {ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]} {χ : AbsGaloisGroup k →* ℤ_[p]ˣ}
    {q m m0 : ℕ} {Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]} {ζ : PadicAlgCl p}
    {P : Subgroup (AbsGaloisGroup k)} {d : ℕ} {κ : Fin d → (P →* (PadicAlgCl p)ˣ)}
    {w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p)}
    (hW : WildOut p g k ρ χ q m m0 Dt ζ P d κ w) (u : Fin g × Bool → ℤ_[p])
    (hu : MemPrimitivePart q m Dt u) : L9_ext u ∈ PrimitiveSubmodule q m d w := by
  obtain ⟨hq, -, -, hm0, hm0m, -, hDt, -, hζ, -, -, -, -, hspan, -⟩ := hW
  have hm : 1 ≤ m := le_trans hm0 hm0m
  have hq0 : q ≠ 0 := hq.ne_zero
  have hn : 0 < q ^ m := pow_pos hq.pos m
  have hD : PadicAlgClMatrix Dt ^ (q ^ m) = 1 := by rw [← extM_pow, hDt, matrixScalarExt_one]
  have hz : ζ ≠ 0 := hζ.ne_zero hn.ne'
  have hv := prim_ext hu
  have hsum := scaledEigenProjection_sum (PadicAlgClMatrix Dt) ζ⁻¹ (q ^ m) hζ.inv (L9_ext u) hn
  have hnK : ((q ^ m : ℕ) : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdec : L9_ext u = ((q ^ m : ℕ) : PadicAlgCl p)⁻¹ •
      ∑ e ∈ Finset.range (q ^ m), ScaledEigenProjection (PadicAlgClMatrix Dt) ζ⁻¹ (q ^ m) e (L9_ext u) := by
    rw [hsum, smul_smul, inv_mul_cancel₀ hnK, one_smul]
  rw [hdec]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun e he => ?_)
  by_cases hqe : q ∣ e
  · rw [scaledEigenProjection_zero (PadicAlgClMatrix Dt) ζ q m e _ hD hζ hq0 hm hqe hv]
    exact Submodule.zero_mem _
  · have hcop : Nat.Coprime e (q ^ m) := (hq.coprime_iff_not_dvd.2 hqe).symm.pow_right _
    have hunit : IsUnit (e : ZMod (q ^ m)) := (ZMod.isUnit_iff_coprime e (q ^ m)).mpr hcop
    have hval : (e : ZMod (q ^ m)).val = e := ZMod.val_natCast_of_lt (Finset.mem_range.mp he)
    have heig := scaledEigenProjection_eig2 (PadicAlgClMatrix Dt) ζ (q ^ m) e (L9_ext u) hD hz hζ.pow_eq_one
    have heig' : PadicAlgClMatrix Dt *ᵥ ScaledEigenProjection (PadicAlgClMatrix Dt) ζ⁻¹ (q ^ m) e (L9_ext u) =
        ζ ^ (e : ZMod (q ^ m)).val • ScaledEigenProjection (PadicAlgClMatrix Dt) ζ⁻¹ (q ^ m) e (L9_ext u) := by
      rw [hval]; exact heig
    have hmem := hspan (e : ZMod (q ^ m)) (W_high_of_unit hq hm hm0m hunit) _ heig'
    unfold PrimitiveSubmodule
    refine Submodule.span_mono ?_ hmem
    rintro _ ⟨i, rfl⟩
    exact ⟨(⟨(e : ZMod (q ^ m)), hunit⟩, i), rfl⟩

noncomputable def MatrixMapScalarExtension {p : ℕ} [Fact p.Prime] {g : ℕ}
    (Φ : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p] →ₗ[ℤ_[p]] (Fin g × Bool → ℤ_[p])) :
    Matrix (Fin g × Bool) (Fin g × Bool) (PadicAlgCl p) →ₗ[PadicAlgCl p]
      (Fin g × Bool → PadicAlgCl p) where
  toFun X := ∑ a, ∑ b, X a b • L9_ext (Φ (Matrix.single a b 1))
  map_add' X Y := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem matrixMapScalarExtension_ext {p : ℕ} [Fact p.Prime] {g : ℕ}
    (Φ : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p] →ₗ[ℤ_[p]] (Fin g × Bool → ℤ_[p]))
    (X : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) :
    MatrixMapScalarExtension Φ (PadicAlgClMatrix X) = L9_ext (Φ X) := by
  rw [Phi_exp Φ X, vectorScalarExt_sum]
  simp only [vectorScalarExt_sum, vectorScalarExt_map_smul]
  rfl

theorem matrixMapScalarExtension_eq {p : ℕ} [Fact p.Prime] {g : ℕ}
    (Φ : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p] →ₗ[ℤ_[p]] (Fin g × Bool → ℤ_[p]))
    (A A' : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (hΦ : ∀ X, Φ (A * X * A') = A *ᵥ Φ X)
    (X : Matrix (Fin g × Bool) (Fin g × Bool) (PadicAlgCl p)) :
    MatrixMapScalarExtension Φ (PadicAlgClMatrix A * X * PadicAlgClMatrix A') = PadicAlgClMatrix A *ᵥ MatrixMapScalarExtension Φ X := by
  set L1 := (MatrixMapScalarExtension Φ).comp ((LinearMap.mulRight (PadicAlgCl p) (PadicAlgClMatrix A')).comp
    (LinearMap.mulLeft (PadicAlgCl p) (PadicAlgClMatrix A))) with hL1
  set L2 := (Matrix.mulVecLin (PadicAlgClMatrix A)).comp (MatrixMapScalarExtension Φ) with hL2
  have h1 : ∀ Y, MatrixMapScalarExtension Φ (PadicAlgClMatrix A * Y * PadicAlgClMatrix A') = L1 Y := fun Y => rfl
  have h2 : ∀ Y, PadicAlgClMatrix A *ᵥ MatrixMapScalarExtension Φ Y = L2 Y := fun Y => rfl
  rw [h1, h2, Phi_exp L1 X, Phi_exp L2 X]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  rw [← h1, ← h2, ← extM_single, ← matrixScalarExt_map_mul, ← matrixScalarExt_map_mul, matrixMapScalarExtension_ext,
    matrixMapScalarExtension_ext, hΦ, matrixScalarExt_mulVec_vectorScalarExt]

end Y
end PadicSections
