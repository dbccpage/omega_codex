import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.HermiteCosets
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.ZetaIntegral.OnePlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology MatrixGroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.HermiteCosetSurjectivity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SymmetricFunctions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ClassicalHecke

theorem transposeInv_mul₃ {R : Type} [CommRing R] {n : ℕ} (g h : GL (Fin n) R) : transposeInverse₃ (g * h) = transposeInverse₃ g * transposeInverse₃ h := Units.ext (transpose_mul _ _)
theorem transposeInv_transposeInv₅ {R : Type} [CommRing R] {n : ℕ} (g : GL (Fin n) R) : transposeInverse₃ (transposeInverse₃ g) = g := Units.ext (transpose_transpose _)

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → LocalSphericalIntegrals.LocalHaarMeasureProperties → SymmetricFunctions.LocalIwasawaDecomposition₃ → ClassicalHecke.St_uni → ClassicalHecke.HermiteFormTriangularDet → ClassicalHecke.HermiteFormMatrixEntries → ClassicalHecke.St_red → ClassicalHecke.St_q3 → ClassicalHecke.HermiteCosetSurjective := by
  intro hB hC hmuv hiwa huni hher0 hher1 hred hq3 n p k v x hp hq hInv hod
  have B := hB ℚ
  have C := hC ℚ n
  obtain ⟨⟨ϖ, hϖp, hϖ⟩, -, -, happ, -⟩ := hq3 v p hp hq
  obtain ⟨l, ⟨y, κ0, hy, hκ0, hx⟩, -⟩ := hiwa ℚ v n ϖ hϖ (transposeInverse₃ x)
  have hP : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hnp : ‖(p : v.adicCompletion ℚ)‖ = (p : ℝ)⁻¹ := by
    rw [← hϖp, ((B.nrm v ϖ.val).2.1 1).1 hϖ, hq, _root_.zpow_neg_one]
  obtain ⟨Bg, hBdef⟩ : ∃ Bg, Bg = (dg fun j => ϖ ^ l j)⁻¹ * y⁻¹ := ⟨_, rfl⟩
  have hBg : Bg = κ0 * (transposeInverse₃ x)⁻¹ := by rw [hBdef, hx]; group
  have hBval : Bg.val = κ0.val * x.valᵀ := by rw [hBg]; rfl
  have hBint : ∀ a b, Bg.val a b ∈ v.adicCompletionIntegers ℚ := by
    intro a b
    rw [hBval, Matrix.mul_apply]
    exact sum_mem fun c _ => mul_mem ((B.nrm v _).1.1 ((C.ko v κ0).1 hκ0 a c).1) ((B.nrm v _).1.1 (hInv b c))
  have hyU : IsUpperUnipotent y.val := ⟨fun a b h => by simpa [h.ne'] using hy a b h.le, fun a => by simpa using hy a a le_rfl⟩
  obtain ⟨-, -, w, hw, -, hyw⟩ := huni _ n y.val hyU
  have hyi : (y⁻¹ : GL (Fin n) (v.adicCompletion ℚ)).val = w := by
    calc (y⁻¹ : GL (Fin n) (v.adicCompletion ℚ)).val = (y⁻¹ : GL (Fin n) (v.adicCompletion ℚ)).val * (y.val * w) := by rw [hyw, mul_one]
      _ = w := by rw [← mul_assoc, Units.inv_mul, one_mul]
  have hBe : ∀ a b, Bg.val a b = ((ϖ ^ l a)⁻¹ : (v.adicCompletion ℚ)ˣ).val * w a b := by
    intro a b
    rw [hBdef, Units.val_mul, hyi]
    show (diagonal (fun i => (((ϖ ^ l i)⁻¹ : (v.adicCompletion ℚ)ˣ) : v.adicCompletion ℚ)) * w) a b = _
    rw [Matrix.diagonal_mul]
  have hval : ∀ a, ((ϖ ^ l a)⁻¹ : (v.adicCompletion ℚ)ˣ).val = (p : v.adicCompletion ℚ) ^ (-l a) := by
    intro a
    rw [← _root_.zpow_neg, Units.val_zpow_eq_zpow_val, hϖp]
  have hl : ∀ a, l a ≤ 0 := by
    intro a
    by_contra h
    push Not at h
    have h1 : ‖(p : v.adicCompletion ℚ) ^ (-l a)‖ ≤ 1 := by
      have := (B.nrm v _).1.2 (hBint a a)
      rwa [hBe, hw.2 a, mul_one, hval] at this
    rw [norm_zpow, hnp, _root_.inv_zpow', neg_neg] at h1
    exact absurd h1 (not_le.2 (one_lt_zpow₀ hP h))
  obtain ⟨E, hE⟩ : ∃ E : Fin n → ℕ, ∀ a, (E a : ℤ) = -l a := ⟨fun a => (-l a).toNat, fun a => Int.toNat_of_nonneg (by have := hl a; omega)⟩
  have hval' : ∀ a, ((ϖ ^ l a)⁻¹ : (v.adicCompletion ℚ)ˣ).val = (p : v.adicCompletion ℚ) ^ E a := by
    intro a; rw [hval, ← hE, zpow_natCast]
  obtain ⟨X, hX⟩ : ∃ X : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers ℚ), ∀ a b, (X a b : v.adicCompletion ℚ) = Bg.val a b :=
    ⟨fun a b => ⟨Bg.val a b, hBint a b⟩, fun _ _ => rfl⟩
  have htri : IsUpperTriangularWithDiag X (fun a => ((p ^ E a : ℕ) : v.adicCompletionIntegers ℚ)) := by
    refine ⟨fun a b h => Subtype.ext ?_, fun a => Subtype.ext ?_⟩
    · rw [hX, hBe, hw.1 a b h, mul_zero]; rfl
    · rw [hX, hBe, hw.2 a, mul_one, hval']; push_cast; rfl
  obtain ⟨u, Cc, hu, hCm, -, huX⟩ := hred n _ (fun a => p ^ E a) X (fun b => pow_pos hp.pos _) htri (fun b r => happ (E b) r)
  obtain ⟨hudet, -, u', -, hu'u, huu'⟩ := huni _ n u hu
  have hXmap : X.map (v.adicCompletionIntegers ℚ).subtype = Bg.val := Matrix.ext fun a b => hX a b
  have hmapC : (cst (v.adicCompletionIntegers ℚ) Cc).map (v.adicCompletionIntegers ℚ).subtype = cst (v.adicCompletion ℚ) Cc := by
    refine Matrix.ext fun a b => ?_
    simp [cst]
  have hUB : (u.map (v.adicCompletionIntegers ℚ).subtype) * Bg.val = cst (v.adicCompletion ℚ) Cc := by
    rw [← hXmap, ← Matrix.map_mul, huX, hmapC]
  have hprod : ∏ a, p ^ E a = p ^ k := by
    have h1 : (cst (v.adicCompletion ℚ) Cc).det = ((∏ a, p ^ E a : ℕ) : v.adicCompletion ℚ) := ((hher0 n _ Cc hCm).1 _).2
    have h2 : (u.map (v.adicCompletionIntegers ℚ).subtype).det = 1 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hudet, map_one]
    rw [← hUB, Matrix.det_mul, h2, one_mul, hBval, Matrix.det_mul, Matrix.det_transpose, Finset.prod_pow_eq_pow_sum] at h1
    have h3 := congrArg norm h1
    have h4 : ‖x.val.det‖ = (p : ℝ) ^ (-(k : ℤ)) := by
      have := ((hmuv ℚ v).2.2.2.1 (GeneralLinearGroup.det x)).2.1
      rw [hod, hq] at this
      exact this
    rw [norm_mul, GeneralLinearForms.Proofs₂.LocalZetaInvariantMeasure.norm_det_of_mem_maximalCompact₉ hκ0, one_mul, h4, Nat.cast_pow, norm_pow, hnp, inv_pow, _root_.zpow_neg, zpow_natCast] at h3
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    exact (pow_right_injective₀ (by linarith) hP.ne' (inv_injective h3)).symm
  rw [hprod] at hCm
  have hunit : IsUnit ((p ^ k : ℕ) : v.adicCompletion ℚ) := by
    rw [Nat.cast_pow, ← hϖp]; exact (ϖ ^ k).isUnit
  have hgl := (hher1 n _ Cc hCm).2 (v.adicCompletion ℚ) hunit
  obtain ⟨Ug, hUg, hUgv⟩ : ∃ Ug ∈ KO v n, Ug.val = u.map (v.adicCompletionIntegers ℚ).subtype :=
    ⟨GeneralLinearGroup.map (v.adicCompletionIntegers ℚ).subtype ⟨u, u', huu', hu'u⟩, ⟨_, rfl⟩, rfl⟩
  have heq : natMatrixToGL (v.adicCompletion ℚ) Cc = Ug * κ0 * (transposeInverse₃ x)⁻¹ := by
    rw [mul_assoc, ← hBg]
    exact Units.ext (by rw [hgl, Units.val_mul, hUgv, hUB])
  have hkt : ∀ z ∈ KO v n, transposeInverse₃ z ∈ KO v n := fun z hz =>
    (C.ko v _).2 fun a b => ⟨((C.ko v z).1 hz b a).2, ((C.ko v z).1 hz b a).1⟩
  refine ⟨Cc, hCm, (transposeInverse₃ (κ0⁻¹ * Ug⁻¹))⁻¹, inv_mem (hkt _ (mul_mem (inv_mem hκ0) (inv_mem hUg))), ?_⟩
  have h5 : (natMatrixToGL (v.adicCompletion ℚ) Cc)⁻¹ = transposeInverse₃ x * (κ0⁻¹ * Ug⁻¹) := by rw [heq]; group
  rw [h5, transposeInv_mul₃, transposeInv_transposeInv₅, mul_inv_cancel_right]

end GeneralLinearForms.Proofs₂.HermiteCosetSurjectivity
