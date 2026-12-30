import Gln.ArtinConjecture.GaloisFields.Statements.EtaleLocalStructure.MinimalComplex
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
set_option autoImplicit false
open Matrix
namespace ArtinGaloisProofs.SplittingLiftDenominators

theorem split_field {K : Type} [Field K] {m : ℕ} (E : Matrix (Fin m) (Fin m) K) (hE : E * E = E) :
    ∃ (k : ℕ) (U : Matrix (Fin m) (Fin k) K) (V : Matrix (Fin k) (Fin m) K), V * U = 1 ∧ U * V = E := by
  let f := Matrix.toLin' E
  let e := (Module.finBasis K (LinearMap.range f)).equivFun
  refine ⟨Module.finrank K (LinearMap.range f),
    LinearMap.toMatrix' ((LinearMap.range f).subtype.comp e.symm.toLinearMap),
    LinearMap.toMatrix' (e.toLinearMap.comp f.rangeRestrict), ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    refine congrArg _ (LinearMap.ext fun x => ?_)
    have h : f.rangeRestrict (e.symm x : Fin m → K) = e.symm x := by
      obtain ⟨z, hz⟩ := (e.symm x).2
      apply Subtype.ext
      change f (e.symm x : Fin m → K) = _
      rw [← hz]
      simp [f, hE]
    simp [h]
  · rw [← LinearMap.toMatrix'_comp]
    have : ((LinearMap.range f).subtype.comp e.symm.toLinearMap).comp (e.toLinearMap.comp f.rangeRestrict) = f := by
      ext x
      simp
    rw [this]
    exact LinearMap.toMatrix'_toLin' E

theorem lift_matrix {R K : Type} [CommRing R] [Field K] (φ : R →+* K)
    (hφ : ∀ (ι : Type) [Finite ι] (f : ι → K), ∃ (s : K), s ≠ 0 ∧ ∀ i, ∃ a, φ a = s * f i)
    {m k : ℕ} (M : Matrix (Fin m) (Fin k) K) :
    ∃ (s : K) (P : Matrix (Fin m) (Fin k) R), s ≠ 0 ∧ P.map φ = s • M := by
  obtain ⟨s, hs, h⟩ := hφ (Fin m × Fin k) (fun p => M p.1 p.2)
  choose a ha using h
  exact ⟨s, fun i j => a (i, j), hs, Matrix.ext fun i j => ha (i, j)⟩

theorem denom {A : Type} [CommRing A] (𝔯 : Ideal A) [𝔯.IsPrime] (ι : Type) [Finite ι]
    (f : ι → FractionRing (A ⧸ 𝔯)) :
    ∃ s : FractionRing (A ⧸ 𝔯), s ≠ 0 ∧ ∀ i, ∃ a : A,
      (algebraMap (A ⧸ 𝔯) (FractionRing (A ⧸ 𝔯))).comp (Ideal.Quotient.mk 𝔯) a = s * f i := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (A ⧸ 𝔯)) f
  refine ⟨algebraMap (A ⧸ 𝔯) (FractionRing (A ⧸ 𝔯)) b, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2, fun i => ?_⟩
  obtain ⟨c, hc⟩ := hb i
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  exact ⟨a, by rw [RingHom.comp_apply, hc]; exact Algebra.smul_def _ _⟩

theorem main {A : Type} [CommRing A] (𝔯 : Ideal A) [𝔯.IsPrime] (m : ℕ) (E : Matrix (Fin m) (Fin m) A)
    (hE : E * E = E) : ∃ u : A, u ∉ 𝔯 ∧ ∃ (k : ℕ) (U : Matrix (Fin m) (Fin k) (Localization.Away u))
      (V : Matrix (Fin k) (Fin m) (Localization.Away u)),
      V * U = 1 ∧ U * V = E.map (algebraMap A (Localization.Away u)) := by
  let φ : A →+* FractionRing (A ⧸ 𝔯) :=
    (algebraMap (A ⧸ 𝔯) (FractionRing (A ⧸ 𝔯))).comp (Ideal.Quotient.mk 𝔯)
  have hmem : ∀ a : A, φ a ≠ 0 → a ∉ 𝔯 := fun a h ha => h (by
    simp [φ, Ideal.Quotient.eq_zero_iff_mem.2 ha])
  have hE' : E.map φ * E.map φ = E.map φ := by rw [← Matrix.map_mul, hE]
  obtain ⟨k, U0, V0, hVU, hUV⟩ := split_field (E.map φ) hE'
  obtain ⟨s, P, hs, hP⟩ := lift_matrix φ (denom 𝔯) U0
  obtain ⟨t, Q, ht, hQ⟩ := lift_matrix φ (denom 𝔯) V0
  set M : Matrix (Fin k) (Fin k) A := Q * E * P with hM
  set δ : A := M.det with hδd
  set J : Matrix (Fin k) (Fin k) A := M.adjugate with hJ
  set Y : Matrix (Fin m) (Fin m) A := E * P * (J * (Q * E)) with hY
  set N : Matrix (Fin m) (Fin m) A := δ • E - Y with hN
  have hMφ : M.map φ = (t * s) • 1 := by
    rw [hM, Matrix.map_mul, Matrix.map_mul, hP, hQ, ← hUV]
    calc t • V0 * (U0 * V0) * (s • U0) = (t * s) • ((V0 * U0) * (V0 * U0)) := by
          simp [Matrix.mul_assoc, smul_smul, mul_comm]
      _ = (t * s) • 1 := by rw [hVU, one_mul]
  have hδ : φ δ ≠ 0 := by
    rw [hδd, RingHom.map_det, RingHom.mapMatrix_apply, hMφ, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (mul_ne_zero ht hs)
  have hJM : J * M = δ • 1 := Matrix.adjugate_mul M
  have hVU' : J * (Q * E) * (E * P) = δ • 1 := by
    rw [← hJM, hM]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc E E, hE]
  have hYY : Y * Y = δ • Y := by
    calc Y * Y = E * P * (J * (Q * E) * (E * P)) * (J * (Q * E)) := by simp [hY, Matrix.mul_assoc]
      _ = δ • Y := by rw [hVU', Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hEY : E * Y = Y := by simp only [hY, ← Matrix.mul_assoc, hE]
  have hYE : Y * E = Y := by simp only [hY, Matrix.mul_assoc, hE]
  have hNN : N * N = δ • N := by
    simp only [hN, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hE, hEY, hYE, hYY, smul_sub]
    abel
  have hYφ : Y.map φ = φ δ • E.map φ := by
    have e1 : J.map φ * ((t * s) • 1) = φ δ • (1 : Matrix (Fin k) (Fin k) _) := by
      rw [← hMφ, ← Matrix.map_mul, hJM]
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [Matrix.mul_smul, Matrix.mul_one] at e1
    rw [hY, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, hP, hQ, ← hUV]
    calc U0 * V0 * (s • U0) * (J.map φ * (t • V0 * (U0 * V0)))
        = U0 * (V0 * U0) * ((t * s) • J.map φ) * ((V0 * U0) * V0) := by
          simp [Matrix.mul_assoc, smul_smul, mul_comm]
      _ = φ δ • (U0 * V0) := by rw [hVU, e1, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hNφ : N.map φ = 0 := by
    ext i j
    have := congrFun (congrFun hYφ i) j
    simp at this
    simp [hN, this]
  set w : A := (δ • (1 : Matrix (Fin m) (Fin m) A) - N).det with hwd
  have hw : φ w ≠ 0 := by
    have : (δ • (1 : Matrix (Fin m) (Fin m) A) - N).map φ = φ δ • 1 := by
      rw [Matrix.map_sub φ (fun a b => map_sub φ a b), hNφ, sub_zero]
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [hwd, RingHom.map_det, RingHom.mapMatrix_apply, this, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ hδ
  refine ⟨δ * w, hmem _ (by rw [map_mul]; exact mul_ne_zero hδ hw), k, ?_⟩
  let g := algebraMap A (Localization.Away (δ * w))
  have hu : IsUnit (g δ) ∧ IsUnit (g w) := by
    rw [← IsUnit.mul_iff, ← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨d, hd⟩ := hu.1
  have hNw : w • N = 0 := by
    have h0 : (δ • (1 : Matrix (Fin m) (Fin m) A) - N) * N = 0 := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hNN, sub_self]
    have := congrArg ((δ • (1 : Matrix (Fin m) (Fin m) A) - N).adjugate * ·) h0
    simpa [← Matrix.mul_assoc, Matrix.adjugate_mul, ← hwd] using this
  have hYg : Y.map g = g δ • E.map g := by
    ext i j
    have h1 : g w * g (N i j) = 0 := by
      rw [← map_mul]
      have := congrFun (congrFun hNw i) j
      simp at this
      rw [this, map_zero]
    have h2 := hu.2.mul_right_eq_zero.1 h1
    simp [hN] at h2
    simpa using (sub_eq_zero.1 h2).symm
  refine ⟨(E * P).map g, (↑d⁻¹ : Localization.Away (δ * w)) • (J * (Q * E)).map g, ?_, ?_⟩
  · rw [Matrix.smul_mul, ← Matrix.map_mul, hVU']
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply, ← hd]
  · rw [Matrix.mul_smul, ← Matrix.map_mul, ← hY, hYg, ← hd, smul_smul, Units.inv_mul, one_smul]

end ArtinGaloisProofs.SplittingLiftDenominators

theorem ArtinGalois.Fam.idempotentImageLocallyFree_holds : ArtinGalois.Fam.IdempotentImageLocallyFree := by
  unfold ArtinGalois.Fam.IdempotentImageLocallyFree
  intro A _ 𝔯 _ m E hE
  exact ArtinGaloisProofs.SplittingLiftDenominators.main 𝔯 m E hE
