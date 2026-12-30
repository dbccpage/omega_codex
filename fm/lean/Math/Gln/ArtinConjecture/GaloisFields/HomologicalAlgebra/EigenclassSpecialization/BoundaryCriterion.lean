import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Module.Projective
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BoundaryCriterion

theorem mat_ext {F : Type} [Field F] {m n : Type} [Fintype n] (X Y : Matrix m n F)
    (h : ∀ v, X *ᵥ v = Y *ᵥ v) : X = Y := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

theorem ginv {F : Type} [Field F] {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n F) :
    ∃ G : Matrix n m F, A * G * A = A := by
  set f := Matrix.toLin' A
  obtain ⟨h, hh⟩ := f.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict f)
  obtain ⟨p, hp⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective
    (LinearMap.range f).ker_subtype
  refine ⟨LinearMap.toMatrix' (h ∘ₗ p), mat_ext _ _ fun v => ?_⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  have e1 : p (A *ᵥ v) = ⟨A *ᵥ v, v, rfl⟩ := LinearMap.congr_fun hp ⟨A *ᵥ v, v, rfl⟩
  have e2 : ∀ y : LinearMap.range f, A *ᵥ (h y) = (y : m → F) := fun y =>
    congrArg Subtype.val (LinearMap.congr_fun hh y)
  rw [LinearMap.comp_apply, e1, e2]

theorem factor {F : Type} [Field F] {m p q : Type} [Fintype m] [Fintype p] [Fintype q]
    (A : Matrix p m F) (Φ : Matrix q m F) (h : ∀ v, Φ *ᵥ v = 0 → A *ᵥ v = 0) :
    ∃ Ψ : Matrix p q F, A = Ψ * Φ := by
  obtain ⟨G, hG⟩ := ginv Φ
  refine ⟨A * G, mat_ext _ _ fun v => ?_⟩
  have h1 : Φ *ᵥ (v - G *ᵥ (Φ *ᵥ v)) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hG, sub_self]
  have h2 := h _ h1
  rw [Matrix.mulVec_sub, sub_eq_zero, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h2
  exact h2

theorem stab {F : Type} [Field F] {n m : ℕ} (A : Matrix (Fin n) (Fin n) F) (D : Matrix (Fin n) (Fin m) F)
    (hA : ∃ A0 : Matrix (Fin m) (Fin m) F, A * D = D * A0) (v : Fin n → F) (j : ℕ)
    (hv : (A ^ j) *ᵥ v ∈ LinearMap.range D.mulVecLin) :
    (A ^ n) *ᵥ v ∈ LinearMap.range D.mulVecLin := by
  obtain ⟨A0, hA0⟩ := hA
  set p := LinearMap.range D.mulVecLin
  have hle : p ≤ p.comap A.mulVecLin := by
    rintro _ ⟨u, rfl⟩
    exact ⟨A0 *ᵥ u, by simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hA0]⟩
  set g := p.mapQ p A.mulVecLin hle
  have key : ∀ (k : ℕ) (w : Fin n → F), (g ^ k) (p.mkQ w) = p.mkQ ((A ^ k) *ᵥ w) := by
    intro k
    induction k with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      rw [pow_succ, Module.End.mul_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
        Matrix.mulVecLin_apply, ← Submodule.mkQ_apply, ih, pow_succ, ← Matrix.mulVec_mulVec]
  have hmem : ∀ w, w ∈ p ↔ p.mkQ w = 0 := fun w => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rw [hmem] at hv ⊢
  rw [← key] at hv ⊢
  have h1 : p.mkQ v ∈ LinearMap.ker (g ^ j) := hv
  have h2 := Module.End.ker_pow_le_ker_pow_finrank g j h1
  have hfr : Module.finrank F ((Fin n → F) ⧸ p) ≤ n := by
    have := Submodule.finrank_quotient_le p
    simpa using this
  have hpow : g ^ n = g ^ (n - Module.finrank F ((Fin n → F) ⧸ p)) *
      g ^ Module.finrank F ((Fin n → F) ⧸ p) := by
    rw [← pow_add, Nat.sub_add_cancel hfr]
  rw [LinearMap.mem_ker] at h2
  rw [hpow, Module.End.mul_apply, h2, map_zero]

theorem clearM {Λ : Type} [CommRing Λ] [IsDomain Λ] {m n : Type} [Fintype m] [Fintype n]
    (X : Matrix m n (FractionRing Λ)) : ∃ e : Λ, e ≠ 0 ∧ ∃ X' : Matrix m n Λ,
      X'.map (algebraMap Λ (FractionRing Λ)) = algebraMap Λ (FractionRing Λ) e • X := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors Λ)
    (Finset.univ : Finset (m × n)) (fun p => X p.1 p.2)
  refine ⟨b, nonZeroDivisors.coe_ne_zero b,
    Matrix.of fun i j => (hb (i, j) (Finset.mem_univ _)).choose, ?_⟩
  ext i j
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply]
  rw [(hb (i, j) (Finset.mem_univ _)).choose_spec, Algebra.smul_def, smul_eq_mul]

theorem clearV {Λ : Type} [CommRing Λ] [IsDomain Λ] {n : Type} [Fintype n]
    (X : n → FractionRing Λ) : ∃ e : Λ, e ≠ 0 ∧ ∃ X' : n → Λ,
      algebraMap Λ (FractionRing Λ) ∘ X' = algebraMap Λ (FractionRing Λ) e • X := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors Λ)
    (Finset.univ : Finset n) X
  refine ⟨b, nonZeroDivisors.coe_ne_zero b, fun i => (hb i (Finset.mem_univ _)).choose, ?_⟩
  funext i
  simp only [Function.comp_apply, Pi.smul_apply]
  rw [(hb i (Finset.mem_univ _)).choose_spec, Algebra.smul_def, smul_eq_mul]

theorem sp {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {m n : Type} [Fintype n]
    (A : Matrix m n R) (v : n → R) : f ∘ (A *ᵥ v) = A.map f *ᵥ (f ∘ v) :=
  funext fun i => RingHom.map_mulVec f A v i

theorem matrix_map_smul_ringHom₁₀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {m n : Type}
    (c : R) (A : Matrix m n R) : (c • A).map f = f c • A.map f := by
  ext i j; simp

theorem bd_iff {Λ F : Type} [CommRing Λ] [Field F] (f : Λ →+* F) {r0 r1 : ℕ}
    (D0 : Matrix (Fin r1) (Fin r0) Λ) (G : Matrix (Fin r0) (Fin r1) Λ) (g : Λ)
    (hG : D0 * G * D0 = g • D0) (hg : f g ≠ 0) (y : Fin r1 → F) :
    y ∈ LinearMap.range (D0.map f).mulVecLin ↔
      (g • (1 : Matrix (Fin r1) (Fin r1) Λ) - D0 * G).map f *ᵥ y = 0 := by
  have hGf : D0.map f * G.map f * D0.map f = f g • D0.map f := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hG, matrix_map_smul_ringHom₁₀]
  have hP : (g • (1 : Matrix (Fin r1) (Fin r1) Λ) - D0 * G).map f =
      f g • (1 : Matrix (Fin r1) (Fin r1) F) - D0.map f * G.map f := by
    rw [← RingHom.mapMatrix_apply, map_sub, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      Matrix.map_mul, matrix_map_smul_ringHom₁₀, Matrix.map_one _ f.map_zero f.map_one]
  rw [hP]
  constructor
  · rintro ⟨u, rfl⟩
    have h0 : (f g • (1 : Matrix (Fin r1) (Fin r1) F) - D0.map f * G.map f) * D0.map f = 0 := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hGf, sub_self]
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h0, Matrix.zero_mulVec]
  · intro h
    refine ⟨(f g)⁻¹ • (G.map f *ᵥ y), ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← h, inv_smul_smul₀ hg]

end ArtinGaloisProofs.BoundaryCriterion
