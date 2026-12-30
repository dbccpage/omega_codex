import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModuleDual.TensorCoordinates
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HighestWeightTensorLattice

theorem poly_eq_zero {K σ : Type} [Field K] [Infinite K] (Q f : MvPolynomial σ K) (hf : f ≠ 0)
    (h : ∀ x : σ → K, MvPolynomial.eval x f ≠ 0 → MvPolynomial.eval x Q = 0) : Q = 0 := by
  have : Q * f = 0 := MvPolynomial.funext fun x => by
    by_cases hx : MvPolynomial.eval x f = 0
    · simp [hx]
    · simp [h x hx]
  exact (mul_eq_zero.1 this).resolve_right hf

theorem stab_transfer {K C : Type} [Field K] [Infinite K] [Field C] (c : K →+* C) {n m : ℕ} {X Y : Type}
    [Fintype X] [Fintype Y] (A : Matrix X (Idx n m) K) (E : Matrix (Idx n m) Y K)
    (hK : ∀ h : GL (Fin n) K, A * Tm n m h.val * E = 0) (g : Matrix (Fin n) (Fin n) C) :
    A.map c * Tm n m g * E.map c = 0 := by
  ext i j
  let P : Matrix X Y (MvPolynomial (Fin n × Fin n) K) := Matrix.map A (MvPolynomial.C : K →+* MvPolynomial (Fin n × Fin n) K) *
    Tm n m (Matrix.mvPolynomialX (Fin n) (Fin n) K) * Matrix.map E (MvPolynomial.C : K →+* MvPolynomial (Fin n × Fin n) K)
  have hev : ∀ {C' : Type} [Field C'] (φ : MvPolynomial (Fin n × Fin n) K →+* C'),
      P.map φ = A.map (φ.comp MvPolynomial.C) * Tm n m ((mvPolynomialX (Fin n) (Fin n) K).map φ) *
        E.map (φ.comp MvPolynomial.C) := by
    intro C' _ φ
    simp only [P, Matrix.map_mul, Matrix.map_map, tensorPowerMatrix_map]
    rfl
  have hQ0 : P i j = 0 := by
    refine poly_eq_zero (P i j) _ (det_mvPolynomialX_ne_zero (Fin n) K) fun x hx => ?_
    have hX : (Matrix.mvPolynomialX (Fin n) (Fin n) K).map (MvPolynomial.eval x) = Matrix.of fun a b => x (a, b) := by
      ext a b; simp [Matrix.mvPolynomialX]
    have hd : (Matrix.of fun a b => x (a, b)).det ≠ 0 := by
      rw [RingHom.map_det] at hx
      simpa [RingHom.mapMatrix_apply, hX] using hx
    have h1 := hK (Matrix.nonsingInvUnit _ (Ne.isUnit hd))
    have h2 : MvPolynomial.eval x (P i j) = (P.map (MvPolynomial.eval x)) i j := rfl
    rw [h2, hev]
    have h3 : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id K := by ext; simp
    rw [h3, hX]
    exact congrFun (congrFun h1 i) j
  have h4 := congrArg (MvPolynomial.eval₂Hom c fun p : Fin n × Fin n => g p.1 p.2) hQ0
  rw [map_zero] at h4
  have h5 : MvPolynomial.eval₂Hom c (fun p : Fin n × Fin n => g p.1 p.2) (P i j) =
      (P.map (MvPolynomial.eval₂Hom c fun p : Fin n × Fin n => g p.1 p.2)) i j := rfl
  rw [h5, hev] at h4
  have h6 : (MvPolynomial.eval₂Hom c fun p : Fin n × Fin n => g p.1 p.2).comp MvPolynomial.C = c := by ext; simp
  have h7 : (mvPolynomialX (Fin n) (Fin n) K).map (MvPolynomial.eval₂Hom c fun p : Fin n × Fin n => g p.1 p.2) = g := by
    ext a b; simp [mvPolynomialX]
  rw [h6, h7] at h4
  simpa using h4

def GenericLowerTriangular (K : Type) [CommRing K] (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K) :=
  Matrix.of fun i j => if j ≤ i then MvPolynomial.X (i, j) else 0

theorem tensorPower_lowestWeight_transfer {K C : Type} [Field K] [Infinite K] [Field C] (c : K →+* C) {n m : ℕ}
    (v : Idx n m → K) (M : ℕ) (e : Fin n → ℕ)
    (hK : ∀ b : GL (Fin n) K, (∀ i j, i < j → b.val i j = 0) → ∀ J,
      (Tm n m b.val *ᵥ v) J * (∏ i, b.val i i) ^ M = (∏ i, b.val i i ^ e i) * v J)
    (b : Matrix (Fin n) (Fin n) C) (hb : ∀ i j, i < j → b i j = 0) (J : Idx n m) :
    (Tm n m b *ᵥ (c ∘ v)) J * (∏ i, b i i) ^ M = (∏ i, b i i ^ e i) * c (v J) := by
  let Q : MvPolynomial (Fin n × Fin n) K := (Tm n m (GenericLowerTriangular K n) *ᵥ (MvPolynomial.C ∘ v)) J *
      (∏ i, GenericLowerTriangular K n i i) ^ M - (∏ i, GenericLowerTriangular K n i i ^ e i) * MvPolynomial.C (v J)
  have hev : ∀ {C' : Type} [Field C'] (φ : MvPolynomial (Fin n × Fin n) K →+* C'),
      φ Q = (Tm n m ((GenericLowerTriangular K n).map φ) *ᵥ ((φ.comp MvPolynomial.C) ∘ v)) J * (∏ i, (GenericLowerTriangular K n).map φ i i) ^ M -
        (∏ i, (GenericLowerTriangular K n).map φ i i ^ e i) * (φ.comp MvPolynomial.C) (v J) := by
    intro C' _ φ
    simp only [Q, map_sub, map_mul, map_pow, map_prod, RingHom.map_mulVec, tensorPowerMatrix_map, Matrix.map_apply]
    rfl
  have hdiag : ∀ (i : Fin n), GenericLowerTriangular K n i i = MvPolynomial.X (i, i) := fun i => by simp [GenericLowerTriangular]
  have hQ0 : Q = 0 := by
    refine poly_eq_zero Q (∏ i, MvPolynomial.X (i, i))
      (Finset.prod_ne_zero_iff.2 fun i _ => MvPolynomial.X_ne_zero _) fun x hx => ?_
    let bx : Matrix (Fin n) (Fin n) K := (GenericLowerTriangular K n).map (MvPolynomial.eval x)
    have hbx : ∀ i j, i < j → bx i j = 0 := fun i j h => by
      simp [bx, GenericLowerTriangular, not_le.2 h]
    have hbd : ∀ i, bx i i = x (i, i) := fun i => by simp [bx, GenericLowerTriangular]
    have hd : bx.det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular bx (fun i j h => hbx i j h)]
      simpa [hbd, map_prod] using hx
    have h1 := hK (Matrix.nonsingInvUnit _ (Ne.isUnit hd)) hbx J
    rw [hev]
    have h3 : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id K := by ext; simp
    rw [h3]
    have h1' : (Tm n m bx *ᵥ v) J * (∏ i, bx i i) ^ M = (∏ i, bx i i ^ e i) * v J := h1
    exact sub_eq_zero.2 h1'
  have h4 := hev (MvPolynomial.eval₂Hom c fun p : Fin n × Fin n => b p.1 p.2)
  rw [hQ0, map_zero] at h4
  have h6 : (MvPolynomial.eval₂Hom c fun p : Fin n × Fin n => b p.1 p.2).comp MvPolynomial.C = c := by ext; simp
  have h7 : (GenericLowerTriangular K n).map (MvPolynomial.eval₂Hom c fun p : Fin n × Fin n => b p.1 p.2) = b := by
    ext i j
    by_cases h : j ≤ i
    · simp [GenericLowerTriangular, h]
    · simp [GenericLowerTriangular, h, hb i j (not_le.1 h)]
  rw [h6, h7] at h4
  exact (sub_eq_zero.1 h4.symm)

end ArtinGaloisProofs.HighestWeightTensorLattice
