import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.OpenLevel
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelGluing
open ArtinGalois.Fam
section htp
variable {R : Type} [CommRing R] {rk rk' : ℕ → ℕ}

theorem mat_ext {a b : ℕ} {A B : Matrix (Fin a) (Fin b) R} (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun x => by simpa [Matrix.toLin'_apply] using h x)

theorem toMatrix_mulVec_eq_apply {a b : ℕ} (g : (Fin b → R) →ₗ[R] (Fin a → R)) (x : Fin b → R) : LinearMap.toMatrix' g *ᵥ x = g x := by
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']

theorem matrixComplex_d_apply (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R) (dd : ∀ i, d (i + 1) * d i = 0) (i : ℕ)
    (x : Fin (rk i) → R) : ((toCC rk d dd).d i (i + 1)).hom x = d i *ᵥ x := by
  simp [toCC, CochainComplex.of_d]
  rfl

def hmx {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R} {dd : ∀ i, d (i + 1) * d i = 0}
    {d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) R} {dd' : ∀ i, d' (i + 1) * d' i = 0} {a b : ℕ}
    (g : (toCC rk d dd).X a ⟶ (toCC rk' d' dd').X b) : Matrix (Fin (rk' b)) (Fin (rk a)) R :=
  LinearMap.toMatrix' (g.hom : (Fin (rk a) → R) →ₗ[R] (Fin (rk' b) → R))

theorem hmx_mulVec {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R} {dd : ∀ i, d (i + 1) * d i = 0}
    {d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) R} {dd' : ∀ i, d' (i + 1) * d' i = 0} {a b : ℕ}
    (g : (toCC rk d dd).X a ⟶ (toCC rk' d' dd').X b) (x : Fin (rk a) → R) : hmx g *ᵥ x = g.hom x :=
  toMatrix_mulVec_eq_apply _ x

theorem matrixFamiliesHomotopic_of {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R} {dd : ∀ i, d (i + 1) * d i = 0}
    {d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) R} {dd' : ∀ i, d' (i + 1) * d' i = 0}
    (φ ψ : toCC rk d dd ⟶ toCC rk' d' dd') (Φ Ψ : ∀ i, Matrix (Fin (rk' i)) (Fin (rk i)) R)
    (hΦ : ∀ i x, (φ.f i).hom x = Φ i *ᵥ x) (hΨ : ∀ i x, (ψ.f i).hom x = Ψ i *ᵥ x) (H : Homotopy φ ψ) :
    MatrixFamiliesHomotopic d d' Φ Ψ := by
  refine ⟨fun i => hmx (H.hom (i + 1) i), ?_, ?_⟩
  · apply mat_ext
    intro x
    have hc := congrArg (fun g => g.hom x) (H.comm 0)
    rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_zero_cochainComplex] at hc
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.coe_comp,
      Function.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply, add_zero] at hc
    dsimp only
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hmx_mulVec]
    have e1 : Φ 0 *ᵥ x = (φ.f 0).hom x := (hΦ 0 x).symm
    have e2 : Ψ 0 *ᵥ x = (ψ.f 0).hom x := (hΨ 0 x).symm
    have e0 : (φ.f 0).hom x = (H.hom (0 + 1) 0).hom (((toCC rk d dd).d 0 (0 + 1)).hom x) + (ψ.f 0).hom x := hc
    rw [e1, e2, e0]
    exact (add_sub_cancel_right _ _).trans (congrArg _ (matrixComplex_d_apply d dd 0 x))
  · intro i
    apply mat_ext
    intro x
    have hc := congrArg (fun g => g.hom x) (H.comm (i + 1))
    rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_succ_cochainComplex] at hc
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.coe_comp,
      Function.comp_apply] at hc
    dsimp only
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmx_mulVec, hmx_mulVec]
    have e1 : Φ (i + 1) *ᵥ x = (φ.f (i + 1)).hom x := (hΦ (i + 1) x).symm
    have e2 : Ψ (i + 1) *ᵥ x = (ψ.f (i + 1)).hom x := (hΨ (i + 1) x).symm
    have e0 : (φ.f (i + 1)).hom x = (H.hom (i + 1 + 1) (i + 1)).hom (((toCC rk d dd).d (i + 1) (i + 1 + 1)).hom x) +
        ((toCC rk' d' dd').d i (i + 1)).hom ((H.hom (i + 1) i).hom x) + (ψ.f (i + 1)).hom x := hc
    rw [e1, e2, e0]
    have e3 := matrixComplex_d_apply d dd (i + 1) x
    have e4 := matrixComplex_d_apply d' dd' i ((H.hom (i + 1) i).hom x)
    exact (add_sub_cancel_right _ _).trans ((add_comm _ _).trans (congrArg₂ (· + ·) e4 (congrArg _ e3)))

theorem MatrixFamiliesHomotopic.map' {A : Type} [CommRing A] {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R}
    {d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) R} {F G : ∀ i, Matrix (Fin (rk' i)) (Fin (rk i)) R}
    (h : MatrixFamiliesHomotopic d d' F G) (φ : R →+* A) :
    MatrixFamiliesHomotopic (fun i => (d i).map φ) (fun i => (d' i).map φ) (fun i => (F i).map φ) (fun i => (G i).map φ) := by
  obtain ⟨k, h0, hs⟩ := h
  refine ⟨fun i => (k i).map φ, ?_, fun i => ?_⟩
  · simp only
    rw [← Matrix.map_mul, ← Matrix.map_sub _ (map_sub φ), h0]
  · simp only
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add φ), ← Matrix.map_sub _ (map_sub φ), hs i]
end htp
end ArtinGaloisProofs.FiniteModelGluing
