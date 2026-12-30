import Gln.ArtinConjecture.GaloisFields.Families.KonigLemma.CompatibleSequence
set_option autoImplicit false
open CategoryTheory Matrix
noncomputable section
namespace ArtinGaloisProofs.KonigInverseSystem

def cxR {R1 R2 : Type} [CommRing R1] [CommRing R2] (rk : ℕ → ℕ) (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R1)
    (dd : ∀ i, d (i + 1) * d i = 0) (φ : R1 →+* R2) : CochainComplex (ModuleCat R2) ℕ :=
  ArtinGalois.Fam.toCC rk (fun i => (d i).map φ) (fun i => by rw [← Matrix.map_mul, dd i, Matrix.map_zero _ (map_zero φ)])

variable {R : Type} [CommRing R]

theorem isMatrixReduction_differential {𝔞 𝔟 : Ideal R} (h : 𝔞 ≤ 𝔟) {R1 : Type} [CommRing R1] (rk : ℕ → ℕ)
    (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R1) (dd : ∀ i, d (i + 1) * d i = 0)
    (φ : R1 →+* R ⧸ 𝔞) (φ' : R1 →+* R ⧸ 𝔟) (hφ : ∀ x, φ' x = Ideal.Quotient.factor h (φ x)) (i j : ℕ) :
    IsMatrixReduction h ((cxR rk d dd φ').d i j).hom ((cxR rk d dd φ).d i j).hom := by
  by_cases hij : i + 1 = j
  · subst hij
    simp only [cxR, ArtinGalois.Fam.toCC, CochainComplex.of_d, ModuleCat.hom_ofHom]
    exact isMatrixReduction_mulVecLin _ _ _ hφ
  · rw [HomologicalComplex.shape _ _ _ hij, HomologicalComplex.shape _ _ _ hij, ModuleCat.hom_zero, ModuleCat.hom_zero]
    exact isMatrixReduction_zero

theorem congr_l {𝔞 𝔟 : Ideal R} {h : 𝔞 ≤ 𝔟} {r s : ℕ} {L1 L2 : (Fin r → R ⧸ 𝔟) →ₗ[R ⧸ 𝔟] (Fin s → R ⧸ 𝔟)}
    {L : (Fin r → R ⧸ 𝔞) →ₗ[R ⧸ 𝔞] (Fin s → R ⧸ 𝔞)} (e : L1 = L2) (hm : IsMatrixReduction h L1 L) : IsMatrixReduction h L2 L := e ▸ hm

theorem htpy_lim (I : ℕ → Ideal R) (I0 : Ideal R) (h0 : ∀ k, I0 ≤ I k) (hs : ∀ k, I (k + 1) ≤ I k)
    (hL : ∀ a : ∀ k, R ⧸ I k, (∀ k, Ideal.Quotient.factor (hs k) (a (k + 1)) = a k) →
      ∃! x : R ⧸ I0, ∀ k, Ideal.Quotient.factor (h0 k) x = a k)
    {R1 R2 : Type} [CommRing R1] [CommRing R2]
    (rk1 : ℕ → ℕ) (d1 : ∀ i, Matrix (Fin (rk1 (i + 1))) (Fin (rk1 i)) R1) (dd1 : ∀ i, d1 (i + 1) * d1 i = 0)
    (rk2 : ℕ → ℕ) (d2 : ∀ i, Matrix (Fin (rk2 (i + 1))) (Fin (rk2 i)) R2) (dd2 : ∀ i, d2 (i + 1) * d2 i = 0)
    (φ1 : ∀ k, R1 →+* R ⧸ I k) (φ10 : R1 →+* R ⧸ I0)
    (hφ1 : ∀ k x, φ1 k x = Ideal.Quotient.factor (h0 k) (φ10 x))
    (φ2 : ∀ k, R2 →+* R ⧸ I k) (φ20 : R2 →+* R ⧸ I0)
    (hφ2 : ∀ k x, φ2 k x = Ideal.Quotient.factor (h0 k) (φ20 x))
    (f g : ∀ k, cxR rk1 d1 dd1 (φ1 k) ⟶ cxR rk2 d2 dd2 (φ2 k))
    (f0 g0 : cxR rk1 d1 dd1 φ10 ⟶ cxR rk2 d2 dd2 φ20)
    (hf : ∀ k q, IsMatrixReduction (h0 k) ((f k).f q).hom (f0.f q).hom)
    (hg : ∀ k q, IsMatrixReduction (h0 k) ((g k).f q).hom (g0.f q).hom)
    (H : ∀ k, Homotopy (f k) (g k))
    (hH : ∀ k q q', IsMatrixReduction (hs k) ((H k).hom q q').hom ((H (k + 1)).hom q q').hom) :
    Nonempty (Homotopy f0 g0) := by
  choose L0 hL0 using fun q q' => exists_lift_isMatrixReduction I I0 h0 hs hL (fun k => ((H k).hom q q').hom) (fun k => hH k q q')
  refine ⟨{ hom := fun q q' => ModuleCat.ofHom (L0 q q'), zero := ?_, comm := ?_ }⟩
  · intro q q' hn
    apply ModuleCat.hom_ext
    have e : ∀ k, ((H k).hom q q').hom = 0 := fun k => by rw [(H k).zero q q' hn]; rfl
    exact eq_of_forall_isMatrixReduction I I0 h0 hs hL (fun k => ((H k).hom q q').hom) (L0 q q') 0 (hL0 q q')
      (fun k => congr_l (e k).symm isMatrixReduction_zero)
  · intro q
    apply ModuleCat.hom_ext
    have hrel : (ComplexShape.up ℕ).Rel q (q + 1) := rfl
    let T0 := (Fin (rk1 q) → R ⧸ I0) →ₗ[R ⧸ I0] (Fin (rk2 q) → R ⧸ I0)
    let Tk := fun k => (Fin (rk1 q) → R ⧸ I k) →ₗ[R ⧸ I k] (Fin (rk2 q) → R ⧸ I k)
    have e0 : (dNext q (fun q q' => ModuleCat.ofHom (L0 q q')) + prevD q (fun q q' => ModuleCat.ofHom (L0 q q'))
        + g0.f q).hom = (id (L0 (q + 1) q ∘ₗ ((cxR rk1 d1 dd1 φ10).d q (q + 1)).hom) : T0)
          + (id (((cxR rk2 d2 dd2 φ20).d (q - 1) q).hom ∘ₗ L0 q (q - 1)) : T0) + (id (g0.f q).hom : T0) := by
      rw [dNext_eq _ hrel, prevD_nat]; rfl
    have ek : ∀ k, ((f k).f q).hom =
        (id (((H k).hom (q + 1) q).hom ∘ₗ ((cxR rk1 d1 dd1 (φ1 k)).d q (q + 1)).hom) : Tk k)
          + (id (((cxR rk2 d2 dd2 (φ2 k)).d (q - 1) q).hom ∘ₗ ((H k).hom q (q - 1)).hom) : Tk k)
          + (id ((g k).f q).hom : Tk k) := by
      intro k; rw [(H k).comm q, dNext_eq _ hrel, prevD_nat]; rfl
    refine (eq_of_forall_isMatrixReduction I I0 h0 hs hL (fun k => ((f k).f q).hom) _ _ (fun k => hf k q)
      (fun k => congr_l (ek k).symm ?_)).trans e0.symm
    exact isMatrixReduction_add (isMatrixReduction_add (isMatrixReduction_comp (isMatrixReduction_differential (h0 k) rk1 d1 dd1 φ10 (φ1 k) (hφ1 k) _ _) (hL0 (q + 1) q k))
      (isMatrixReduction_comp (hL0 q (q - 1) k) (isMatrixReduction_differential (h0 k) rk2 d2 dd2 φ20 (φ2 k) (hφ2 k) _ _))) (hg k q)

end ArtinGaloisProofs.KonigInverseSystem
