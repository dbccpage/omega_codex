import Gln.ArtinConjecture.GaloisFields.Families.MonomialAxis.MonomialRepresentation
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_ax
open ArtinGalois.Fam (Base Datum Coef F0)
open DworkFamily.St (AbsGaloisRat Gal)
open ArtinSoluble ArtinSoluble.R ArtinGalois.ReciprocityTheoremAssembly

variable {B : Base} {D : Datum B} (A : F0 D) {Δ : ArtinGalois.ReciprocityTheoremAssembly.FamilySystemData B} {S : Setting B.p} (f : ArtinGalois.ReciprocityTheoremAssembly.Fits Δ A S)

def hL (j : ZMod B.p) : 𝔾 B.p := ofAbsGaloisRat B.p (tj A j)

include f in
theorem hL_mem_K (j : ZMod B.p) : hL A j ∈ S.K := (f.K _).2 (by rw [hL, toAbsGaloisRat_ofAbsGaloisRat]; exact cosetRepresentative_mem_gal A j)

include f in
theorem act_liftedRepresentative_zero (j b : ZMod B.p) : S.act (hL A j) 0 = j := by
  rw [act_eq A f (hL_mem_K A f j), hL, toAbsGaloisRat_ofAbsGaloisRat, affineIndexAction, cocycle_cosetRepresentative]; ring

include f in
theorem xi_decomp {g : 𝔾 B.p} (hg : g ∈ S.K) (b : ZMod B.p) :
    S.ξ b g = S.ξ 0 (hL A (S.act g b)) * S.ξ 0 ((hL A (S.act g b))⁻¹ * g * hL A b) * (S.ξ 0 (hL A b))⁻¹ := by
  set a := S.act g b
  have ha := hL_mem_K A f a
  have hb := hL_mem_K A f b
  have e1 : S.ξ 0 ((hL A a)⁻¹ * (g * hL A b)) = S.ξ a (hL A a)⁻¹ * S.ξ 0 (g * hL A b) := by
    rw [xi_mul 0 (inv_mem ha) (mul_mem hg hb), act_mul (S.K_le_F hg) (S.K_le_F hb), act_liftedRepresentative_zero A f b 0]
  have e2 : S.ξ 0 (g * hL A b) = S.ξ b g * S.ξ 0 (hL A b) := by
    rw [xi_mul 0 hg hb, act_liftedRepresentative_zero A f b 0]
  have e3 : S.ξ a (hL A a)⁻¹ * S.ξ 0 (hL A a) = 1 := by
    have := xi_mul (S := S) 0 (inv_mem ha) ha
    rw [inv_mul_cancel, xi_one, act_liftedRepresentative_zero A f a 0] at this
    exact this.symm
  rw [mul_assoc (hL A a)⁻¹, e1, e2]
  have e3' : S.ξ a (hL A a)⁻¹ = (S.ξ 0 (hL A a))⁻¹ := eq_inv_of_mul_eq_one_left e3
  rw [e3']; group

include f in
theorem liftedRepresentative_inv_mul_mul_mem {g : 𝔾 B.p} (hg : g ∈ S.K) (b : ZMod B.p) : (hL A (S.act g b))⁻¹ * g * hL A b ∈ S.K :=
  mul_mem (mul_mem (inv_mem (hL_mem_K A f _)) hg) (hL_mem_K A f b)

include f in
theorem toGQ_hL_inv_mul_mul_hL {g : 𝔾 B.p} (hg : g ∈ S.K) (b : ZMod B.p) :
    toAbsoluteGalois B.p ((hL A (S.act g b))⁻¹ * g * hL A b) = kq A (toAbsoluteGalois B.p g) b := by
  simp only [map_mul, map_inv, hL, toAbsGaloisRat_ofAbsGaloisRat, kq, act_eq A f hg]

include f in
theorem rot_liftedRepresentative_inv_mul_mul {g : 𝔾 B.p} (hg : g ∈ S.K) (b : ZMod B.p) : S.rot ((hL A (S.act g b))⁻¹ * g * hL A b) = 0 := by
  rw [f.rot _ (S.K_le_F (liftedRepresentative_inv_mul_mul_mem A f hg b)), toGQ_hL_inv_mul_mul_hL A f hg b]
  exact (mem_gal_kF_sup_iff_cocycle_eq_zero A (kq_mem_gal_K A (toGQ_mem_gal_of_mem A f hg) b)).1 (kq_mem_gal_sup A (toGQ_mem_gal_of_mem A f hg) b)

variable {c : Coef B} (k : PadicCoefficientRing₂ B.p) (hk : k.O = ArtinGalois.Fam.Oof B c.Ep) (hv : A.ValIn c) (θ : S.W →* (WeightAlgebra k S.d)ˣ)
  (eI : WeightAlgebra k S.d ≃+* A.AxisIwasawaAlgebra c)
  (hC : ∀ (o : k.O) (o' : c.O), o.1 = o'.1 → eI (MvPowerSeries.C o) = algebraMap _ _ o')
  (hθ : ∀ y, eI (θ y) = Iwasawa.of c.O ((Multiplicative.ofAdd fun i => y.toAdd (Fin.cast f.d.symm i)) : A.Wax))
include hC hθ

theorem entry {g : 𝔾 B.p} (hg : g ∈ S.K) (a b : ZMod B.p) :
    rM A k hk hv θ g a b = (θ (S.ξ 0 (hL A a)) : WeightAlgebra k S.d) * eI.symm (A.InducedAxisMatrix c (toAbsoluteGalois B.p g) (sig A a) (sig A b)) *
      ((θ (S.ξ 0 (hL A b)))⁻¹ : (WeightAlgebra k S.d)ˣ) := by
  have hg0 := toGQ_mem_gal_of_mem A f hg
  simp only [rM, F0.InducedAxisMatrix]
  by_cases hab : a = S.act g b
  · have hmem : (A.t (sig A a))⁻¹ * toAbsoluteGalois B.p g * A.t (sig A b) ∈ Gal (D.kF ⊔ A.M) := by
      rw [mem_gal_sup_iff_eq_affineIndexAction A hg0, ← act_eq A f hg]; exact hab
    rw [if_pos hab, if_pos hmem]
    subst hab
    have hy : (A.t (sig A (S.act g b)))⁻¹ * toAbsoluteGalois B.p g * A.t (sig A b) = kq A (toAbsoluteGalois B.p g) b := by
      rw [kq, ← act_eq A f hg]; rfl
    rw [hy, map_mul]
    have hyH := kq_mem_gal_sup A hg0 b
    have e1 : eI.symm (algebraMap c.O (A.AxisIwasawaAlgebra c) (A.psiIntegral c (kq A (toAbsoluteGalois B.p g) b))) =
        MvPowerSeries.C (monomialCocycle₂ A k hk hv b g : k.O) := by
      rw [RingEquiv.symm_apply_eq, hC]
      rw [monomialCocycle_of_mem A k hk hv hg0, F0.psiIntegral, dif_pos (hv _ hyH)]
      rfl
    have e2 : eI.symm (Iwasawa.of c.O (A.xi (kq A (toAbsoluteGalois B.p g) b))) =
        (θ (S.ξ 0 ((hL A (S.act g b))⁻¹ * g * hL A b)) : WeightAlgebra k S.d) := by
      rw [RingEquiv.symm_apply_eq, hθ]
      congr 1
      rw [F0.xi]
      congr 1
      funext i
      rw [f.ξ _ (liftedRepresentative_inv_mul_mul_mem A f hg b) (rot_liftedRepresentative_inv_mul_mul A f hg b), toGQ_hL_inv_mul_mul_hL A f hg b]
      simp
    rw [e1, e2, xi_decomp A f hg b, map_mul, map_mul, Units.val_mul, Units.val_mul, map_inv]
    ring
  · have hmem : (A.t (sig A a))⁻¹ * toAbsoluteGalois B.p g * A.t (sig A b) ∉ Gal (D.kF ⊔ A.M) := by
      rw [mem_gal_sup_iff_eq_affineIndexAction A hg0, ← act_eq A f hg]; exact hab
    rw [if_neg hab, if_neg hmem]; simp

omit hC hθ in
def DiagonalChangeOfBasis : (Matrix (ZMod B.p) (ZMod B.p) (WeightAlgebra k S.d))ˣ where
  val := Matrix.diagonal fun j => (θ (S.ξ 0 (hL A j)) : WeightAlgebra k S.d)
  inv := Matrix.diagonal fun j => (((θ (S.ξ 0 (hL A j)))⁻¹ : (WeightAlgebra k S.d)ˣ) : WeightAlgebra k S.d)
  val_inv := by rw [Matrix.diagonal_mul_diagonal]; simp
  inv_val := by rw [Matrix.diagonal_mul_diagonal]; simp

theorem rM_eq_conj_induced {g : 𝔾 B.p} (hg : g ∈ S.K) :
    rM A k hk hv θ g = (DiagonalChangeOfBasis A k θ : Matrix _ _ _) *
      Matrix.reindex (sig A).symm (sig A).symm ((A.InducedAxisMatrix c (toAbsoluteGalois B.p g)).map eI.symm) *
        (↑((DiagonalChangeOfBasis A k θ)⁻¹) : Matrix (ZMod B.p) (ZMod B.p) (WeightAlgebra k S.d)) := by
  refine Matrix.ext fun a b => ?_
  rw [entry A f k hk hv θ eI hC hθ hg a b]
  simp [DiagonalChangeOfBasis, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.reindex_apply]

omit hC hθ in
theorem charpolyRev_map' {R R' n : Type} [CommRing R] [CommRing R'] [Fintype n] [DecidableEq n] (M : Matrix n n R)
    (φ : R →+* R') : (M.map φ).charpolyRev = M.charpolyRev.map φ := by
  rw [Matrix.charpolyRev, Matrix.charpolyRev, ← Polynomial.coe_mapRingHom, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  by_cases h : i = j <;> simp [h, Matrix.one_apply, Polynomial.smul_eq_C_mul]

omit hC hθ in
theorem charpolyRev_conj {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (U : (Matrix n n R)ˣ)
    (N : Matrix n n R) :
    ((U : Matrix n n R) * N * ((U⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)).charpolyRev = N.charpolyRev := by
  rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, Matrix.coe_units_inv, Matrix.charpoly_units_conj U N]

theorem charpoly_eq {g : 𝔾 B.p} (hg : g ∈ S.K) :
    (rM A k hk hv θ g).charpolyRev = (A.InducedAxisMatrix c (toAbsoluteGalois B.p g)).charpolyRev.map eI.symm.toRingHom := by
  rw [rM_eq_conj_induced A f k hk hv θ eI hC hθ hg, charpolyRev_conj, ← Matrix.reverse_charpoly, Matrix.charpoly_reindex,
    Matrix.reverse_charpoly, ← charpolyRev_map']
  rfl

end ArtinGaloisProofs.rk_ax
