import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.Basic
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.TorusWeights.LaurentDensity
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.TorusWeights.HighestLowestWeight
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.TorusLaurentCharacters
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam
open scoped Classical

section gen
variable {P : Type} [Fintype P] [DecidableEq P]

theorem laurent_dgU_entries_and_det_inv {n : ℕ} (w : (P → ℂˣ) → Fin n → ℂˣ) (h1 : ∀ c, IsLaurentPolynomialFunction fun u => ((w u c : ℂˣ) : ℂ))
    (h2 : ∀ c, IsLaurentPolynomialFunction fun u => (((w u c)⁻¹ : ℂˣ) : ℂ)) :
    (∀ a b, IsLaurentPolynomialFunction fun u => (dgU (w u)).val a b) ∧ ∀ m : ℕ, IsLaurentPolynomialFunction fun u => ((dgU (w u)).val.det ^ m)⁻¹ := by
  refine ⟨fun a b => ?_, fun m => ?_⟩
  · by_cases hab : a = b
    · subst hab; exact isLaurentPolynomialFunction_congr (h1 a) fun u => by rw [val_diagonalUnit, diagonal_apply_eq]
    · exact isLaurentPolynomialFunction_congr (laurent_const 0) fun u => by rw [val_diagonalUnit, diagonal_apply_ne _ hab]
  · refine isLaurentPolynomialFunction_congr (laurent_finset_prod Finset.univ fun c _ => laurent_pow (h2 c) m) fun u => ?_
    rw [val_diagonalUnit, det_diagonal, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [Units.val_inv_eq_inv_val, inv_pow]

theorem laurent_apply_dgU_entry {n d : ℕ} {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ)
    (w : (P → ℂˣ) → Fin n → ℂˣ) (h1 : ∀ c, IsLaurentPolynomialFunction fun u => ((w u c : ℂˣ) : ℂ))
    (h2 : ∀ c, IsLaurentPolynomialFunction fun u => (((w u c)⁻¹ : ℂˣ) : ℂ)) (i i' : Fin d) : IsLaurentPolynomialFunction fun u => ξ (dgU (w u)) i i' := by
  obtain ⟨⟨N, Pp, hP⟩, -⟩ := h
  obtain ⟨e1, e2⟩ := laurent_dgU_entries_and_det_inv w h1 h2
  refine isLaurentPolynomialFunction_congr (isLaurentPolynomialFunction_mul (laurent_mvPolynomial_eval (Pp i i') (g := fun q u => (dgU (w u)).val q.1 q.2) fun q => e1 q.1 q.2) (e2 N))
    fun u => ?_
  have hdet : (dgU (w u)).val.det ≠ 0 := (Matrix.GeneralLinearGroup.det (dgU (w u))).ne_zero
  rw [← hP, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hdet), mul_one]
end gen

def dgF {F : Type} [Field F] {n : ℕ} (t : Fin n → Fˣ) : GL (Fin n) F :=
  ⟨diagonal fun i => (t i : F), diagonal fun i => ((t i)⁻¹ : Fˣ), by simp [diagonal_mul_diagonal],
    by simp [diagonal_mul_diagonal]⟩

section main
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

def wU (u : (D.K →+* ℂ) × Fin D.N → ℂˣ) (ι : D.K →+* ℂ) (c : Fin D.N) : ℂˣ :=
  if Phi D j ι then u (ι, c) else (u (ι, c))⁻¹

def TwistedDiagonalPoint (u : (D.K →+* ℂ) × Fin D.N → ℂˣ) : (D.K →+* ℂ) → GL (Fin D.N) ℂ := fun ι => dgU (wU D j u ι)

theorem laurent_wU_and_inv (ι : D.K →+* ℂ) (c : Fin D.N) :
    (IsLaurentPolynomialFunction fun u => ((wU D j u ι c : ℂˣ) : ℂ)) ∧ IsLaurentPolynomialFunction fun u => (((wU D j u ι c)⁻¹ : ℂˣ) : ℂ) := by
  by_cases h : Phi D j ι
  · exact ⟨isLaurentPolynomialFunction_congr (laurent_coord (ι, c)) fun u => by simp [wU, h],
      isLaurentPolynomialFunction_congr (laurent_coord_inv (ι, c)) fun u => by simp [wU, h]⟩
  · exact ⟨isLaurentPolynomialFunction_congr (laurent_coord_inv (ι, c)) fun u => by simp [wU, h],
      isLaurentPolynomialFunction_congr (laurent_coord (ι, c)) fun u => by simp [wU, h]⟩

theorem laurent_matrixCoeff_Yu {V : Type} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin D.N) D.K) V}
    {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} (hE : IsArchimedeanExtension D j σ ρi) (v : V) (ℓ : Module.Dual ℂ V) :
    IsLaurentPolynomialFunction fun u => ℓ (ρi (TwistedDiagonalPoint D j u) v) := by
  obtain ⟨Pp, m, hP⟩ := hE.2 v ℓ
  have hd := fun ι => laurent_dgU_entries_and_det_inv (wU D j · ι) (fun c => (laurent_wU_and_inv D j ι c).1) (fun c => (laurent_wU_and_inv D j ι c).2)
  refine isLaurentPolynomialFunction_congr (isLaurentPolynomialFunction_mul (laurent_mvPolynomial_eval Pp (g := fun q u => (TwistedDiagonalPoint D j u q.1).val q.2.1 q.2.2)
    fun q => (hd q.1).1 q.2.1 q.2.2) (laurent_finset_prod Finset.univ fun ι _ => (hd ι).2 m)) fun u => ?_
  rw [hP, div_eq_mul_inv, Finset.prod_inv_distrib]
  rfl

end main

section ident
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

def ux (x : Fin D.N → D.Kˣ) : (D.K →+* ℂ) × Fin D.N → ℂˣ := fun p => Units.map p.1.toMonoidHom (x p.2)

theorem map_diagonal_eq_diagonalUnit (ι : D.K →+* ℂ) (x : Fin D.N → D.Kˣ) :
    Matrix.GeneralLinearGroup.map ι (dgF x) = dgU fun c => ux D x (ι, c) := by
  apply Units.ext; ext a b
  by_cases h : a = b
  · subst h; simp [val_diagonalUnit, dgF, ux, Matrix.GeneralLinearGroup.map]
  · simp [val_diagonalUnit, dgF, ux, Matrix.GeneralLinearGroup.map, diagonal_apply_ne _ h]

theorem map_conj_diagonalUnit (ι : D.K →+* ℂ) (x : Fin D.N → D.Kˣ) :
    Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (dgU fun c => ux D x (ι, c)) = dgU fun c => ux D x (cj D ι, c) := by
  apply Units.ext; ext a b
  by_cases h : a = b
  · subst h; simp [val_diagonalUnit, ux, Matrix.GeneralLinearGroup.map, cj]
  · simp [val_diagonalUnit, ux, Matrix.GeneralLinearGroup.map, diagonal_apply_ne _ h]

theorem diagonalUnit_inv₄ {n : ℕ} (t : Fin n → ℂˣ) : (dgU t)⁻¹ = dgU t⁻¹ := by
  apply Units.ext; simp [dgU]

theorem involution_diagonalUnit {n : ℕ} (t : Fin n → ℂˣ) : ArtinGalois.Fam.inverseTransposeHom₄ (dgU t) = dgU t⁻¹ := by
  apply Units.ext
  show ((dgU t)⁻¹).valᵀ = _
  rw [diagonalUnit_inv₄, val_diagonalUnit, diagonal_transpose]

theorem Yu_ux_eq_ite (x : Fin D.N → D.Kˣ) : TwistedDiagonalPoint D j (ux D x) = fun ι => if Phi D j ι then
    Matrix.GeneralLinearGroup.map ι (dgF x) else ArtinGalois.Fam.inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map ι (dgF x)) := by
  funext ι
  rw [map_diagonal_eq_diagonalUnit]
  by_cases h : Phi D j ι
  · simp only [h, if_true, TwistedDiagonalPoint]
    congr 1; funext c; simp [wU, h]
  · simp only [h, if_false, TwistedDiagonalPoint]
    rw [involution_diagonalUnit]
    congr 1; funext c; simp [wU, h]

end ident

section rho
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem rho_twistedDiagonal_eq_tensor {wt : (D.K →+* ℂ) → Fin D.N → ℤ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {σ : Representation ℂ (GL (Fin D.N) D.K) V} {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V}
    (hW : ArtinGalois.RCt.IsWt wt σ) (hE : IsArchimedeanExtension D j σ ρi) :
    ∃ (l : ArtinGalois.RCt.WeightWithModels D.K D.N) (e : V ≃ₗ[ℂ] (l.δ → ℂ)), ∀ u v p, e (ρi (TwistedDiagonalPoint D j u) v) p =
      ∑ q, (∏ i, l.ξ i (dgU fun c => u (AutomorphicRepresentationsGL.coE i, c)) (p i).1 (q i).1 *
        l.ξ' i (dgU fun c => u (cj D (AutomorphicRepresentationsGL.coE i), c)) (p i).2 (q i).2) * e v q := by
  obtain ⟨l, e, -, hσ⟩ := hW
  refine ⟨l, e, fun u v p => ?_⟩
  have hR : ∀ q, IsLaurentPolynomialFunction fun u : (D.K →+* ℂ) × Fin D.N → ℂˣ => (∏ i, l.ξ i (dgU fun c => u (AutomorphicRepresentationsGL.coE i, c)) (p i).1 (q i).1 *
        l.ξ' i (dgU fun c => u (cj D (AutomorphicRepresentationsGL.coE i), c)) (p i).2 (q i).2) * e v q := fun q =>
    isLaurentPolynomialFunction_mul (laurent_finset_prod Finset.univ fun i _ => isLaurentPolynomialFunction_mul
      (laurent_apply_dgU_entry (l.hw i) (fun u c => u (AutomorphicRepresentationsGL.coE i, c)) (fun c => laurent_coord _) (fun c => laurent_coord_inv _) _ _)
      (laurent_apply_dgU_entry (l.hw' i) (fun u c => u (cj D (AutomorphicRepresentationsGL.coE i), c)) (fun c => laurent_coord _) (fun c => laurent_coord_inv _) _ _))
      (laurent_const _)
  have hL := isLaurentPolynomialFunction_add (laurent_matrixCoeff_Yu D j hE v ((LinearMap.proj p).comp e.toLinearMap))
    (isLaurentPolynomialFunction_mul (laurent_const (-1)) (laurent_finset_sum Finset.univ fun q _ => hR q))
  have := laurent_eq_zero_of_vanish_on_embeddings hL (fun x => ?_) u
  · simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe] at this
    linear_combination this
  · simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe]
    have hu : (fun p : (D.K →+* ℂ) × Fin D.N => Units.map p.1.toMonoidHom (x p.2)) = ux D x := rfl
    rw [hu, Yu_ux_eq_ite, ← hE.1 (dgF x), hσ]
    simp only [ArtinGalois.RCt.WeightWithModels.ent, map_diagonal_eq_diagonalUnit, map_conj_diagonalUnit]
    simp only [ux, RingHom.toMonoidHom_eq_coe]
    ring
end rho
end ArtinGaloisProofs.TorusLaurentCharacters
