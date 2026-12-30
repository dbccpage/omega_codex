import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.SingleLevel
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.CohomologyBijection
set_option autoImplicit false
set_option maxHeartbeats 1600000
open CategoryTheory ArtinGalois.Fam Matrix
open HomologicalComplex (homologyMap)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResCorHomologicalComparison
open ArtinGaloisProofs.CochainHomotopyLifting
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem fin_gen (C : Cx D c H) (n : ℕ) {S R : Type} [CommRing S] [CommRing R] {φ : S →+* R}
    (hφ : Function.Bijective φ) (g0 : LevelWeightDiamondAlgebra D c 0 →+* S) (gn : LevelWeightDiamondAlgebra D c n →+* S) (h0 : LevelWeightDiamondAlgebra D c 0 →+* R)
    (hn : LevelWeightDiamondAlgebra D c n →+* R) (hh0 : h0 = φ.comp g0) (hhn : hn = φ.comp gn) {m : ℕ} (hbnd : ∀ n i, m < i → C.rk n i = 0)
    {X0 : CochainComplex (ModuleCat.{0} R) ℕ} {Xn : CochainComplex (ModuleCat.{0} S) ℕ}
    (f0 : C.base 0 h0 ⟶ X0) (e0 : X0 ⟶ X0) (E0 : Eff f0 e0 m)
    (fn : C.base n gn ⟶ Xn) (en : Xn ⟶ Xn) (En : Eff fn en m)
    (res : (rsC φ).obj X0 ⟶ Xn) (cor : Xn ⟶ (rsC φ).obj X0)
    (hbij : ∀ (g : C.base n gn ⟶ C.base n gn) (r s : ℕ),
      Hq (g ≫ fn) (fn ≫ cor ≫ pw ((rsC φ).map e0) r ≫ res ≫ pw en (s + 1)) →
      ∀ i, Function.Bijective (homologyMap g i).hom)
    {Ω : Type} (tn : Ω → ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n))
    (t0 : Ω → ∀ i, Matrix (Fin (C.rk 0 i)) (Fin (C.rk 0 i)) (LevelWeightDiamondAlgebra D c 0))
    (htn : ∀ ω, IsChain (C.d n) (tn ω)) (ht0 : ∀ ω, IsChain (C.d 0) (t0 ω))
    (oXn : Ω → (Xn ⟶ Xn)) (oX0 : Ω → (X0 ⟶ X0))
    (hPn : ∀ ω, Hq (toCCHom _ _ _ (fun i => (tn ω i).map gn) (chain_map gn (htn ω)) ≫ fn) (fn ≫ oXn ω))
    (hP0 : ∀ ω, Hq (toCCHom _ _ _ (fun i => (t0 ω i).map h0) (chain_map h0 (ht0 ω)) ≫ f0) (f0 ≫ oX0 ω))
    (hres : ∀ ω, Hq (res ≫ oXn ω) ((rsC φ).map (oX0 ω) ≫ res))
    (hcor : ∀ ω, Hq (cor ≫ (rsC φ).map (oX0 ω)) (oXn ω ≫ cor))
    (hen : ∀ ω, en ≫ oXn ω = oXn ω ≫ en) (he0 : ∀ ω, e0 ≫ oX0 ω = oX0 ω ≫ e0) :
    ∃ (ι : C.base n hn ⟶ C.base 0 h0) (π : C.base 0 h0 ⟶ C.base n hn), Hq (ι ≫ π) (𝟙 _) ∧ ∀ ω,
      Hq (toCCHom _ _ _ (fun i => (tn ω i).map hn) (chain_map hn (htn ω)) ≫ ι)
        (ι ≫ toCCHom _ _ _ (fun i => (t0 ω i).map h0) (chain_map h0 (ht0 ω))) ∧
      Hq (π ≫ toCCHom _ _ _ (fun i => (tn ω i).map hn) (chain_map hn (htn ω)))
        (toCCHom _ _ _ (fun i => (t0 ω i).map h0) (chain_map h0 (ht0 ω)) ≫ π) := by
  subst hh0 hhn
  obtain ⟨hN0, hinj0, himg0, a0, b0, ha0, hb0, hb0'⟩ := E0
  exact assemble_abs hφ.2 (ringChangeForward g0 φ (C.rk 0) (C.d 0) (map_differential_sq_eq_zero _ (C.dd 0)) (map_differential_sq_eq_zero _ (C.dd 0)))
    (ringChangeInverse g0 (C.rk 0) (C.d 0) (map_differential_sq_eq_zero _ (C.dd 0)) (map_differential_sq_eq_zero _ (C.dd 0)) hφ)
    (ringChangeForward gn φ (C.rk n) (C.d n) (map_differential_sq_eq_zero _ (C.dd n)) (map_differential_sq_eq_zero _ (C.dd n)))
    (ringChangeInverse gn (C.rk n) (C.d n) (map_differential_sq_eq_zero _ (C.dd n)) (map_differential_sq_eq_zero _ (C.dd n)) hφ)
    (ringChangeForward_comp_inverse _ _ _ _ _ hφ) (ringChangeInverse_comp_forward _ _ _ _ _ hφ) (ringChangeForward_comp_inverse _ _ _ _ _ hφ) (ringChangeInverse_comp_forward _ _ _ _ _ hφ)
    (nice_matrixComplex_of_bounded _ _ _ fun i hi => hbnd 0 i hi) f0 e0 hinj0 himg0 a0 b0 ha0 hb0 hb0' fn en En res cor hbij
    (fun ω => toCCHom _ _ _ (fun i => (tn ω i).map gn) (chain_map gn (htn ω)))
    (fun ω => toCCHom _ _ _ (fun i => (t0 ω i).map g0) (chain_map g0 (ht0 ω)))
    (fun ω => toCCHom _ _ _ (fun i => (tn ω i).map (φ.comp gn)) (chain_map _ (htn ω)))
    (fun ω => toCCHom _ _ _ (fun i => (t0 ω i).map (φ.comp g0)) (chain_map _ (ht0 ω)))
    oXn oX0 (fun ω => matrixHom_comp_ringChangeForward g0 φ _ _ _ _ (t0 ω) _ _) (fun ω => matrixHom_comp_ringChangeForward gn φ _ _ _ _ (tn ω) _ _)
    hPn hP0 hres hcor hen he0
end ArtinGaloisProofs.ResCorHomologicalComparison
