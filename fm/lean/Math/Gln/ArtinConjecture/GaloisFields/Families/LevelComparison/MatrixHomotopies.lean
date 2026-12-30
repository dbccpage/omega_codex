import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.TwoLevels
import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.MatrixOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
open CategoryTheory ArtinGalois.Fam Matrix
open HomologicalComplex (homologyMap)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResCorHomologicalComparison
open ArtinGaloisProofs.CochainHomotopyLifting

section mat
variable {A T : Type} [CommRing A] [CommRing T] (f : A →+* T) {rk : ℕ → ℕ}
  {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A} (hd : ∀ i, d (i + 1) * d i = 0)

theorem elementHomotopy_of_chainHomotopic {t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A} (ht : IsChain d t) (ht' : IsChain d t')
    (h : ChainHomotopic d t t') :
    Hq (toCCHom rk _ (map_differential_sq_eq_zero f hd) (fun i => (t i).map f) (chain_map f ht))
      (toCCHom rk _ (map_differential_sq_eq_zero f hd) (fun i => (t' i).map f) (chain_map f ht')) := by
  obtain ⟨H, h0, hs⟩ := h
  refine ⟨fun j => match j with
    | 0 => 0
    | k + 1 => ((H k).map f).mulVecLin, fun j x => ?_⟩
  have key0 : ∀ v : Fin (rk 0) → T, (t 0).map f *ᵥ v - (t' 0).map f *ᵥ v = (H 0).map f *ᵥ ((d 0).map f *ᵥ v) := by
    intro v
    rw [Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, ← Matrix.map_mul, ← Matrix.map_sub (⇑f) (map_sub f), h0]
  have keyS : ∀ k (v : Fin (rk (k + 1)) → T), (t (k + 1)).map f *ᵥ v - (t' (k + 1)).map f *ᵥ v =
      (d k).map f *ᵥ ((H k).map f *ᵥ v) + (H (k + 1)).map f *ᵥ ((d (k + 1)).map f *ᵥ v) := by
    intro k v
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, ← Matrix.add_mulVec,
      ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_sub (⇑f) (map_sub f), ← Matrix.map_add (⇑f) (map_add f), hs k]
  rcases j with _ | k
  · have e1 : ∀ y, dd (toCC rk (fun i => (d i).map f) (map_differential_sq_eq_zero f hd)) (0 - 1) 0 y = 0 := fun y => d_self _ y
    rw [e1]
    erw [zero_add, differential_toCochainComplex]
    exact key0 x
  · erw [differential_toCochainComplex, differential_toCochainComplex]
    exact keyS k x

theorem toCCHom_mul (t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A) (ht : IsChain d t) (ht' : IsChain d t')
    (htt : IsChain d (fun i => t i * t' i)) :
    toCCHom rk _ (map_differential_sq_eq_zero f hd) (fun i => (t i * t' i).map f) (chain_map f htt) =
      toCCHom rk _ (map_differential_sq_eq_zero f hd) (fun i => (t' i).map f) (chain_map f ht') ≫
        toCCHom rk _ (map_differential_sq_eq_zero f hd) (fun i => (t i).map f) (chain_map f ht) := by
  ext i x
  have key : ∀ v : Fin (rk i) → T, ((t i * t' i).map f) *ᵥ v = (t i).map f *ᵥ ((t' i).map f *ᵥ v) := fun v => by
    rw [Matrix.mulVec_mulVec, Matrix.map_mul]
  exact key x

theorem toCCHom_add (t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A) (ht : IsChain d t) (ht' : IsChain d t')
    (htt : IsChain d (fun i => t i + t' i)) :
    toCCHom rk _ (map_differential_sq_eq_zero f hd) (fun i => (t i + t' i).map f) (chain_map f htt) =
      toCCHom rk _ (map_differential_sq_eq_zero f hd) (fun i => (t i).map f) (chain_map f ht) +
        toCCHom rk _ (map_differential_sq_eq_zero f hd) (fun i => (t' i).map f) (chain_map f ht') := by
  ext i x
  have key : ∀ v : Fin (rk i) → T, ((t i + t' i).map f) *ᵥ v = (t i).map f *ᵥ v + (t' i).map f *ᵥ v := fun v => by
    rw [Matrix.map_add (⇑f) (map_add f), Matrix.add_mulVec]
  exact key x

theorem toCCHom_smul (s : A) (hts : IsChain d (fun i => s • (1 : Matrix (Fin (rk i)) (Fin (rk i)) A))) :
    toCCHom rk _ (map_differential_sq_eq_zero f hd) (fun i => (s • (1 : Matrix (Fin (rk i)) (Fin (rk i)) A)).map f) (chain_map f hts) =
      f s • 𝟙 _ := by
  ext i x
  have key : ∀ v : Fin (rk i) → T, ((s • (1 : Matrix (Fin (rk i)) (Fin (rk i)) A)).map f) *ᵥ v = f s • v := fun v => by
    rw [Matrix.map_smul' (⇑f) s 1 (map_mul f), Matrix.map_one _ (map_zero f) (map_one f), Matrix.smul_mulVec, Matrix.one_mulVec]
  exact key x
end mat

section hqalg
variable {R : Type} [CommRing R] {P Q : CochainComplex (ModuleCat.{0} R) ℕ}
theorem ScalarRestrictionHomotopy.add' {φ ψ φ' ψ' : P ⟶ Q} (h : Hq φ ψ) (h' : Hq φ' ψ') : Hq (φ + φ') (ψ + ψ') := by
  have := h.sub' (h'.smul' (-1))
  simpa [neg_one_smul, sub_neg_eq_add] using this
end hqalg

end ArtinGaloisProofs.ResCorHomologicalComparison
