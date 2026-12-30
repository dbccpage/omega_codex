import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TensorPowerTrace.TensorDefs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinAllFieldsProofs.DoldKanSimplicialTraces
open CategoryTheory Simplicial Opposite
open scoped TensorProduct

variable {R : Type} [CommRing R] {ι : Type}

def pmap {M N : ι → ModuleCat.{0} R} (φ : ∀ i, M i ⟶ N i) :
    ModuleCat.of R (⨂[R] i, M i) ⟶ ModuleCat.of R (⨂[R] i, N i) :=
  ModuleCat.ofHom (PiTensorProduct.map fun i => (φ i).hom)

theorem pmap_comp {M N P : ι → ModuleCat.{0} R} (φ : ∀ i, M i ⟶ N i) (ψ : ∀ i, N i ⟶ P i) :
    pmap φ ≫ pmap ψ = pmap (fun i => φ i ≫ ψ i) := by
  ext1
  simp only [pmap, ModuleCat.hom_comp, ModuleCat.hom_ofHom]
  rw [← PiTensorProduct.map_comp]

theorem pmap_congr {M N : ι → ModuleCat.{0} R} {φ ψ : ∀ i, M i ⟶ N i} (h : ∀ i, φ i = ψ i) :
    pmap φ = pmap ψ := by
  rw [show φ = ψ from funext h]

section Homotopy

variable {X Y : ι → SimplicialObject (ModuleCat.{0} R)} {f g : ∀ i, X i ⟶ Y i}

def tensHomotopyAll (H : ∀ i, SimplicialObject.Homotopy (f i) (g i)) :
    SimplicialObject.Homotopy (tensMap f) (tensMap g) where
  h k := pmap (fun i => (H i).h k)
  h_zero_comp_δ_zero n := by
    refine (pmap_comp _ (fun i => (Y i).δ 0)).trans (pmap_congr fun i => ?_)
    exact (H i).h_zero_comp_δ_zero n
  h_last_comp_δ_last n := by
    refine (pmap_comp _ (fun i => (Y i).δ (Fin.last (n + 1)))).trans (pmap_congr fun i => ?_)
    exact (H i).h_last_comp_δ_last n
  h_succ_comp_δ_castSucc_of_lt a b hab := by
    refine (pmap_comp _ (fun i => (Y i).δ a.castSucc)).trans
      (((pmap_congr fun i => ?_)).trans (pmap_comp (fun i => (X i).δ a) _).symm)
    exact (H i).h_succ_comp_δ_castSucc_of_lt a b hab
  h_succ_comp_δ_castSucc_succ b := by
    refine (pmap_comp _ (fun i => (Y i).δ b.castSucc.succ)).trans
      (((pmap_congr fun i => ?_)).trans (pmap_comp _ (fun i => (Y i).δ b.castSucc.succ)).symm)
    exact (H i).h_succ_comp_δ_castSucc_succ b
  h_castSucc_comp_δ_succ_of_lt a b hba := by
    refine (pmap_comp _ (fun i => (Y i).δ a.succ)).trans
      (((pmap_congr fun i => ?_)).trans (pmap_comp (fun i => (X i).δ a) _).symm)
    exact (H i).h_castSucc_comp_δ_succ_of_lt a b hba
  h_comp_σ_castSucc_of_le a b hab := by
    refine (pmap_comp _ (fun i => (Y i).σ a.castSucc)).trans
      (((pmap_congr fun i => ?_)).trans (pmap_comp (fun i => (X i).σ a) _).symm)
    exact (H i).h_comp_σ_castSucc_of_le a b hab
  h_comp_σ_succ_of_lt a b hba := by
    refine (pmap_comp _ (fun i => (Y i).σ a.succ)).trans
      (((pmap_congr fun i => ?_)).trans (pmap_comp (fun i => (X i).σ a) _).symm)
    exact (H i).h_comp_σ_succ_of_lt a b hba

variable [DecidableEq ι]

def slotHomotopy (f g : ∀ i, X i ⟶ Y i) (i₀ : ι) (hfg : ∀ i, i ≠ i₀ → f i = g i)
    (H : SimplicialObject.Homotopy (f i₀) (g i₀)) (i : ι) : SimplicialObject.Homotopy (f i) (g i) :=
  if h : i = i₀ then by subst h; exact H else (hfg i h) ▸ SimplicialObject.Homotopy.refl (f i)

def tensHomotopy (f g : ∀ i, X i ⟶ Y i) (i₀ : ι) (hfg : ∀ i, i ≠ i₀ → f i = g i)
    (H : SimplicialObject.Homotopy (f i₀) (g i₀)) : SimplicialObject.Homotopy (tensMap f) (tensMap g) :=
  tensHomotopyAll (slotHomotopy f g i₀ hfg H)

end Homotopy

section Shift

def tensShift (r : ℕ) (X : SimplicialObject (ModuleCat.{0} R)) :
    tens (fun _ : Fin (r + 1) => X) ⟶ tens (fun _ : Fin (r + 1) => X) where
  app n := ModuleCat.ofHom (PiTensorProduct.reindex R (fun _ : Fin (r + 1) => ((X.obj n : ModuleCat R) : Type))
    (Equiv.addRight (1 : Fin (r + 1))).symm).toLinearMap
  naturality m n θ := by
    apply tens_hom_ext
    intro x
    change ((PiTensorProduct.reindex R (fun _ : Fin (r + 1) => ((X.obj n : ModuleCat R) : Type))
      (Equiv.addRight (1 : Fin (r + 1))).symm).toLinearMap) (((tens _).map θ).hom (⨂ₜ[R] i, x i)) =
      ((tens _).map θ).hom ((PiTensorProduct.reindex R (fun _ : Fin (r + 1) => ((X.obj m : ModuleCat R) : Type))
      (Equiv.addRight (1 : Fin (r + 1))).symm).toLinearMap (⨂ₜ[R] i, x i))
    rw [tens_map_tprod, LinearEquiv.coe_coe, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod,
      PiTensorProduct.reindex_tprod, tens_map_tprod]

theorem tensShift_app_tprod (r : ℕ) (X : SimplicialObject (ModuleCat.{0} R)) (n : SimplexCategoryᵒᵖ)
    (x : Fin (r + 1) → X.obj n) :
    ((tensShift r X).app n).hom (⨂ₜ[R] i, x i) = ⨂ₜ[R] i, x (i + 1) := by
  change (PiTensorProduct.reindex R (fun _ : Fin (r + 1) => ((X.obj n : ModuleCat R) : Type))
    (Equiv.addRight (1 : Fin (r + 1))).symm) (⨂ₜ[R] i, x i) = _
  rw [PiTensorProduct.reindex_tprod]
  rfl

theorem tensShift_naturality (r : ℕ) {X Y : SimplicialObject (ModuleCat.{0} R)} (φ : X ⟶ Y) :
    tensShift r X ≫ tensMap (fun _ => φ) = tensMap (fun _ => φ) ≫ tensShift r Y := by
  apply tens_ext
  intro n x
  change ((tensMap (fun _ => φ)).app n).hom (((tensShift r X).app n).hom (⨂ₜ[R] i, x i)) =
    ((tensShift r Y).app n).hom (((tensMap (fun _ => φ)).app n).hom (⨂ₜ[R] i, x i))
  rw [tensShift_app_tprod, tensMap_app_tprod, tensMap_app_tprod, tensShift_app_tprod]

end Shift

end ArtinAllFieldsProofs.DoldKanSimplicialTraces
