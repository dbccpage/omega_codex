import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.IntertwinedEndomorphisms
set_option autoImplicit false
open CategoryTheory
open ArtinGaloisProofs.CochainHomotopyLifting
noncomputable section
namespace ArtinGaloisProofs.MinimalComplexReduction
variable {R' R : Type} [CommRing R'] [CommRing R]

structure Red (q : R' →+* R) (X : CochainComplex (ModuleCat.{0} R') ℕ) (Y : CochainComplex (ModuleCat.{0} R) ℕ) where
  hq : Function.Surjective q
  π : ∀ j, X.X j →+ Y.X j
  smul : ∀ j (r : R') (x : X.X j), π j (r • x) = q r • π j x
  surj : ∀ j, Function.Surjective (π j)
  ker : ∀ j x, π j x = 0 → x ∈ (RingHom.ker q) • (⊤ : Submodule R' (X.X j))
  comm : ∀ i j x, π j (dd X i j x) = dd Y i j (π i x)

variable {q : R' →+* R} {P' X' Q' : CochainComplex (ModuleCat.{0} R') ℕ} {P X Q : CochainComplex (ModuleCat.{0} R) ℕ}
variable {ρ : Red q P' P} {σ : Red q X' X} {τ : Red q Q' Q}

theorem Red.lin (ρ : Red q P' P) (σ : Red q X' X) (i j : ℕ) (φ : P'.X i →ₗ[R'] X'.X j) :
    ∃ ψ : P.X i →ₗ[R] X.X j, ∀ x, ψ (ρ.π i x) = σ.π j (φ x) := by
  have h0 : ∀ x, ρ.π i x = 0 → σ.π j (φ x) = 0 := fun x hx => by
    refine Submodule.smul_induction_on (ρ.ker i x hx) (fun r hr y _ => ?_) (fun a b ha hb => ?_)
    · rw [map_smul, σ.smul, RingHom.mem_ker.1 hr, zero_smul]
    · rw [map_add, map_add, ha, hb, add_zero]
  have hwd : ∀ x y, ρ.π i x = ρ.π i y → σ.π j (φ x) = σ.π j (φ y) := fun x y h => by
    have := h0 (x - y) (by rw [map_sub, h, sub_self])
    rwa [map_sub, map_sub, sub_eq_zero] at this
  have hs := Function.surjInv_eq (ρ.surj i)
  refine ⟨{ toFun := fun y => σ.π j (φ (Function.surjInv (ρ.surj i) y)), map_add' := ?_, map_smul' := ?_ }, fun x => ?_⟩
  · intro a b
    rw [← map_add (σ.π j), ← map_add φ]
    exact hwd _ _ (by rw [map_add, hs, hs, hs])
  · intro r a
    obtain ⟨r', rfl⟩ := ρ.hq r
    rw [RingHom.id_apply, ← σ.smul, ← map_smul φ]
    exact hwd _ _ (by rw [ρ.smul, hs, hs])
  · exact hwd _ _ (hs _)

def IsReductionOfChainMap (ρ : Red q P' P) (σ : Red q X' X) (φ : P' ⟶ X') (ψ : P ⟶ X) : Prop :=
  ∀ j x, σ.π j (ev φ j x) = ev ψ j (ρ.π j x)

theorem exists_rel (ρ : Red q P' P) (σ : Red q X' X) (φ : P' ⟶ X') : ∃ ψ, IsReductionOfChainMap ρ σ φ ψ := by
  choose g hg using fun j => ρ.lin σ j j (ev φ j)
  refine ⟨{ f := fun j => ModuleCat.ofHom (g j), comm' := fun i j _ => ?_ }, fun j x => (hg j x).symm⟩
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := ρ.surj i y
  change dd X i j (g i (ρ.π i x)) = g j (dd P i j (ρ.π i x))
  rw [hg, ← σ.comm, ← ρ.comm, hg, ev_d]

theorem IsReductionOfChainMap.comp {φ : P' ⟶ X'} {φ' : X' ⟶ Q'} {ψ : P ⟶ X} {ψ' : X ⟶ Q}
    (h : IsReductionOfChainMap ρ σ φ ψ) (h' : IsReductionOfChainMap σ τ φ' ψ') : IsReductionOfChainMap ρ τ (φ ≫ φ') (ψ ≫ ψ') := fun j x => by
  rw [ev_comp, ev_comp, h', h]

theorem IsReductionOfChainMap.id (ρ : Red q P' P) : IsReductionOfChainMap ρ ρ (𝟙 P') (𝟙 P) := fun _ _ => rfl

theorem IsReductionOfChainMap.sub {φ φ' : P' ⟶ X'} {ψ ψ' : P ⟶ X} (h : IsReductionOfChainMap ρ σ φ ψ) (h' : IsReductionOfChainMap ρ σ φ' ψ') :
    IsReductionOfChainMap ρ σ (φ - φ') (ψ - ψ') := fun j x => by
  change σ.π j (ev φ j x - ev φ' j x) = ev ψ j (ρ.π j x) - ev ψ' j (ρ.π j x)
  rw [map_sub, h, h']

theorem IsReductionOfChainMap.smul {φ : P' ⟶ X'} {ψ : P ⟶ X} (r : R') (h : IsReductionOfChainMap ρ σ φ ψ) : IsReductionOfChainMap ρ σ (r • φ) (q r • ψ) := fun j x => by
  change σ.π j (r • ev φ j x) = q r • ev ψ j (ρ.π j x)
  rw [σ.smul, h]

theorem IsReductionOfChainMap.pw {φ : X' ⟶ X'} {ψ : X ⟶ X} (h : IsReductionOfChainMap σ σ φ ψ) : ∀ r, IsReductionOfChainMap σ σ (pw φ r) (pw ψ r)
  | 0 => IsReductionOfChainMap.id σ
  | r + 1 => (IsReductionOfChainMap.pw h r).comp h

theorem IsReductionOfChainMap.hom {φ φ' : P' ⟶ X'} {ψ ψ' : P ⟶ X} (h : IsReductionOfChainMap ρ σ φ ψ) (h' : IsReductionOfChainMap ρ σ φ' ψ') (H : Hq φ φ') :
    Hq ψ ψ' := by
  obtain ⟨k, hk⟩ := H
  choose g hg using fun j => ρ.lin σ j (j - 1) (k j)
  refine ⟨g, fun j y => ?_⟩
  obtain ⟨x, rfl⟩ := ρ.surj j y
  have h2 : nx g j (dd P j (j + 1) (ρ.π j x)) = σ.π j (nx k j (dd P' j (j + 1) x)) := by
    rw [← ρ.comm]; exact hg (j + 1) _
  rw [← h, ← h', ← map_sub, hk, map_add, σ.comm, hg, h2]

theorem Red.bounded (ρ : Red q P' P) (m : ℕ) (h : ∀ j, m < j → ∀ x : P'.X j, x = 0) : ∀ j, m < j → ∀ x : P.X j, x = 0 :=
  fun j hj y => by
    obtain ⟨x, rfl⟩ := ρ.surj j y
    rw [h j hj x, map_zero]

end ArtinGaloisProofs.MinimalComplexReduction
