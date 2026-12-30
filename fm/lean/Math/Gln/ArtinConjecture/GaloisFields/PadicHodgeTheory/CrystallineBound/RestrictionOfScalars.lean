import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineBound.DualNumberCocycle
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGaloisProofs.CrystallineCocycleBound
variable {p : ℕ} [Fact p.Prime]

theorem ht_mem {n m : ℕ} (e : Fin n ≃ Fin m) {H : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n} {ρ' : PadicHodge.LRep p m}
    (h : ∀ g ∈ H, (ρ' g).val = Matrix.reindex e e (ρ g).val) {γ : PadicHodge.Γ p} {i : ℤ}
    {x : Fin n → TensorProduct ℚ_[p] (PadicHodge.Qp p) ℂ_[p]} (hx : x ∈ PadicHodge.HodgeTateSpace H ρ γ i) :
    x ∘ e.symm ∈ PadicHodge.HodgeTateSpace H ρ' γ i := by
  refine ⟨fun g hg => ?_, fun a ha l => hx.2 a ha (e.symm l)⟩
  have h1 := hx.1 g hg
  rw [h g hg, Matrix.reindex_apply, ← Matrix.submatrix_map]
  have := Matrix.submatrix_mulVec_equiv ((ρ g).val.map (algebraMap (PadicHodge.Qp p) (TensorProduct ℚ_[p] (PadicHodge.Qp p) ℂ_[p])))
    (fun l => PadicHodge.algClosureTensorMap (PadicHodge.σCa g) ((x ∘ e.symm) l)) e.symm e.symm
  rw [this]
  have e2 : ((fun l => PadicHodge.algClosureTensorMap (PadicHodge.σCa g) ((x ∘ e.symm) l)) ∘ e.symm.symm) = fun l => PadicHodge.algClosureTensorMap (PadicHodge.σCa g) (x l) := by
    funext l; simp
  rw [e2]
  conv_rhs => rw [← h1]
  rfl

theorem ht_reindex {n m : ℕ} (e : Fin n ≃ Fin m) {H : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n} {ρ' : PadicHodge.LRep p m}
    (h : ∀ g ∈ H, (ρ' g).val = Matrix.reindex e e (ρ g).val) (γ : PadicHodge.Γ p) (i : ℤ) :
    Module.finrank (PadicHodge.Qp p) (PadicHodge.HodgeTateSpace H ρ' γ i) = Module.finrank (PadicHodge.Qp p) (PadicHodge.HodgeTateSpace H ρ γ i) := by
  have h' : ∀ g ∈ H, (ρ g).val = Matrix.reindex e.symm e.symm (ρ' g).val := fun g hg => by
    rw [h g hg]; ext a b; simp [Matrix.reindex_apply]
  let f := LinearEquiv.funCongrLeft (PadicHodge.Qp p) (TensorProduct ℚ_[p] (PadicHodge.Qp p) ℂ_[p]) e.symm
  have hm : (PadicHodge.HodgeTateSpace H ρ γ i).map (f : _ →ₗ[PadicHodge.Qp p] _) = PadicHodge.HodgeTateSpace H ρ' γ i := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx => ht_mem e h hx) fun y hy => ?_
    refine ⟨y ∘ e, ?_, ?_⟩
    · have := ht_mem e.symm h' hy
      simpa using this
    · funext l; simp [f, LinearEquiv.funCongrLeft_apply]
  exact (LinearEquiv.finrank_eq (LinearEquiv.ofSubmodules f _ _ hm)).symm

theorem admissible_reindex {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n m k : ℕ} (e : Fin n ≃ Fin m)
    {H : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.Γ p → GL (Fin n) A} {ρ' : PadicHodge.Γ p → GL (Fin m) A}
    (hρ : ∀ g ∈ H, (ρ' g).val = Matrix.reindex e e (ρ g).val) (h : BreuilKisin.IsCrystallineWithBasis H ρ k) : BreuilKisin.IsCrystallineWithBasis H ρ' k := by
  obtain ⟨P, Q, iP, PQ⟩ := h
  refine ⟨Matrix.reindex e e P, Matrix.reindex e e Q, fun g hg => ?_, ?_⟩
  · have := iP g hg
    rw [hρ g hg, Matrix.reindex_apply, Matrix.reindex_apply, ← Matrix.submatrix_map, ← Matrix.submatrix_map,
      Matrix.submatrix_mul_equiv, this]
  · rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, PQ]
    ext a b
    simp [Matrix.one_apply]

theorem restrictScalarsMatrix_apply₆ {A : Type} [CommRing A] [Algebra ℤ_[p] A] {d n : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A)
    (a : Matrix (Fin n) (Fin n) A) (i j : Fin n) (k l : Fin d) :
    BreuilKisin.LimitsOfData.rM e a (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) = e.repr (a i j * e l) k := by
  rw [BreuilKisin.LimitsOfData.rM, LinearMap.toMatrix_apply, BreuilKisin.LimitsOfData.bb_finProdFinEquiv_eq_single]
  rw [BreuilKisin.LimitsOfData.bb, Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Module.Basis.repr_reindex_apply,
    Pi.basis_repr, LinearMap.restrictScalars_apply, Matrix.toLin'_apply, Matrix.mulVec_single]
  rfl

end ArtinGaloisProofs.CrystallineCocycleBound
