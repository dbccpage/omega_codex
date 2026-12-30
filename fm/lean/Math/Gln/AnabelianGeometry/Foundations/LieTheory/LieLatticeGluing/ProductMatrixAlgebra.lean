import Gln.AnabelianGeometry.Foundations.PadicGroups.NonscalarKernel.LieStatement

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

abbrev MatrixProdAlgebra (n : ℕ) (R R0 : Type) [CommRing R] [CommRing R0] : Type :=
  Matrix (Fin n) (Fin n) R × Matrix (Fin 2) (Fin 2) R0

section
variable {R R0 HH : Type} [CommRing R] [CommRing R0] [Group HH] {n : ℕ}

def RepresentationPairHom (rh : HH →* Matrix.GeneralLinearGroup (Fin n) R)
    (pi : HH →* Matrix.GeneralLinearGroup (Fin 2) R0) : HH →* (MatrixProdAlgebra n R R0)ˣ where
  toFun h := ⟨((rh h : Matrix (Fin n) (Fin n) R), (pi h : Matrix (Fin 2) (Fin 2) R0)),
    ((rh h⁻¹ : Matrix (Fin n) (Fin n) R), (pi h⁻¹ : Matrix (Fin 2) (Fin 2) R0)),
    by ext1 <;> simp, by ext1 <;> simp⟩
  map_one' := by ext1; simp
  map_mul' a b := by ext1; simp

theorem representationPairHom_coe (rh : HH →* Matrix.GeneralLinearGroup (Fin n) R)
    (pi : HH →* Matrix.GeneralLinearGroup (Fin 2) R0) (h : HH) :
    ((RepresentationPairHom rh pi h : (MatrixProdAlgebra n R R0)ˣ) : MatrixProdAlgebra n R R0) =
      ((rh h : Matrix (Fin n) (Fin n) R), (pi h : Matrix (Fin 2) (Fin 2) R0)) := rfl

variable [TopologicalSpace HH] [IsTopologicalGroup HH]

def CommutatorClosureImage (rh : HH →* Matrix.GeneralLinearGroup (Fin n) R)
    (pi : HH →* Matrix.GeneralLinearGroup (Fin 2) R0) : Subgroup (MatrixProdAlgebra n R R0)ˣ :=
  (ClosedCommutator HH).map (RepresentationPairHom rh pi)

end

section top
variable {p : ℕ} [Fact p.Prime] {R R0 HH : Type} [CommRing R] [IsDomain R] [Algebra ℤ_[p] R]
    [TopologicalSpace R] [WRing p R] [CommRing R0] [IsDomain R0] [Algebra ℤ_[p] R0]
    [TopologicalSpace R0] [WRing p R0] [Group HH] [TopologicalSpace HH] [IsTopologicalGroup HH]
    [CompactSpace HH] {n : ℕ}

theorem isModuleTopology_matrixProdAlgebra : IsModuleTopology ℤ_[p] (MatrixProdAlgebra n R R0) := by
  haveI : IsModuleTopology ℤ_[p] R := WRing.top
  haveI : IsModuleTopology ℤ_[p] R0 := WRing.top
  haveI : IsModuleTopology ℤ_[p] (Matrix (Fin n) (Fin n) R) :=
    inferInstanceAs (IsModuleTopology ℤ_[p] (Fin n → Fin n → R))
  haveI : IsModuleTopology ℤ_[p] (Matrix (Fin 2) (Fin 2) R0) :=
    inferInstanceAs (IsModuleTopology ℤ_[p] (Fin 2 → Fin 2 → R0))
  infer_instance

theorem isCompact_commutatorClosureImage (rh : HH →* Matrix.GeneralLinearGroup (Fin n) R)
    (pi : HH →* Matrix.GeneralLinearGroup (Fin 2) R0)
    (hrh : ∀ i j, Continuous fun g => (rh g : Matrix (Fin n) (Fin n) R) i j)
    (hpi : ∀ i j, Continuous fun g => (pi g : Matrix (Fin 2) (Fin 2) R0) i j) :
    IsCompact ((fun g : (MatrixProdAlgebra n R R0)ˣ => (g : MatrixProdAlgebra n R R0)) '' (CommutatorClosureImage rh pi : Set _)) := by
  have he : (fun g : (MatrixProdAlgebra n R R0)ˣ => (g : MatrixProdAlgebra n R R0)) '' (CommutatorClosureImage rh pi : Set _) =
      (fun h => ((rh h : Matrix (Fin n) (Fin n) R), (pi h : Matrix (Fin 2) (Fin 2) R0))) ''
        (ClosedCommutator HH : Set HH) := by
    rw [CommutatorClosureImage, Subgroup.coe_map, Set.image_image]; rfl
  rw [he]
  apply (Subgroup.isClosed_topologicalClosure _).isCompact.image
  exact Continuous.prodMk (continuous_pi fun i => continuous_pi fun j => hrh i j)
    (continuous_pi fun i => continuous_pi fun j => hpi i j)

omit [IsDomain R0] in
theorem t2Space_of_padic_finite_free (p : ℕ) [Fact p.Prime] (R0 : Type) [CommRing R0] [IsDomain R0] [Algebra ℤ_[p] R0]
    [TopologicalSpace R0] [WRing p R0] : T2Space R0 := by
  haveI : IsModuleTopology ℤ_[p] R0 := WRing.top
  haveI : Module.Free ℤ_[p] R0 := WRing.free
  haveI : Module.Finite ℤ_[p] R0 := WRing.fin
  let b := Module.Free.chooseBasis ℤ_[p] R0
  have hc : Continuous (b.equivFun : R0 → _) :=
    IsModuleTopology.continuous_of_linearMap (R := ℤ_[p]) b.equivFun.toLinearMap
  exact T2Space.of_injective_continuous b.equivFun.injective hc

theorem det_eq_one_of_mem_closedCommutator (p : ℕ) [Fact p.Prime] {R0 HH : Type} [CommRing R0] [IsDomain R0] [Algebra ℤ_[p] R0]
    [TopologicalSpace R0] [WRing p R0] [Group HH] [TopologicalSpace HH] [IsTopologicalGroup HH]
    (pi : HH →* Matrix.GeneralLinearGroup (Fin 2) R0)
    (hpi : ∀ i j, Continuous fun g => (pi g : Matrix (Fin 2) (Fin 2) R0) i j) :
    ∀ h ∈ ClosedCommutator HH, (pi h : Matrix (Fin 2) (Fin 2) R0).det = 1 := by
  haveI : IsModuleTopology ℤ_[p] R0 := WRing.top
  haveI : Module.Finite ℤ_[p] R0 := WRing.fin
  haveI : IsTopologicalRing R0 := IsModuleTopology.isTopologicalRing ℤ_[p] R0
  haveI : T2Space R0 := t2Space_of_padic_finite_free p R0
  have hle : ClosedCommutator HH ≤ (Matrix.GeneralLinearGroup.det.comp pi).ker := by
    apply Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker _)
    have : ((Matrix.GeneralLinearGroup.det.comp pi).ker : Set HH) =
        (fun h => (pi h : Matrix (Fin 2) (Fin 2) R0).det) ⁻¹' {1} := by
      ext h; simp [MonoidHom.mem_ker, Units.ext_iff]
    rw [this]
    apply IsClosed.preimage _ isClosed_singleton
    exact Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => hpi i j)
  intro h hh
  have := hle hh
  rw [MonoidHom.mem_ker] at this
  simpa [Units.ext_iff] using this

end top

end Hzk
end G
end PadicSections
