import Gln.ArtinConjecture.GaloisFields.RealGroups.TorusWeightVector.AdelicStability
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix
noncomputable section
namespace ArtinGaloisProofs.OnePlaceTorusProjection

variable {N : ℕ}

theorem perm_of_map {β : Type} [DecidableEq β] (f g : Fin N → β)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) : ∃ σ : Equiv.Perm (Fin N), ∀ i, f i = g (σ i) := by
  have hc : ∀ c, Fintype.card {i // f i = c} = Fintype.card {i // g i = c} := by
    intro c
    have := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card, Finset.filter_val, eq_comm] using this
  refine ⟨Equiv.ofFiberEquiv (fun c => Fintype.equivOfCardEq (hc c)), fun i => ?_⟩
  exact (Equiv.ofFiberEquiv_map (fun c => Fintype.equivOfCardEq (hc c)) i).symm

def pm (σ : Equiv.Perm (Fin N)) : GL (Fin N) ℂ :=
  ⟨σ.toPEquiv.toMatrix, σ.symm.toPEquiv.toMatrix,
    by rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.self_trans_symm, Equiv.toPEquiv_refl,
      PEquiv.toMatrix_refl],
    by rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.symm_trans_self, Equiv.toPEquiv_refl,
      PEquiv.toMatrix_refl]⟩

theorem permMatrixUnit_mem_unitaryGroup (σ : Equiv.Perm (Fin N)) : pm σ ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) := by
  apply Subgroup.subset_closure
  show (pm σ).valᴴ * (pm σ).val = 1
  have : (pm σ).valᴴ = (pm σ)⁻¹.val := by
    ext i j
    simp [pm, conjTranspose_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm, Equiv.eq_symm_apply]
  rw [this, Units.inv_mul]

theorem permMatrixUnit_conj_apply (σ : Equiv.Perm (Fin N)) (t : GL (Fin N) ℂ) (i j : Fin N) :
    (pm σ * t * (pm σ)⁻¹).val i j = t.val (σ i) (σ j) := by
  show (((σ.toPEquiv.toMatrix : Matrix (Fin N) (Fin N) ℂ) * t.val * σ.symm.toPEquiv.toMatrix :
    Matrix (Fin N) (Fin N) ℂ)) i j = _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  simp

end ArtinGaloisProofs.OnePlaceTorusProjection
