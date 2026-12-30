import Gln.ArtinConjecture.GaloisFields.Statements.SlopesAndWeights.AdditivityInExtensions
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.MainTheorems
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data Matrix

noncomputable section
namespace ArtinGaloisProofs.ArtinianInertiaCoinvariants
variable {p : ℕ} [Fact p.Prime]

def permutationMatrixUnit₂ {R : Type} [CommRing R] {n : ℕ} (e : Fin n ≃ Fin n) : GL (Fin n) R :=
  ⟨e.symm.toPEquiv.toMatrix, e.toPEquiv.toMatrix, by
    rw [PEquiv.toMatrix_toPEquiv_mul]; ext i j; simp [PEquiv.toMatrix_apply, Matrix.one_apply, eq_comm], by
    rw [PEquiv.toMatrix_toPEquiv_mul]; ext i j; simp [PEquiv.toMatrix_apply, Matrix.one_apply, eq_comm]⟩

theorem reindex_eq {R : Type} [CommRing R] {n : ℕ} (e : Fin n ≃ Fin n) (M : Matrix (Fin n) (Fin n) R) :
    reindex e e M = (permutationMatrixUnit₂ e).val * M * (permutationMatrixUnit₂ e)⁻¹.val := by
  change _ = e.symm.toPEquiv.toMatrix * M * e.toPEquiv.toMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

theorem transfer (hSU : ArtinGalois.AutomorphyLiftingGlobalData.SlopesUniq) {n n' : ℕ} (H : Subgroup (Γ p)) (e : Fin n ≃ Fin n') (ρ : LocalGaloisMatrixFunction p n)
    (ρ' : LocalGaloisMatrixFunction p n') (h : ∀ g ∈ H, (ρ' g).val = reindex e e (ρ g).val) (hc : IsCrystallineRep H ρ) :
    IsCrystallineRep H ρ' ∧ (∀ s, Slopes H ρ s → Slopes H ρ' s) ∧ (∀ γ M, HasHodgeTateWeightMultiset H ρ γ M → HasHodgeTateWeightMultiset H ρ' γ M) := by
  obtain rfl : n = n' := by simpa using Fintype.card_congr e
  have hX : ∀ g ∈ H, ρ' g = permutationMatrixUnit₂ e * ρ g * (permutationMatrixUnit₂ e)⁻¹ := fun g hg => Units.ext (by
    rw [h g hg, reindex_eq]; rfl)
  have hres := (PadicHodge.local_admissibility_laws p).res n H H ρ ρ' (permutationMatrixUnit₂ e) 1 hc.1.1 (fun g hg => by simpa using hg)
    (fun g hg => by simpa using hX g hg)
  have hHT : PadicHodge.IsHodgeTateLocal H ρ := (PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham n H ρ ((PadicHodge.local_admissibility_laws p).cris_dR n H ρ hc)
  refine ⟨hres.1 hc, fun s hs => (hSU p n H ρ).2.2.2 ρ' (permutationMatrixUnit₂ e) s hX hs, fun γ M hM => ?_⟩
  have := ((hres.2.2.2.1 hHT).2 γ M).1
  rw [mul_one] at this
  exact this hM

theorem deg_conj {g : Γ p} (h : Γ p) (hg : PadicHodge.Deg g 0 0) : PadicHodge.Deg (h * g * h⁻¹) 0 0 := by
  intro x hx
  have h1 := hg (h⁻¹ x) (by rwa [PadicHodge.norm_gal])
  simp only [pow_zero, pow_one] at h1 ⊢
  calc ‖(h * g * h⁻¹) x - x‖ = ‖h (g (h⁻¹ x)) - h (h⁻¹ x)‖ := by simp [AlgEquiv.mul_apply]
    _ = ‖g (h⁻¹ x) - h⁻¹ x‖ := by rw [← map_sub, PadicHodge.norm_gal]
    _ < 1 := h1

end ArtinGaloisProofs.ArtinianInertiaCoinvariants
