import Gln.ArtinConjecture.GaloisFields.Families.ModelHeckeData.GaloisInvariance
import Gln.ArtinConjecture.GaloisFields.Families.ModelHeckeData.InducedCharpoly
import Gln.ArtinConjecture.GaloisFields.Families.ModelHeckeData.InducedInertia
import Gln.ArtinConjecture.GaloisFields.Families.ModelHeckeData.AxisLocalHom
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.HeckeAxisLocal
open ArtinSoluble ArtinSoluble.Main Polynomial

variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {Bz : ArtinSoluble.Z.Base B.p}

theorem charpolyRev_conj {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (A X C : Matrix n n R) (h : C * A = 1) :
    (A * X * C).charpolyRev = X.charpolyRev := by
  rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, h,
    Matrix.mul_one]

theorem H_axis (M : G.Model Bz) : ∀ w ∉ M.S.pR, ∀ φ : M.S.GK, w.IsFrob M.S.K φ →
    (M.Y.H w).map M.Y.axis = (M.Y.ind φ).charpolyRev := by
  intro w hw φ hφ
  obtain ⟨v, g, hg, hgw⟩ := Z.exists_ofSeq_mem_prime M.S.K w
  have n1 : Place.ofSeq B.p v ∉ M.S.pR := hgw ▸ smul_notMem_pR M hw (M.S.K_le_F hg)
  obtain ⟨φ₁, hφ₁, hcore⟩ := core M v n1
  have hφ' : (Place.ofSeq B.p v).IsFrob M.S.K (g * φ * g⁻¹) := hgw ▸ hφ.smul hg
  have hI := hφ'.isFrob_iff.1 hφ₁
  set gK : M.S.GK := ⟨g, hg⟩
  set ι : M.S.GK := ⟨(g * φ * g⁻¹)⁻¹ * φ₁, hI.2⟩
  have eφ : φ₁ = gK * φ * gK⁻¹ * ι := Subtype.ext (by simp [gK, ι, mul_assoc])
  have ec : (M.Y.ind φ₁).charpolyRev = (M.Y.ind φ).charpolyRev := by
    rw [eφ, map_mul, ind_inertia M n1 ι hI.1, mul_one, map_mul, map_mul]
    exact charpolyRev_conj _ _ _ (by rw [← map_mul, inv_mul_cancel, map_one])
  have eH : M.Y.H w = M.Y.H (Place.ofSeq B.p v) := by
    rw [← hgw, M.H_smul _ _ hg]
  apply Polynomial.map_injective _ (Φ_injective M)
  rw [← ec, ← Amitsur.charpolyRev_map, ind_conj M φ₁, ← hcore, eH, Polynomial.map_map,
    ← M.H v (fun n => LayerFamilies.pl _ (v n)) n1 (fun _ => ⟨inferInstance, rfl⟩), Polynomial.map_map]
  congr 1
  exact RingHom.ext fun t => Φ_axis M t


theorem hecke_H_of (hI : ArtinGalois.Fam.HeckePolynomialGaloisInvariant) (hC : ArtinGalois.Fam.CanHyp) : ArtinGalois.J3.F_R_hecke_H := by
  unfold ArtinGalois.J3.F_R_hecke_H
  intro B Δ c G Bz _ M
  exact ⟨heckePolynomial_smul_of_mem_kF hI hC M, axis_local M, H_axis M⟩

end ArtinGaloisProofs.HeckeAxisLocal
