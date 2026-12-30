import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertMean
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Duality.SelfDual
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.a5x_gen
open LocalCorrespondence LocalCorrespondence.LF Matrix

variable {x : LocalCorrespondence.LF} {n : ℕ}

def tor (n : ℕ) (a : x.Kˣ) : x.G n where
  val := diagonal fun i => ((a ^ (-(i.val : ℤ)) : x.Kˣ) : x.K)
  inv := diagonal fun i => ((a ^ (i.val : ℤ) : x.Kˣ) : x.K)
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; rw [← Units.val_mul, ← _root_.zpow_add]; simp
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; rw [← Units.val_mul, ← _root_.zpow_add]; simp

theorem conj_val (a : x.Kˣ) (u : x.G n) (i j : Fin n) :
    (tor n a * u * (tor n a)⁻¹).val i j = ((a ^ ((j.val : ℤ) - i.val) : x.Kˣ) : x.K) * u.val i j := by
  rw [Units.val_mul, Units.val_mul]
  show ((diagonal fun i : Fin n => ((a ^ (-(i.val : ℤ)) : x.Kˣ) : x.K)) * u.val *
    diagonal fun i : Fin n => ((a ^ (i.val : ℤ) : x.Kˣ) : x.K)) i j = _
  rw [mul_diagonal, diagonal_mul, mul_right_comm, ← Units.val_mul, ← _root_.zpow_add]
  congr 3; ring

theorem torus_translate_mem_whittakerModel_mulShift (σ : LocalCorrespondence.Irr x n) (ψ : AddChar x.K Circle) (W : x.G n → ℂ) (hW : W ∈ σ.Wh ψ) (a : x.Kˣ) :
    (fun g => W (tor n a * g)) ∈ σ.Wh (ψ.mulShift a) := by
  obtain ⟨Λ, b, h, rfl⟩ := hW
  refine ⟨Λ ∘ₗ σ.π (tor n a), b, fun u hu h1 y => ?_, funext fun g => by simp [map_mul]⟩
  have hc := h (tor n a * u * (tor n a)⁻¹) (fun i j l => by rw [conj_val, hu l, mul_zero])
    (fun i => by rw [conj_val, h1]; simp) (σ.π (tor n a) y)
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Module.End.mul_apply] at hc
  rw [LinearMap.comp_apply, hc, AddChar.mulShift_apply, Finset.mul_sum, LinearMap.comp_apply]
  refine congrArg (fun z => (ψ z : ℂ) * _) (Finset.sum_congr rfl fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with e
  · rw [conj_val, show (j.val : ℤ) - i.val = 1 by omega, zpow_one]
  · simp

end ArtinGaloisProofs.a5x_gen

theorem ArtinGalois.EllipticWhittakerLocal.x4gen_holds : ArtinGalois.EllipticWhittakerLocal.X4gen := by
  unfold ArtinGalois.EllipticWhittakerLocal.X4gen ArtinGalois.EllipticWhittakerLocal.X4genSt
  intro _ x D n σ W hW h0 ψ' hc h1
  obtain ⟨a, ha, e⟩ := ArtinGalois.F3G.selfDual_holds x D.ψ ψ' D.cont D.ne hc h1
  refine ⟨fun g => W (ArtinGaloisProofs.a5x_gen.tor n (Units.mk0 a ha) * g), ?_, fun z => h0 (funext fun g => ?_)⟩
  · rw [e]; exact ArtinGaloisProofs.a5x_gen.torus_translate_mem_whittakerModel_mulShift σ D.ψ W hW (Units.mk0 a ha)
  · simpa using congrFun z ((ArtinGaloisProofs.a5x_gen.tor n (Units.mk0 a ha))⁻¹ * g)
