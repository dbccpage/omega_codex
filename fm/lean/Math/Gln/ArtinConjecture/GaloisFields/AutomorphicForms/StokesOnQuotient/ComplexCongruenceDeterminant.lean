import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.HermitianCongruence
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SlabStokes
open ArtinGalois.Z

variable {N : ℕ}

def Psi (G : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ where
  toFun M := G * M * Gᴴ
  map_add' x y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' r x := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem Psi_apply (G M : Matrix (Fin N) (Fin N) ℂ) : Psi G M = G * M * Gᴴ := rfl

theorem Psi_mul (G G' : Matrix (Fin N) (Fin N) ℂ) : Psi (G * G') = (Psi G).comp (Psi G') := by
  apply LinearMap.ext
  intro M
  rw [LinearMap.comp_apply, Psi_apply, Psi_apply, Psi_apply, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

def psd (G : Matrix (Fin N) (Fin N) ℂ) : ℂ := LinearMap.det (Psi G)

theorem psd_map_mul (G G' : Matrix (Fin N) (Fin N) ℂ) : psd (G * G') = psd G * psd G' := by
  rw [psd, Psi_mul, LinearMap.det_comp]; rfl

theorem psd_map_one : psd (1 : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  have : Psi (1 : Matrix (Fin N) (Fin N) ℂ) = LinearMap.id := by
    apply LinearMap.ext; intro y
    rw [Psi_apply, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]; rfl
  rw [psd, this, LinearMap.det_id]

theorem complexCongruenceDet_diagonal (d : Fin N → ℂ) : psd (diagonal d) = (∏ a, d a) ^ N * (star (∏ a, d a)) ^ N := by
  set e : Matrix (Fin N) (Fin N) ℂ ≃ₗ[ℂ] (Fin N → Fin N → ℂ) := (Matrix.ofLinearEquiv ℂ).symm
  have h := LinearMap.det_conj (Psi (diagonal d)) e
  have ee : (e : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] (Fin N → Fin N → ℂ)) ∘ₗ Psi (diagonal d) ∘ₗ
      (e.symm : (Fin N → Fin N → ℂ) →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ) =
      LinearMap.pi (fun a => (LinearMap.pi (fun b =>
        ((d a * star (d b)) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).comp (LinearMap.proj b))).comp (LinearMap.proj a)) := by
    apply LinearMap.ext; intro y
    funext a b
    simp [e, Psi_apply, diagonal_mul, mul_diagonal, Matrix.ofLinearEquiv, diagonal_conjTranspose]
    ring
  rw [ee, LinearMap.det_pi] at h
  rw [psd, ← h]
  simp only [LinearMap.det_pi, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]
  rw [Finset.prod_comm]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, star_prod,
    Finset.prod_pow]

theorem conj_transv {i j : Fin N} (h : i ≠ j) (c : ℂ) :
    diagonal (Function.update 1 i 2) * transvection i j c * diagonal (Function.update 1 i (1 / 2)) =
      transvection i j (2 * c) := by
  have h' : j ≠ i := fun e => h e.symm
  ext a b
  simp only [diagonal_mul, mul_diagonal, transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
    Function.update_apply, Pi.one_apply]
  by_cases ha : i = a <;> by_cases hb : i = b <;> by_cases hab : a = b <;> by_cases hbj : j = b <;>
    simp_all <;> ring

theorem psd_transvection {i j : Fin N} (h : i ≠ j) (c : ℂ) : psd (transvection i j c) = 1 := by
  have hDD : diagonal (Function.update (1 : Fin N → ℂ) i 2) * diagonal (Function.update 1 i (1 / 2)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    by_cases ha : a = i
    · subst ha; simp
    · simp [Function.update_of_ne ha]
  have h1 : psd (transvection i j (2 * c)) = psd (transvection i j c) := by
    rw [← conj_transv h, psd_map_mul, psd_map_mul, mul_comm (psd (diagonal _)) (psd (transvection i j c)), mul_assoc,
      ← psd_map_mul, hDD, psd_map_one, mul_one]
  have h2 : psd (transvection i j (2 * c)) = psd (transvection i j c) * psd (transvection i j c) := by
    rw [← psd_map_mul, Matrix.transvection_mul_transvection_same (h := h), two_mul]
  have h3 : psd (transvection i j c) * psd (transvection i j (-c)) = 1 := by
    rw [← psd_map_mul, Matrix.transvection_mul_transvection_same (h := h), add_neg_cancel, transvection_zero, psd_map_one]
  have hx : psd (transvection i j c) ≠ 0 := fun h0 => by rw [h0, zero_mul] at h3; exact zero_ne_one h3
  rw [h1] at h2
  have := mul_left_cancel₀ hx (h2.symm.trans (mul_one _).symm)
  exact this

theorem psd_eq_det_pow_mul_star_det_pow (G : Matrix (Fin N) (Fin N) ℂ) : psd G = G.det ^ N * (star G.det) ^ N := by
  obtain ⟨L, L', D, e⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec G
  have hL : ∀ l : List (Matrix.TransvectionStruct (Fin N) ℂ),
      psd (l.map Matrix.TransvectionStruct.toMatrix).prod = 1 ∧ (l.map Matrix.TransvectionStruct.toMatrix).prod.det = 1 := by
    intro l
    induction l with
    | nil => simp [psd_map_one]
    | cons t l ih =>
      rw [List.map_cons, List.prod_cons, psd_map_mul, det_mul, ih.1, ih.2]
      exact ⟨by rw [mul_one]; exact psd_transvection t.hij t.c, by rw [mul_one]; exact det_transvection_of_ne (h := t.hij) (c := t.c)⟩
  rw [e, psd_map_mul, psd_map_mul, det_mul, det_mul, (hL L).1, (hL L').1, (hL L).2, (hL L').2, complexCongruenceDet_diagonal, det_diagonal]
  ring

end ArtinGaloisProofs.SlabStokes
