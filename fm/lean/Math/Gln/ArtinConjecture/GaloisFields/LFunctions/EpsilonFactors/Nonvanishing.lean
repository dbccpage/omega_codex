import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
set_option autoImplicit false
open Polynomial LocalCorrespondence LocalCorrespondence.LF Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.expB
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem q_gt_one (x : LocalCorrespondence.LF) : 1 < x.q := by
  unfold LocalCorrespondence.LF.q
  have h1 : Ideal.absNorm x.v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact x.v.isPrime.ne_top
  have h0 : Ideal.absNorm x.v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact x.v.ne_bot
  omega

theorem q_ne (x : LocalCorrespondence.LF) : (x.q : ℂ) ≠ 0 := by
  have := q_gt_one x
  exact_mod_cast (show x.q ≠ 0 by omega)

theorem q_surj (x : LocalCorrespondence.LF) {t : ℂ} (ht : t ≠ 0) : ∃ s : ℂ, (x.q : ℂ) ^ (-s) = t := by
  have hl : Complex.log (x.q : ℂ) ≠ 0 := by
    intro h
    have e := Complex.exp_log (q_ne x)
    rw [h, Complex.exp_zero] at e
    have e' : x.q = 1 := by exact_mod_cast e.symm
    have := q_gt_one x
    omega
  refine ⟨-(Complex.log t / Complex.log x.q), ?_⟩
  rw [neg_neg, Complex.cpow_def_of_ne_zero (q_ne x),
    show Complex.log x.q * (Complex.log t / Complex.log x.q) = Complex.log t by field_simp]
  exact Complex.exp_log ht

theorem pow_shape (x : LocalCorrespondence.LF) (A N : ℕ) (s : ℂ) :
    (x.q : ℂ) ^ (-((((A : ℤ) + (N : ℤ) * 0 : ℤ) : ℂ) * s)) = ((x.q : ℂ) ^ (-s)) ^ A := by
  rw [show (-((((A : ℤ) + (N : ℤ) * 0 : ℤ) : ℂ) * s)) = (A : ℂ) * (-s) by push_cast; ring, Complex.cpow_nat_mul]

theorem deg_mul (a b : x.W) : deg (a * b) = deg a + deg b := rfl

theorem deg_inv (a : x.W) : deg a⁻¹ = -deg a := by
  simp [LocalCorrespondence.LF.deg]

theorem nrm_ne (s : ℂ) (w : x.W) : nrm s w ≠ 0 := by
  unfold LocalCorrespondence.LF.nrm
  rw [Complex.cpow_def_of_ne_zero (q_ne x)]
  exact Complex.exp_ne_zero _

theorem inv_stable (V : WD x n) (Φ : x.W) : ∀ u ∈ V.inv, V.ρ Φ *ᵥ u ∈ V.inv := by
  intro u hu
  simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
    Matrix.one_mulVec, sub_eq_zero] at hu ⊢
  intro w hw
  have hd : deg (Φ⁻¹ * w * Φ) = 0 := by
    rw [deg_mul, deg_mul, deg_inv, hw]; ring
  rw [Matrix.mulVec_mulVec, ← map_mul, show w * Φ = Φ * (Φ⁻¹ * w * Φ) by group, map_mul, ← Matrix.mulVec_mulVec,
    hu _ hd]

theorem mulVec_mem_invN₂ (V : WD x n) (Φ : x.W) : ∀ u ∈ V.inertiaInvariantsKerMonodromy, V.ρ Φ *ᵥ u ∈ V.inertiaInvariantsKerMonodromy := by
  intro u hu
  refine ⟨inv_stable V Φ u hu.1, ?_⟩
  have h0 : V.N *ᵥ u = 0 := hu.2
  have h := congrArg (· *ᵥ u) (V.rel Φ)
  simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero] at h
  show V.N *ᵥ (V.ρ Φ *ᵥ u) = 0
  exact (smul_eq_zero.1 h.symm).resolve_left (nrm_ne 1 Φ)

theorem detOn_ne (A : Mat n) (S : Submodule ℂ (Fin n → ℂ)) (hS : ∀ u ∈ S, A *ᵥ u ∈ S)
    (hA : ∀ u, A *ᵥ u = 0 → u = 0) : detOn A S ≠ 0 := by
  have hS' : ∀ a ∈ S, A.mulVecLin a ∈ S := hS
  rw [detOn, dif_pos hS']
  refine (((LinearMap.isUnit_iff_ker_eq_bot _).2 ?_).map (LinearMap.det (M := S) (A := ℂ))).ne_zero
  refine (Submodule.eq_bot_iff _).2 fun u hu => Subtype.ext ?_
  exact hA _ (congrArg Subtype.val (LinearMap.mem_ker.1 hu))

theorem smul_inj (V : WD x n) (Φ : x.W) {c : ℂ} (hc : c ≠ 0) : ∀ u, (c • V.ρ Φ) *ᵥ u = 0 → u = 0 := by
  intro u hu
  rw [Matrix.smul_mulVec, smul_eq_zero] at hu
  have h0 : V.ρ Φ *ᵥ u = 0 := hu.resolve_left hc
  have h1 : V.ρ Φ⁻¹ *ᵥ (V.ρ Φ *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
  rw [h0, Matrix.mulVec_zero] at h1
  exact h1.symm

theorem smul_stable (V : WD x n) (Φ : x.W) (c : ℂ) (S : Submodule ℂ (Fin n → ℂ))
    (hS : ∀ u ∈ S, V.ρ Φ *ᵥ u ∈ S) : ∀ u ∈ S, (c • V.ρ Φ) *ᵥ u ∈ S := fun u hu => by
  rw [Matrix.smul_mulVec]; exact S.smul_mem c (hS u hu)

theorem eps_zero_ne {a : ArtinMapFamily} {ε : EpsilonFactorFunction} (h : IsEps a ε) (D : Ms x) (V : WD x n) (Φ : x.W) :
    V.eps ε Φ D.ψ 0 ≠ 0 := by
  have h1 : V.tr * nrm 0 = V.tr := by
    funext w; simp [LocalCorrespondence.LF.nrm]
  have hc : -(x.q : ℂ) ^ (-(0 : ℂ)) ≠ 0 := by simp
  rw [LocalCorrespondence.WD.eps, h1]
  exact mul_ne_zero (h.ne x D n V)
    (div_ne_zero (detOn_ne _ _ (smul_stable V Φ (-(x.q : ℂ) ^ (-(0 : ℂ))) _ (inv_stable V Φ)) (smul_inj V Φ hc))
      (detOn_ne _ _ (smul_stable V Φ (-(x.q : ℂ) ^ (-(0 : ℂ))) _ (mulVec_mem_invN₂ V Φ)) (smul_inj V Φ hc)))

end ArtinGaloisProofs.expB
