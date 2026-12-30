import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonStability.InertiaInvariants
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_st
open LocalCorrespondence LocalCorrespondence.LF Matrix

variable {x : LF} {n : ℕ}

def Mono (q : ℕ) (f : ℂ → ℂ) (F : ℤ) : Prop := ∃ b : ℂ, b ≠ 0 ∧ ∀ s, f s = b * (q : ℂ) ^ (-((F : ℂ) * s))

theorem mono_mul {q : ℕ} (hq : 1 < q) {f g : ℂ → ℂ} {F G : ℤ} (hf : Mono q f F) (hg : Mono q g G) :
    Mono q (fun s => f s * g s) (F + G) := by
  obtain ⟨b, hb, h⟩ := hf
  obtain ⟨b', hb', h'⟩ := hg
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  refine ⟨b * b', mul_ne_zero hb hb', fun s => ?_⟩
  show f s * g s = _
  rw [h, h', mul_mul_mul_comm, ← Complex.cpow_add _ _ q0]
  congr 2
  push_cast
  ring

theorem mono_div {q : ℕ} (hq : 1 < q) {f g : ℂ → ℂ} {F G : ℤ} (hf : Mono q f F) (hg : Mono q g G) :
    Mono q (fun s => f s / g s) (F - G) := by
  obtain ⟨b, hb, h⟩ := hf
  obtain ⟨b', hb', h'⟩ := hg
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  refine ⟨b / b', div_ne_zero hb hb', fun s => ?_⟩
  show f s / g s = _
  rw [h, h', mul_div_mul_comm, ← Complex.cpow_sub _ _ q0]
  congr 2
  push_cast
  ring

theorem mono_prod {q : ℕ} (hq : 1 < q) {ι : Type} (s : Finset ι) (f : ι → ℂ → ℂ) (F : ι → ℤ)
    (h : ∀ i, Mono q (f i) (F i)) : Mono q (fun t => ∏ i ∈ s, f i t) (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun t => by simp⟩
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mono_mul hq (h a) ih

theorem mono_uniq {q : ℕ} (hq : 1 < q) {f : ℂ → ℂ} {F G : ℤ} (hF : Mono q f F) (hG : Mono q f G) : F = G := by
  obtain ⟨b, hb, h⟩ := hF
  obtain ⟨b', hb', h'⟩ := hG
  have e0 := (h 0).symm.trans (h' 0)
  simp only [mul_zero, neg_zero, Complex.cpow_zero, mul_one] at e0
  subst e0
  have e1 := (h 1).symm.trans (h' 1)
  rw [mul_one, mul_one] at e1
  have e2 := mul_left_cancel₀ hb e1
  rw [show -(F : ℂ) = ((-F : ℤ) : ℂ) by push_cast; ring, show -(G : ℂ) = ((-G : ℤ) : ℂ) by push_cast; ring,
    Complex.cpow_intCast, Complex.cpow_intCast] at e2
  have e3 := congrArg norm e2
  rw [norm_zpow, norm_zpow, Complex.norm_natCast] at e3
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have := zpow_right_injective₀ (by linarith) (ne_of_gt hq1) e3
  omega

theorem detOn_smul {S : Submodule ℂ (Fin n → ℂ)} {A : Mat n} (hS : ∀ a ∈ S, A *ᵥ a ∈ S) (c : ℂ) :
    detOn (c • A) S = c ^ Module.finrank ℂ S * detOn A S := by
  have h1 : ∀ a ∈ S, A.mulVecLin a ∈ S := fun a ha => by simpa using hS a ha
  have h2 : ∀ a ∈ S, (c • A).mulVecLin a ∈ S := fun a ha => by
    simpa [Matrix.smul_mulVec] using S.smul_mem c (hS a ha)
  unfold detOn
  rw [dif_pos h1, dif_pos h2, ← LinearMap.det_smul]
  congr 1
  ext v
  simp [Matrix.smul_mulVec]

theorem detOn_ne {S : Submodule ℂ (Fin n → ℂ)} {A : Mat n} (hS : ∀ a ∈ S, A *ᵥ a ∈ S) (hA : IsUnit A) :
    detOn A S ≠ 0 := by
  have h1 : ∀ a ∈ S, A.mulVecLin a ∈ S := fun a ha => by simpa using hS a ha
  unfold detOn
  rw [dif_pos h1]
  have hinj : Function.Injective (A.mulVecLin.restrict h1) := fun u v e => by
    have := congrArg Subtype.val e
    simp only [LinearMap.restrict_apply, Matrix.mulVecLin_apply] at this
    exact Subtype.ext (Matrix.mulVec_injective_iff_isUnit.2 hA this)
  have hu : IsUnit (A.mulVecLin.restrict h1) := by
    rw [LinearMap.isUnit_iff_ker_eq_bot]
    exact LinearMap.ker_eq_bot.2 hinj
  exact (LinearMap.isUnit_iff_isUnit_det _).1 hu |>.ne_zero

theorem mono_detOn (q : ℕ) (hq : 1 < q) {S : Submodule ℂ (Fin n → ℂ)} {A : Mat n} (hS : ∀ a ∈ S, A *ᵥ a ∈ S)
    (hA : IsUnit A) : Mono q (fun s => detOn (-(q : ℂ) ^ (-s) • A) S) (Module.finrank ℂ S) := by
  refine ⟨(-1) ^ Module.finrank ℂ S * detOn A S, mul_ne_zero (pow_ne_zero _ (by norm_num)) (detOn_ne hS hA), fun s => ?_⟩
  show detOn (-(q : ℂ) ^ (-s) • A) S = _
  rw [detOn_smul hS, neg_pow]
  rw [show (-((((Module.finrank ℂ S : ℤ) : ℂ)) * s)) = (Module.finrank ℂ S : ℂ) * (-s) by push_cast; ring,
    Complex.cpow_nat_mul]
  ring

theorem q_one_lt (x : LF) : 1 < x.q := NumberField.HeightOneSpectrum.one_lt_absNorm x.v

theorem nrm_ne (s : ℂ) (w : x.W) : nrm s w ≠ 0 := by
  have q0 : (x.q : ℂ) ≠ 0 := by exact_mod_cast (by have := q_one_lt x; omega : x.q ≠ 0)
  unfold nrm
  rw [Complex.cpow_def_of_ne_zero q0]
  exact Complex.exp_ne_zero _

theorem mulVec_mem_monodromy_invariants (V : WD x n) (Φ : x.W) : ∀ a ∈ V.inertiaInvariantsKerMonodromy, V.ρ Φ *ᵥ a ∈ V.inertiaInvariantsKerMonodromy := by
  intro a ha
  rw [WD.inertiaInvariantsKerMonodromy, Submodule.mem_inf] at ha ⊢
  refine ⟨inv_stable V Φ a ha.1, ?_⟩
  have hN : V.N *ᵥ a = 0 := by simpa using ha.2
  have e : V.N * V.ρ Φ = (nrm 1 Φ)⁻¹ • (V.ρ Φ * V.N) := by
    rw [V.rel Φ, smul_smul, inv_mul_cancel₀ (nrm_ne 1 Φ), one_smul]
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, e, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, hN, Matrix.mulVec_zero, smul_zero]

end ArtinGaloisProofs.e_st
