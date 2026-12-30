import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalComparison.MultiplicityIdentity
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactors.IsomorphismInvariance
import Gln.ArtinConjecture.GaloisFields.LFunctions.CriticalFunctionalEquation.LocalFactorsIndependent
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.DualFrobeniusRoots₂
open LocalCorrespondence LocalCorrespondence.LF Matrix

variable {x y : LocalCorrespondence.LF} {n : ℕ}

theorem mem_inertiaInvariantsKerN_iff₂ (V : LocalCorrespondence.WD x n) (a : Fin n → ℂ) :
    a ∈ V.inertiaInvariantsKerMonodromy ↔ (∀ w : x.W, deg w = 0 → V.ρ w *ᵥ a = a) ∧ V.N *ᵥ a = 0 := by
  simp only [LocalCorrespondence.WD.inertiaInvariantsKerMonodromy, LocalCorrespondence.WD.inv, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]

theorem deg_mul (a b : x.W) : deg (a * b) = deg a + deg b := by
  simp [LocalCorrespondence.LF.deg]

theorem deg_inv' (a : x.W) : deg a⁻¹ = - deg a := by
  simp [LocalCorrespondence.LF.deg]

theorem frob_indep (V : LocalCorrespondence.WD x n) {Φ Ψ : x.W} (h : deg Φ = deg Ψ) (c : ℂ) :
    LocalCorrespondence.detOn (1 - c • V.ρ Φ) V.inertiaInvariantsKerMonodromy = LocalCorrespondence.detOn (1 - c • V.ρ Ψ) V.inertiaInvariantsKerMonodromy := by
  apply ArtinGaloisProofs.CriticalFormFunctionalEquation₂.detOn_congr
  intro a ha
  have h0 : deg (Ψ⁻¹ * Φ) = 0 := by rw [deg_mul, deg_inv', h]; ring
  have h1 : V.ρ (Ψ⁻¹ * Φ) *ᵥ a = a := ((mem_inertiaInvariantsKerN_iff₂ V a).1 ha).1 _ h0
  have h2 : V.ρ Φ *ᵥ a = V.ρ Ψ *ᵥ a := by
    have : Φ = Ψ * (Ψ⁻¹ * Φ) := by group
    rw [this, map_mul, ← Matrix.mulVec_mulVec, h1]
  simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, h2]

theorem detOn_one (S : Submodule ℂ (Fin n → ℂ)) : LocalCorrespondence.detOn (1 : LocalCorrespondence.Mat n) S = 1 := by
  unfold LocalCorrespondence.detOn
  rw [dif_pos (fun a ha => by simpa using ha)]
  have : (Matrix.mulVecLin (1 : LocalCorrespondence.Mat n)).restrict (fun a ha => by simpa using ha) = (1 : Module.End ℂ S) := by
    ext a; simp
  rw [this, map_one]

theorem q_gt (x : LocalCorrespondence.LF) : 1 < x.q := NumberField.HeightOneSpectrum.one_lt_absNorm x.v

theorem detOn_prod (V : LocalCorrespondence.WD x n) (Φ : x.W) (c : ℂ) :
    LocalCorrespondence.detOn (1 - c • V.ρ Φ) V.inertiaInvariantsKerMonodromy = ((ArtinGaloisProofs.e_e22.S V Φ).map fun l => 1 - l * c).prod := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_smul, sub_zero, mul_zero, Multiset.map_const', Multiset.prod_replicate, one_pow]
    exact detOn_one _
  · have hq1 := q_gt x
    have hq : (x.q : ℂ) ≠ 0 := by exact_mod_cast (show x.q ≠ 0 by omega)
    have hlog : Complex.log (x.q : ℂ) ≠ 0 := by
      intro h0
      have := Complex.exp_log hq
      rw [h0, Complex.exp_zero] at this
      have : (x.q : ℂ) = 1 := this.symm
      have : x.q = 1 := by exact_mod_cast this
      omega
    have hs : (x.q : ℂ) ^ (-(-(Complex.log c / Complex.log x.q))) = c := by
      rw [neg_neg, Complex.cpow_def_of_ne_zero hq,
        show Complex.log x.q * (Complex.log c / Complex.log x.q) = Complex.log c by field_simp,
        Complex.exp_log hc]
    have := ArtinGaloisProofs.e_e22.invLFactor_eq_prod V Φ (-(Complex.log c / Complex.log x.q))
    unfold LocalCorrespondence.WD.WeilDeligneLFactorInv at this
    rw [hs] at this
    rw [this]
    congr 1
    exact Multiset.map_congr rfl fun l _ => by ring

theorem detOn_prod' (V : LocalCorrespondence.WD x n) (Φ : x.W) (hs : ∀ a ∈ V.inertiaInvariantsKerMonodromy, (V.ρ Φ).mulVecLin a ∈ V.inertiaInvariantsKerMonodromy) (c : ℂ) :
    LocalCorrespondence.detOn (1 - c • V.ρ Φ) V.inertiaInvariantsKerMonodromy =
      ((LinearMap.charpoly ((V.ρ Φ).mulVecLin.restrict hs)).roots.map fun α => 1 - α * c).prod :=
  detOn_prod V Φ c

theorem inertiaInvariantsKerN_eq_map (V : LocalCorrespondence.WD x n) (U : LocalCorrespondence.WD y n) (X : GL (Fin n) ℂ)
    (hN : U.N * X.val = X.val * V.N)
    (h1 : ∀ w' : y.W, deg w' = 0 → ∃ w : x.W, deg w = 0 ∧ U.ρ w' * X.val = X.val * V.ρ w)
    (h2 : ∀ w : x.W, deg w = 0 → ∃ w' : y.W, deg w' = 0 ∧ U.ρ w' * X.val = X.val * V.ρ w) :
    U.inertiaInvariantsKerMonodromy = V.inertiaInvariantsKerMonodromy.map X.val.mulVecLin := by
  have hX1 : (X⁻¹).val * X.val = 1 := by simp
  have hX2 : X.val * (X⁻¹).val = 1 := by simp
  have inj : ∀ a b : Fin n → ℂ, X.val *ᵥ a = X.val *ᵥ b → a = b := fun a b h => by
    have := congrArg ((X⁻¹).val *ᵥ ·) h
    simpa [Matrix.mulVec_mulVec, hX1] using this
  have key : ∀ v, v ∈ V.inertiaInvariantsKerMonodromy ↔ X.val *ᵥ v ∈ U.inertiaInvariantsKerMonodromy := fun v => by
    rw [mem_inertiaInvariantsKerN_iff₂, mem_inertiaInvariantsKerN_iff₂]
    constructor
    · rintro ⟨hi, hn⟩
      refine ⟨fun w' hw' => ?_, ?_⟩
      · obtain ⟨w, hw, he⟩ := h1 w' hw'
        rw [Matrix.mulVec_mulVec, he, ← Matrix.mulVec_mulVec, hi w hw]
      · rw [Matrix.mulVec_mulVec, hN, ← Matrix.mulVec_mulVec, hn, Matrix.mulVec_zero]
    · rintro ⟨hi, hn⟩
      refine ⟨fun w hw => ?_, ?_⟩
      · obtain ⟨w', hw', he⟩ := h2 w hw
        apply inj
        rw [Matrix.mulVec_mulVec, ← he, ← Matrix.mulVec_mulVec, hi w' hw']
      · apply inj
        rw [Matrix.mulVec_mulVec, ← hN, ← Matrix.mulVec_mulVec, hn, Matrix.mulVec_zero]
  ext u
  simp only [Submodule.mem_map, Matrix.mulVecLin_apply]
  constructor
  · intro hu
    refine ⟨(X⁻¹).val *ᵥ u, (key _).2 ?_, ?_⟩
    · rwa [Matrix.mulVec_mulVec, hX2, Matrix.one_mulVec]
    · rw [Matrix.mulVec_mulVec, hX2, Matrix.one_mulVec]
  · rintro ⟨v, hv, rfl⟩
    exact (key v).1 hv

theorem transfer (V : LocalCorrespondence.WD x n) (U : LocalCorrespondence.WD y n) (X : GL (Fin n) ℂ)
    (hN : U.N * X.val = X.val * V.N)
    (h1 : ∀ w' : y.W, deg w' = 0 → ∃ w : x.W, deg w = 0 ∧ U.ρ w' * X.val = X.val * V.ρ w)
    (h2 : ∀ w : x.W, deg w = 0 → ∃ w' : y.W, deg w' = 0 ∧ U.ρ w' * X.val = X.val * V.ρ w)
    (Φ : y.W) (Φ0 : x.W) (hΦ : U.ρ Φ * X.val = X.val * V.ρ Φ0) (c : ℂ) :
    LocalCorrespondence.detOn (1 - c • U.ρ Φ) U.inertiaInvariantsKerMonodromy = LocalCorrespondence.detOn (1 - c • V.ρ Φ0) V.inertiaInvariantsKerMonodromy := by
  rw [inertiaInvariantsKerN_eq_map V U X hN h1 h2]
  apply ArtinGaloisProofs.e_s4l.detOn_conj
  rw [sub_mul, one_mul, mul_sub, mul_one, smul_mul_assoc, hΦ, Matrix.mul_smul]

theorem iso_detOn {V U : LocalCorrespondence.WD x n} (h : V.Iso U) (Φ : x.W) (c : ℂ) :
    LocalCorrespondence.detOn (1 - c • U.ρ Φ) U.inertiaInvariantsKerMonodromy = LocalCorrespondence.detOn (1 - c • V.ρ Φ) V.inertiaInvariantsKerMonodromy := by
  obtain ⟨X, hN, hρ⟩ := h
  exact transfer V U X hN (fun w' hw' => ⟨w', hw', hρ w'⟩) (fun w hw => ⟨w, hw, hρ w⟩) Φ Φ (hρ Φ) c

end ArtinGaloisProofs.DualFrobeniusRoots₂
