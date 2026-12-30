import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RankOne.UnramifiedTwist
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.EpsilonIndependence
set_option autoImplicit false
noncomputable section
open NumberField Complex
open LocalCorrespondence (WD)
namespace ArtinGaloisProofs.twCond

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem q_ne' (x : LocalCorrespondence.LF) : (x.q : ℂ) ≠ 0 := by
  have h := NumberField.HeightOneSpectrum.one_lt_absNorm x.v
  have : (x.q : ℕ) ≠ 0 := by unfold LocalCorrespondence.LF.q; omega
  exact_mod_cast this

theorem q_ne_one (x : LocalCorrespondence.LF) : (x.q : ℂ) ≠ 1 := by
  have h := NumberField.HeightOneSpectrum.one_lt_absNorm x.v
  have : (x.q : ℕ) ≠ 1 := by unfold LocalCorrespondence.LF.q; omega
  exact_mod_cast this

theorem deg_mul (w w' : x.W) : LocalCorrespondence.LF.deg (w * w') = LocalCorrespondence.LF.deg w + LocalCorrespondence.LF.deg w' := by
  simp [LocalCorrespondence.LF.deg]

theorem deg_zpow (w : x.W) (k : ℤ) : LocalCorrespondence.LF.deg (w ^ k) = k * LocalCorrespondence.LF.deg w := by
  simp [LocalCorrespondence.LF.deg]

theorem unr_nrm (C : WD x 1) (hC : C.Unr) {Φ : x.W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) :
    ∃ s0 : ℂ, ∀ w, (C.ρ w).det = LocalCorrespondence.LF.nrm s0 w := by
  let d : x.W →* ℂˣ := MonoidHom.toHomUnits (Matrix.detMonoidHom.comp C.ρ)
  have hd : ∀ w, ((d w : ℂˣ) : ℂ) = (C.ρ w).det := fun w => rfl
  set z : ℂ := (C.ρ Φ).det with hz
  have hq0 := q_ne' x
  have hlq : Complex.log (x.q : ℂ) ≠ 0 := by
    intro h
    exact q_ne_one x (by simpa using congrArg Complex.exp h |>.symm.trans (Complex.exp_log hq0) |>.symm)
  have hz0 : z ≠ 0 := by rw [hz, ← hd]; exact (d Φ).ne_zero
  obtain ⟨s0, key⟩ : ∃ s0 : ℂ, (x.q : ℂ) ^ (-s0) = z :=
    ⟨-(Complex.log z / Complex.log (x.q : ℂ)), by
      rw [neg_neg, Complex.cpow_def_of_ne_zero hq0, mul_div_cancel₀ _ hlq, Complex.exp_log hz0]⟩
  refine ⟨s0, fun w => ?_⟩
  have h0 : LocalCorrespondence.LF.deg (w * Φ ^ LocalCorrespondence.LF.deg w) = 0 := by
    rw [deg_mul, deg_zpow, hΦ]; ring
  have h1 := (ArtinGaloisProofs.e_r1.unramified_rank_one_iff_det C).1 hC _ h0
  rw [← hd, map_mul, map_zpow] at h1
  have h2 : (d w : ℂ) = (d Φ : ℂ) ^ (-LocalCorrespondence.LF.deg w) := by
    have h3 : d w = (d Φ) ^ (-LocalCorrespondence.LF.deg w) := by
      rw [zpow_neg, eq_inv_iff_mul_eq_one]
      exact Units.ext h1
    rw [h3, Units.val_zpow_eq_zpow_val]
  rw [← hd, h2, hd, ← hz, ← key, ← Complex.cpow_int_mul]
  unfold LocalCorrespondence.LF.nrm
  congr 1
  push_cast
  ring

theorem epsilon_unramifiedTwist_eq_shift (ε : LocalCorrespondence.EpsilonFactorFunction) (V : WD x n) (C : WD x 1) (s0 : ℂ) (hC : ∀ w, (C.ρ w).det = LocalCorrespondence.LF.nrm s0 w)
    {Φ : x.W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) (ψ : AddChar x.K Circle) (s : ℂ) :
    (ArtinGaloisProofs.e_r1.tw1 V C).eps ε Φ ψ s = V.eps ε Φ ψ (s + s0) := by
  have hq := q_ne' x
  have hρ : ∀ w, (ArtinGaloisProofs.e_r1.tw1 V C).ρ w = LocalCorrespondence.LF.nrm s0 w • V.ρ w := fun w => by
    show (C.ρ w).det • V.ρ w = _
    rw [hC]
  have e0 : (ArtinGaloisProofs.e_r1.tw1 V C).tr * LocalCorrespondence.LF.nrm s = V.tr * LocalCorrespondence.LF.nrm (s + s0) := by
    funext w
    show ((ArtinGaloisProofs.e_r1.tw1 V C).ρ w).trace * LocalCorrespondence.LF.nrm s w = (V.ρ w).trace * LocalCorrespondence.LF.nrm (s + s0) w
    rw [hρ, Matrix.trace_smul, smul_eq_mul]
    unfold LocalCorrespondence.LF.nrm
    rw [mul_add, Complex.cpow_add _ _ hq]
    ring
  have e1 : (ArtinGaloisProofs.e_r1.tw1 V C).inv = V.inv := by
    unfold LocalCorrespondence.WD.inv
    refine iInf_congr fun w => iInf_congr fun hw => ?_
    rw [hρ]; simp [LocalCorrespondence.LF.nrm, hw]
  have e2 : (ArtinGaloisProofs.e_r1.tw1 V C).inertiaInvariantsKerMonodromy = V.inertiaInvariantsKerMonodromy := by
    unfold LocalCorrespondence.WD.inertiaInvariantsKerMonodromy; rw [e1]; rfl
  have e3 : -(x.q : ℂ) ^ (-s) • (ArtinGaloisProofs.e_r1.tw1 V C).ρ Φ = -(x.q : ℂ) ^ (-(s + s0)) • V.ρ Φ := by
    rw [hρ, smul_smul]
    congr 1
    unfold LocalCorrespondence.LF.nrm
    rw [hΦ, neg_add, Complex.cpow_add _ _ hq]
    push_cast
    ring_nf
  rw [LocalCorrespondence.WD.eps, LocalCorrespondence.WD.eps, e0, e1, e2, e3]

theorem aW_tw1_eq_of_unramified (ε : LocalCorrespondence.EpsilonFactorFunction) (V : WD x n) (C : WD x 1) (hC : C.Unr) :
    ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (ArtinGaloisProofs.e_r1.tw1 V C) = ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V := by
  have hq := q_ne' x
  unfold ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor
  congr 1
  ext c
  constructor
  · rintro ⟨D, Φ, b, hΦ, hD, h⟩
    obtain ⟨s0, hs0⟩ := unr_nrm C hC hΦ
    refine ⟨D, Φ, b * (x.q : ℂ) ^ ((c : ℂ) * s0), hΦ, hD, fun s => ?_⟩
    have e := epsilon_unramifiedTwist_eq_shift ε V C s0 hs0 hΦ D.ψ (s - s0)
    rw [sub_add_cancel] at e
    rw [← e, h, mul_assoc, ← Complex.cpow_add _ _ hq]
    congr 2
    ring
  · rintro ⟨D, Φ, b, hΦ, hD, h⟩
    obtain ⟨s0, hs0⟩ := unr_nrm C hC hΦ
    refine ⟨D, Φ, b * (x.q : ℂ) ^ (-((c : ℂ) * s0)), hΦ, hD, fun s => ?_⟩
    rw [epsilon_unramifiedTwist_eq_shift ε V C s0 hs0 hΦ D.ψ s, h, mul_assoc, ← Complex.cpow_add _ _ hq]
    congr 2
    ring

end ArtinGaloisProofs.twCond
