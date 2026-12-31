import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerFunctions.Asymptotics
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.InverseLFactorPolynomial
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.WeilCharacterEigenvector
set_option autoImplicit false
open NumberField Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WhittakerGaugeCentral
open LocalCorrespondence LocalCorrespondence.LF

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem weilNormPow_zero (w : x.W) : nrm (0 : ℂ) w = 1 := by simp [nrm]

theorem det_tw_sum {k : ℕ} {d : Fin k → ℕ} (V : ∀ i, WD x (d i)) (t : Fin k → ℂ) (U : WD x n)
    (h : WD.IsSum V t U) (w : x.W) :
    (U.ρ w).det = ∏ i, nrm (t i) w ^ d i * ((V i).ρ w).det := by
  obtain ⟨hn, j, hj, hi⟩ := h
  have h' : WD.IsSum (fun i => LocalCorrespondence.LocalFieldBasicFacts.twistWeilDeligne₂ (V i) (t i)) 0 U := ⟨hn, j, hj, fun i => ⟨(hi i).1, fun w => by
    show U.ρ w * j i = nrm 0 w • (j i * (nrm (t i) w • (V i).ρ w))
    rw [weilNormPow_zero, one_smul, Matrix.mul_smul]
    exact (hi i).2 w⟩⟩
  rw [ArtinGaloisProofs.e_loc3.det_sum _ U h' w]
  refine Finset.prod_congr rfl fun i _ => ?_
  show (nrm (t i) w • (V i).ρ w).det = _
  rw [Matrix.det_smul, Fintype.card_fin]

theorem norm_nrm (s : ℂ) (w : x.W) : ‖nrm s w‖ = (x.q : ℝ) ^ ((deg w : ℝ) * s.re) := by
  have hq : 0 < x.q := Nat.pos_of_ne_zero fun h => LocalCorrespondence.LocalFieldBasicFacts.q_ne x (by simp [h])
  rw [nrm, Complex.norm_natCast_cpow_of_pos hq]
  congr 1
  simp

theorem ev_smul_eq_centralCharacter_mul {σ : LocalCorrespondence.Irr x n} {ω : x.Kˣ →* ℂˣ} (hω : σ.IsCentralCharacter ω) (Λ : σ.V →ₗ[ℂ] ℂ) (a : σ.V) (z : x.Kˣ)
    (M : Matrix (Fin n) (Fin n) x.K) :
    LocalCorrespondence.ev (fun g => Λ (σ.π g a)) ((z : x.K) • M) = (ω z : ℂ) * LocalCorrespondence.ev (fun g => Λ (σ.π g a)) M := by
  by_cases hM : M.det = 0
  · simp [LocalCorrespondence.ev, Matrix.det_smul, hM]
  · have h1 : ((z : x.K) • M).det ≠ 0 := by
      rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ z.ne_zero) hM
    simp only [LocalCorrespondence.ev, dif_pos h1, dif_pos (show M.det ≠ 0 from hM)]
    have e : GeneralLinearGroup.mkOfDetNeZero ((z : x.K) • M) h1
        = RamanujanSelberg.blockScalarDiagonal n z * GeneralLinearGroup.mkOfDetNeZero M hM := by
      refine Units.ext ?_
      show (z : x.K) • M = (diagonal fun a : Fin n => if a.val < n then (z : x.K) else 1) * M
      ext i j
      simp [diagonal_mul]
    rw [e, map_mul, Module.End.mul_apply, hω, map_smul, smul_eq_mul]

theorem omega_bd (σ : LocalCorrespondence.Irr x n) (hE : ArtinGalois.EllipticWhittakerLocal.HasExponentsBelowHalf σ) {ω : x.Kˣ →* ℂˣ} (hω : σ.IsCentralCharacter ω) (ϖ : x.Kˣ)
    (hϖ : RamanujanSelberg.Unif x.v ϖ) :
    (x.q : ℝ) ^ (-(n : ℝ) / 2) ≤ ‖(ω ϖ : ℂ)‖ ∧ ‖(ω ϖ : ℂ)‖ ≤ (x.q : ℝ) ^ ((n : ℝ) / 2) := by
  obtain ⟨a, ε, rr, hL⟩ := (LocalCorrespondence.local_langlands_of_supercuspidal_correspondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).2.2.1
  obtain ⟨k, d, V, t, hV, ht, hs⟩ := hE a ε rr hL
  obtain ⟨hsur, hnorm, -⟩ := hL.1 x
  obtain ⟨w, hw⟩ := hsur ϖ
  have hq : (1 : ℝ) < x.q := ArtinGaloisProofs.l4.q_gt x
  have hdeg : deg w = -1 := by
    have h := hnorm w
    rw [hw, ArtinGaloisProofs.l4.norm_unif ϖ hϖ] at h
    exact ((zpow_right_injective₀ (by linarith) (ne_of_gt hq)) h).symm
  have hcc := hL.2.2.cc x n σ ω hω w
  rw [hw] at hcc
  have hn : n = ∑ i, d i := hs.1
  have e : ‖(ω ϖ : ℂ)‖ = (x.q : ℝ) ^ (∑ i, -(t i).re * (d i : ℝ)) := by
    rw [← hcc, det_tw_sum V t _ hs w, norm_prod, Real.rpow_sum_of_pos (by linarith)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [norm_mul, norm_pow, (hV i).2 w, norm_nrm, norm_nrm, hdeg, ← Real.rpow_natCast,
      ← Real.rpow_mul (by linarith), ← Real.rpow_add (by linarith)]
    congr 1
    simp
  have hb : |∑ i, -(t i).re * (d i : ℝ)| ≤ (n : ℝ) / 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hn, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul, abs_neg, Nat.abs_cast]
    have := mul_le_mul_of_nonneg_right (ht i).le (Nat.cast_nonneg (α := ℝ) (d i))
    linarith
  rw [abs_le] at hb
  rw [e]
  exact ⟨Real.rpow_le_rpow_of_exponent_le hq.le (by linarith [hb.1]), Real.rpow_le_rpow_of_exponent_le hq.le hb.2⟩

end ArtinGaloisProofs.WhittakerGaugeCentral

theorem ArtinGalois.EllipticWhittakerLocal.centralCharacterModulusClaim_holds : ArtinGalois.EllipticWhittakerLocal.CentralCharacterModulusClaim := by
  unfold ArtinGalois.EllipticWhittakerLocal.CentralCharacterModulusClaim ArtinGalois.EllipticWhittakerLocal.CentralCharacterModulusBound
  intro x D n σ ψ _ _ _ hE W hW
  obtain ⟨ω, -, hω⟩ := LocalCorrespondence.generic_induced_data_holds.auxiliary_fact₂ x n σ
  obtain ⟨Λ, a, -, rfl⟩ := hW
  obtain ⟨h1, h2⟩ := ArtinGaloisProofs.WhittakerGaugeCentral.omega_bd σ hE hω D.ϖ D.unif
  refine ⟨(ω D.ϖ : ℂ), h1, h2, fun ν k => ?_⟩
  rw [← ArtinGaloisProofs.WhittakerGaugeCentral.ev_smul_eq_centralCharacter_mul hω Λ a D.ϖ, ← Matrix.smul_mul, ← Matrix.diagonal_smul]
  congr 3
  funext l
  simp [Pi.smul_apply, zpow_add_one₀ D.ϖ.ne_zero, mul_comm]
