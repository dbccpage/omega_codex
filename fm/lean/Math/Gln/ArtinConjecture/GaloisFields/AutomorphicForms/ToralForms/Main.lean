import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.LocalLanglandsBridge
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalFixedSpaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralForms.LFactorZero
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralForms.LFactorComparison
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Matrix LocalCorrespondence LocalCorrespondence.LF NumberField Polynomial
noncomputable section
namespace ArtinGaloisProofs.F8B_tor

set_option maxHeartbeats 800000 in
theorem chr_cc {K : CharactersWithLocalConditions.Fld} [NumberField K] (w : RamanujanSelberg.Pl K) (χ : (LocalCorrespondence.lf w).Kˣ →* ℂˣ) (h : Continuous χ) :
    ∃ τ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) 1, τ.IsCentralCharacter χ ∧ τ.rp = LocalCoefficients.chr (WeilDeligneTheory.ptV K w) χ := by
  refine ⟨GenericIrreducibleCharacters.mk (x := LocalCorrespondence.lf w) (LocalCoefficients.chr (WeilDeligneTheory.ptV K w) χ) (BaseChangeAndInduction.good_chr h), fun z a => ?_, rfl⟩
  rw [GenericIrreducibleCharacters.diagonal_eq_generalLinearGroup_scalar]
  show ((χ (GeneralLinearGroup.det _) : ℂ) • (1 : Module.End ℂ ℂ)) a = _
  have : GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 1) z : (LocalCorrespondence.lf w).G 1) = z :=
    Units.ext (by simp [GeneralLinearGroup.scalar])
  rw [this]; rfl

set_option maxHeartbeats 800000 in
theorem exps {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} {w : RamanujanSelberg.Pl K} (hn : 1 < n)
    (hc : RamanujanSelberg.IsCuspForm φ) {a ε r} (L : LocalCorrespondence.IsLocalLanglandsData a ε r) {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n} (hσ : ArtinGalois.Aut.Loc w φ σ)
    {V : LocalCorrespondence.WD (LocalCorrespondence.lf w) n} (hi : (r _ n σ).Iso V) (U : Fin n → LocalCorrespondence.WD (LocalCorrespondence.lf w) 1) (hU : LocalCorrespondence.WD.IsSum U 0 V)
    (Φ : (LocalCorrespondence.lf w).W) (hΦ : deg Φ = -1) (k : Fin n) :
    0 < ‖(U k).ρ Φ 0 0‖ ∧ |Real.log ‖(U k).ρ Φ 0 0‖| < Real.log (LocalCorrespondence.lf w).q / 2 := by
  have hn0 : 0 < n := by omega
  obtain ⟨π, hu, hl⟩ := RamanujanSelberg.down K ⟨n, hn0, φ, hc⟩
  have hiso : AutomorphicRepresentationsGL.IsIsomorphicRep σ.rp (π.loc w) := ArtinGaloisProofs.FlathLocalFixedLines.loc_link hn0 hσ hl
  obtain ⟨good, gen, gp, -⟩ := AutomorphicTensorProduct.CoreHypothesesAssembly.globalization_holds₂ K n π w hn0
  obtain ⟨D, hD⟩ := ((Fin1.san LocalCorrespondence.dic).1 (LocalCorrespondence.lf w)).2.1 (AutomorphicTensorProduct.ψv w) gp.1 gp.2
  have gs : σ.Generic := (LocalCorrespondence.generic_induced_data_holds.gen _ n σ D.ψ D.cont D.ne).2
    (by rw [hD]; unfold AutomorphicRepresentationsGL.Generic at gen ⊢; rw [whittaker_eq_of_iso hiso]; exact gen)
  obtain ⟨σk, hk⟩ := L.2.2.surj (LocalCorrespondence.lf w) 1 (U k)
  obtain ⟨ω, hωc, hω⟩ := LocalCorrespondence.generic_induced_data_holds.auxiliary_fact₂ _ 1 σk
  have fixerSolution_k : ∀ g, (U k).ρ g 0 0 = ω (a _ g) := fun g => by
    rw [← iso_one hk g, ← L.2.2.cc _ 1 σk ω hω g, Matrix.det_fin_one]
  set R : ℝ := ‖(U k).ρ Φ 0 0‖ with hRdef
  have R0 : 0 < R := by rw [hRdef, fixerSolution_k]; exact norm_pos_iff.2 (Units.ne_zero _)
  have hdeg : ∀ g, deg g = 0 → ‖(ω (a (LocalCorrespondence.lf w) g) : ℂ)‖ = 1 := fun g hg =>
    unit_one ω hωc _ (by rw [(L.1 _).2.1, hg, zpow_zero])
  obtain ⟨τ, hτ, hτr⟩ := chr_cc w (uinv ω) (continuous_uinv₂ ω hωc)
  have hτu : ∀ g, (r _ 1 τ).ρ g 0 0 = uinv ω (a _ g) := fun g => by
    rw [← L.2.2.cc _ 1 τ _ hτ g, Matrix.det_fin_one]
  have gt : AutomorphicRepresentationsGL.Generic (LocalCoefficients.chr (WeilDeligneTheory.ptV K w) (uinv ω)) (AutomorphicTensorProduct.ψv w) :=
    hτr ▸ hD ▸ (LocalCorrespondence.generic_induced_data_holds.gen _ 1 τ D.ψ D.cont D.ne).1 (LocalCorrespondence.generic_induced_data_holds.gen1 _ τ)
  obtain ⟨P, Pd, e, hLE⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_LE (π.loc w) (LocalCoefficients.chr (WeilDeligneTheory.ptV K w) (uinv ω)) (AutomorphicTensorProduct.ψv w) hn0 Nat.one_pos good
    (BaseChangeAndInduction.good_chr (continuous_uinv₂ ω hωc)) gp.1 gp.2 gen gt
  have hz := (AutomorphicTensorProduct.CoreHypothesesAssembly.exponent_finite_place_holds K n π w hn0 hu).2.2 (uinv ω) P Pd e (continuous_uinv₂ ω hωc) (norm_uinv_eq_one ω) hLE
  obtain ⟨T, hT⟩ := (Fin1.parameterFacts_holds LocalCorrespondence.dic).ten _ n 1 (r _ n σ) (r _ 1 τ)
  obtain ⟨T', hT'⟩ := (Fin1.parameterFacts_holds LocalCorrespondence.dic).dual _ _ T
  obtain ⟨Q, q0, q1⟩ := ArtinGaloisProofs.GammaDeterminesLEpsilon.exists_polynomial_eval_zero_one_Linv_eq T Φ
  obtain ⟨Qd, d0, d1⟩ := ArtinGaloisProofs.GammaDeterminesLEpsilon.exists_polynomial_eval_zero_one_Linv_eq T' Φ
  have lQ : T.WeilDeligneLFactorInv Φ = AutomorphicRepresentationsGL.evq w Q := funext q1
  have lQd : T'.WeilDeligneLFactorInv Φ = AutomorphicRepresentationsGL.evq w Qd := funext d1
  have pr := L.2.2.pair _ D n 1 σ τ T T' Φ Nat.one_pos gs (LocalCorrespondence.generic_induced_data_holds.gen1 _ τ) hT hT' hΦ
  rw [lQ, lQd] at pr
  obtain ⟨eP, ePd⟩ := same_poly D hn σ τ gs hiso (hτr.symm ▸ hD.symm ▸ hLE) pr q0 d0
  subst eP ePd
  obtain ⟨hN, b, hb⟩ := exists_eigenbasis_of_isSum U V _ hU hi
  obtain ⟨TN, b', hb'⟩ := tensor_character_eigenbasis _ _ T hN hT b _ hb
  obtain ⟨TN', hdual⟩ := dual_eig T T' TN b' _ hb' hT'
  obtain ⟨y, y0, hy⟩ := hdual k
  have hc : ∀ g, (U k).ρ g 0 0 * (r _ 1 τ).ρ g 0 0 = (‖(ω (a _ g) : ℂ)‖ : ℂ) := fun g => by
    rw [hτu, fixerSolution_k, mul_uinv_eq_norm]
  have q1' : (1 : ℝ) < (LocalCorrespondence.lf w).q := by exact_mod_cast ArtinGaloisProofs.SmallParameterLocalFactorBounds.q_one_lt _
  have lq : 0 < Real.log (LocalCorrespondence.lf w).q := Real.log_pos q1'
  set s : ℝ := Real.log R / Real.log (LocalCorrespondence.lf w).q with hs
  have hRs : ((LocalCorrespondence.lf w).q : ℂ) ^ (s : ℂ) = (R : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (by positivity), Real.rpow_def_of_pos (by linarith), hs,
      mul_div_cancel₀ _ lq.ne', Real.exp_log R0]
  have hR : (‖(ω (a (LocalCorrespondence.lf w) Φ) : ℂ)‖ : ℂ) = R := by rw [hRdef, fixerSolution_k]
  have z1 : T.WeilDeligneLFactorInv Φ (s : ℂ) = 0 := Linv_eq_zero_of_eigenvector T Φ _ TN (b' k) (b'.ne_zero k) _ (hb' k)
    (fun g hg => by rw [hc, hdeg g hg]; simp)
    (by rw [hc, hR, Complex.cpow_neg, hRs]; exact inv_mul_cancel₀ (by exact_mod_cast R0.ne'))
  have z2 : T'.WeilDeligneLFactorInv Φ (-(s : ℂ)) = 0 := Linv_eq_zero_of_eigenvector T' Φ _ TN' y y0 _ hy
    (fun g hg => by simp [hc, hdeg g hg])
    (by rw [hc, hR, neg_neg, hRs]; exact mul_inv_cancel₀ (by exact_mod_cast R0.ne'))
  have u1 : s < 1 / 2 := by
    by_contra c
    exact (hz (s : ℂ) (by simpa using not_lt.1 c)).1 (by rw [← lQ]; exact z1)
  have u2 : -s < 1 / 2 := by
    by_contra c
    exact (hz (-(s : ℂ)) (by simpa using not_lt.1 c)).2 (by rw [← lQd]; exact z2)
  refine ⟨R0, ?_⟩
  have e1 : Real.log R = s * Real.log (LocalCorrespondence.lf w).q := by rw [hs, div_mul_cancel₀ _ lq.ne']
  rw [e1, abs_mul, abs_of_pos lq, div_eq_mul_one_div (Real.log _), mul_comm]
  exact mul_lt_mul_of_pos_left (abs_lt.2 ⟨by linarith, u1⟩) lq

end ArtinGaloisProofs.F8B_tor

theorem ArtinGalois.Fam.n_InTor_holds : ArtinGalois.Fam.N_InTor := by
  unfold ArtinGalois.Fam.N_InTor ArtinGalois.Fam.InTor
  intro _ K _ n φ w hCu hT ar ε r hL V hV
  obtain ⟨U, hU⟩ := hT ar ε r hL V hV
  refine ⟨U, hU, fun i j hij h => ?_⟩
  have hn : 1 < n := by
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    simp at hij
    omega
  obtain ⟨σ, hσ, hiso⟩ := hV
  obtain ⟨Φ, hΦ⟩ := (LocalCorrespondence.Fin1.parameterFacts_holds LocalCorrespondence.dic).phi (LocalCorrespondence.lf w)
  obtain ⟨i0, hi⟩ := ArtinGaloisProofs.F8B_tor.exps hn hCu.1 hL hσ hiso U hU Φ hΦ i
  obtain ⟨j0, hj⟩ := ArtinGaloisProofs.F8B_tor.exps hn hCu.1 hL hσ hiso U hU Φ hΦ j
  have q1 : (1 : ℝ) < (LocalCorrespondence.lf w).q := by exact_mod_cast ArtinGaloisProofs.SmallParameterLocalFactorBounds.q_one_lt _
  have e : ‖(U i).ρ Φ 0 0‖ = ((LocalCorrespondence.lf w).q : ℝ)⁻¹ * ‖(U j).ρ Φ 0 0‖ := by
    rw [h Φ, norm_mul]
    congr 1
    simp [LocalCorrespondence.LF.nrm, hΦ, Complex.cpow_neg_one]
  rw [e, Real.log_mul (inv_ne_zero (by linarith)) j0.ne', Real.log_inv, abs_lt] at hi
  rw [abs_lt] at hj
  linarith
