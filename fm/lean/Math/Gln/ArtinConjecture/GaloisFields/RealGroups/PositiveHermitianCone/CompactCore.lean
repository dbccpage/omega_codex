import Gln.ArtinConjecture.GaloisFields.RealGroups.PositiveHermitianCone.SiegelBounds
set_option autoImplicit false
open NumberField Matrix
open scoped ComplexOrder
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅ prodGL atC finiteLatticeHeight)
open UnitaryCusps.UnitarySymmetricSpace₂ (congruenceByInverse archimedeanHeight detF rationalToFiniteAdelic PosDefHermitianCell normalizedHeightGL actionNormalisingFactor)
open LocalHarmonicAnalysis.FlathNumberField ArtinGaloisProofs.t6_core
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGalois.RCt

theorem coreOf_holds : CoreOf := by
  intro h E _ _ _ N K hN hK ε hε
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨hKmax, J, hJ, hJK⟩ := hK
  obtain ⟨-, h2, -, h4, -, -, h7, -, -⟩ := h E (Fin (n + 1))
  obtain ⟨χ, hχ⟩ := exists_chi (K := E) (ι := Fin (n + 1))
  let P : KD (adK χ) (Fin (n + 1)) := ⟨AdelicMaximalCompact₂ E _, isCompact_adelicMaximalCompact₂ χ, iwasawa_adelicGL, hχ⟩
  obtain ⟨ω, Es, c, hω, hE, hUT, hsieg⟩ := LocalHarmonicAnalysis.FlathNumberField.siegel P
  obtain ⟨R, hR, hc⟩ := ModularityOverCMFields.PGLTwoReductionCM.reps (MonoidHom.id _) (prodGL J) (prodGL J) (ModularityOverCMFields.PGLTwoReductionCM.prodGL_open hJ) le_rfl
    (S_cpt hω hE)
  have obj63 : (Pi.single 0 1 : Fin (n + 1) → E) ≠ 0 := fun h0 => by
    have := congrFun h0 0
    simp at this
  let F : GLa E (n + 1) → ℝ := fun r => finiteLatticeHeight r (Pi.single 0 1) * detF r ^ (((n + 1 : ℕ) : ℝ))⁻¹
  have hF0 : ∀ r, 0 ≤ F r := fun r => mul_nonneg (h2 r _ obj63).le (Real.rpow_nonneg (h7 r 1).1.le _)
  obtain ⟨B, hB⟩ := hE.exists_bound_of_continuousOn (Psi_cont (E := E) (n := n)).continuousOn
  classical
  let Fm := ∑ r ∈ hR.toFinset, F r
  let T0 := max 0 (B * Fm / ε)
  let L := (n + 1) * (T0 + n * max c 0)
  refine ⟨Phi '' (ω ×ˢ Es ×ˢ Set.pi Set.univ (fun _ => Set.Icc (-L) L)),
    (hω.prod (hE.prod (isCompact_univ_pi fun _ => isCompact_Icc))).image Phi_cont, hR.toFinset, fun g x hx => ?_⟩
  choose hh hhx using fun w => exists_cholesky_of_posDef (x.2.1 w)
  obtain ⟨γ, u, hu, t, d, hd, k, hk, ht, e⟩ := hsieg (GG hh g)
  set m := (∑ i, t i) / ((n : ℝ) + 1) with hm
  set t' : Fin (n + 1) → ℝ := fun i => t i - m with ht'
  have ht'0 : ∑ i, t' i = 0 := by
    rw [ht', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm]
    push_cast
    field_simp
    ring
  have hγx : γ • x = Phi (u, d, t') := key χ x hh (fun w => (hhx w).symm) g γ u t d k hk e t' m fun i => rfl
  have ef : rationalToAdelicGL₅ E (n + 1) γ * g = pF u * (pF (LocalHarmonicAnalysis.Red.dU d) * pF k) := by
    have := congrArg (pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E)) e
    rwa [map_mul, map_mul, map_mul, map_mul, finitePart_rational₃, finitePart_ofComponents, finitePart_splitTorus₂, mul_one] at this
  obtain ⟨r, hr, k', hk', er⟩ := hc (rationalToAdelicGL₅ E (n + 1) γ * g) ⟨(u, d, pF k), ⟨hu, hd, ModularityOverCMFields.PGLTwoReductionCM.pF_mem_Kf hk⟩, ef.symm⟩
  have hk'K : k' ∈ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) := hKmax (hJK hk')
  set v := (γ⁻¹).val *ᵥ (Pi.single 0 1 : Fin (n + 1) → E) with hv'
  have hv : γ.val *ᵥ v = Pi.single 0 1 := by
    rw [hv', mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  have hv0 : v ≠ 0 := fun h0 => obj63 (by rw [← hv, h0, mulVec_zero])
  have hl := hx v hv0
  rw [← normalizedHeightGL_inv h n.succ_pos γ x g v, hv, hγx, er] at hl
  unfold normalizedHeightGL at hl
  rw [archimedeanHeight_iwasawaChart (hUT u hu) d t' ht'0, (h4 r k' _ hk'K).1, (h7 r k').2, (h4 r k' (Pi.single 0 1) hk'K).2, mul_one] at hl
  have hPs : Psi d ≤ B := (Real.le_norm_self _).trans (hB d hd)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB d hd)
  have hFr : F r ≤ Fm := Finset.single_le_sum (fun r _ => hF0 r) (hR.mem_toFinset.2 hr)
  have hs : 2 * t' 0 ≤ T0 := s_le hε (card_pos (E := E)) hPs hB0 (hF0 r) hFr (by
    refine hl.trans_eq ?_
    rw [show Real.exp (-(2 * t' 0)) = Real.exp (-t' 0) ^ 2 by rw [sq, ← Real.exp_add]; ring_nf]
    simp only [F]
    ring)
  have hT : 0 ≤ T0 := le_max_left _ _
  have hbox := t_bounds t' (max c 0) T0 (le_max_right _ _) hT (by linarith) (fun j hj => by
    have := ht ⟨j, by omega⟩ ⟨j + 1, hj⟩ (covby_succ hj)
    simp only [ht']
    linarith [le_max_left c 0]) ht'0
  refine ⟨γ, ⟨(u, d, t'), ⟨hu, hd, fun i _ => hbox i⟩, hγx.symm⟩, r, hR.mem_toFinset.2 hr, ?_⟩
  rw [er, inv_mul_cancel_left]
  exact hJK hk'

end ArtinGalois.RCt
