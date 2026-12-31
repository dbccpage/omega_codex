import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.FourierTransformSide
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv
open B2 WhittakerUnfolding
theorem WhittakerUnfolding.Pw_apply_zero {Om Y : Type} [Field Om] [AddCommGroup Y] [Module Om Y] {R : ℕ → Y → Y} (hR : ∀ i, R i 0 = 0) (l : List Om) : ∀ n, OperatorProductCoeff R l n 0 = 0 := by
  induction l with
  | nil => intro n; simp [OperatorProductCoeff]
  | cons y l ih => intro n; simp [OperatorProductCoeff, ih, hR]
theorem whittakerUnfolding_of : CuspFormHypothesesConjunction → LocalAlgebraFacts → WhittakerSumInvariance → LocalMatrixFunctionProperty → Mx → WhittakerUnfolding := by
  intro kf kl w3 cc mx ka K Om _ _ _ _ F k hF ne w Wh s hw h
  obtain ⟨κ, hκ⟩ := exists_Kap (k := k) hF (kG1 kf)
  obtain ⟨τ, b, hb, ta, td, t1, t2, tw⟩ := exists_tau (k := k) hF s
  have hC := oU_tp_a0_ne_zero kf mx hF hw h
  have hκ' := kap_tr hκ (τ := τ) (fun z hz => (t1 z fun e => hF.2.2.2.2.1 (e ▸ hz)).trans (centralDivisorElement_apply_eq_one (D_T hF (Finset.mem_insert_of_mem hz)))) t2 hC
  refine ⟨_, _, tp F.pi (a0 F k), _, _, hd (a0 F k) (k + 1), hκ, hκ', isAdelicFamily_tp_of_units _ _, fun x hx hD => ⟨a0_x hx hD, ?_⟩⟩
  obtain ⟨c, cV, c0, v0, un, ev⟩ := core (k := k) kf hF hx mx w3
  have ev : FourierSideEigenvalueCondition hF κ cV := fun d f => ev d f hκ
  have q0 : (Nat.card ka : Om) ≠ 0 := hF.2.2.2.2.2.2.2.1 ▸ pow_ne_zero _ (sq_ne hF)
  have fr := frame0 hF (kG1 kf) (ne_and_notMem_of_notMem_places hx).2 hD
  have ch : Lo.Chain := kl.2.2.2.2.2.1
  refine ⟨c * cV * ((Nat.card ka : Om) ^ de (a0 F k) * κ (tp F.pi (a0 F k)) * oU Wh (tp F.pi (a0 F k))),
    mul_ne_zero (mul_ne_zero c0 v0) (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ q0) hκ.2.2.1) hC), fun A η B B' φ d hd hE hB hB' => ?_⟩
  have hE : IsMulVecEquivariant φ := by
    rintro g _ ⟨u, rfl⟩ ξ
    rw [rm_map_eq_map_residue]; exact hE g u ξ
  intro a
  by_cases h0 : φ = 0
  · subst h0
    have z1 : ∀ s, FT F x s (0 : ResidueVectorForm Om x k) = 0 := fun s => by funext g y; simp [Cv.FT]
    have z2 : ResidueVectorTransform F x (0 : ResidueVectorForm Om x k) = 0 := by
      funext g y
      by_cases hy : y = 0
      · exact hy ▸ (residueVectorTransform_vecMul_residueMatrix_inv ch fr hE (fun _ => rfl) g).1
      · obtain ⟨u, hu, rfl⟩ := trans_row hy (Fin.last k)
        exact (residueVectorTransform_vecMul_residueMatrix_inv ch fr hE (fun _ => rfl) g).2 u hu
    have z3 := Pw_apply_zero (Om := Om) (R := Cv.ResidueVectorHeckeSum (k := k) F x) fun i => by funext g y; simp [Cv.ResidueVectorHeckeSum, lc]
    have z4 := Pw_apply_zero (Om := Om) (R := ResidueFormHeckeOperator (k := k) F x) fun i => by funext g y; simp [ResidueFormHeckeOperator, lc]
    have z5 : wh F (fun _ : Fam ka K (k + 1) => 0) = 0 := whittaker_eq_of_isWhittakerFunction kf hF isWhittakerFunction_zero_zero
    simp only [z1, z2, z3, z4, z5, DegreePairing, DegreeClassIntegral, Pi.zero_apply, mul_zero, finsum_zero, zero_div, implies_true, and_self]
  obtain ⟨W, rw, hQ, tj, hE', wb, wn, wz⟩ := exists_W kf kl hF hx hd hE h0
  have hA := dat_A kf hF hd h0
  have hη : η ^ (k + 2) ≠ 0 := pow_ne_zero _ fun e => h0 (funext fun g => funext fun ξ => by
    simpa [e] using (hd ξ).2.2.2 b (g * b⁻¹) hb)
  have tw := tw x W η wb wn
  have rp := fun i (φ W : ResidueVectorForm Om x k) h => (rw_R kf kl hF i φ W h).1
  have rm := fun i (φ W : ResidueVectorForm Om x k) h => (rw_R kf kl hF i φ W h).2
  obtain ⟨-, u1, u2⟩ := un d hw ne h (Or.inl rfl) hκ hd hE rw hQ tj
  obtain ⟨v1, v2, v3⟩ := un d hw ne h (Or.inr rfl) hκ' hd hE rw hQ tj
  refine ⟨?_, fun z => ?_, fun z => ?_⟩
  · simp only [whittaker_eq_of_isWhittakerFunction kf hF (isResidueVectorWhittakerFunction_power_sum kf hF rp (residueWhittakerPair_fourierTransform kf hF rw 1) _ _ _)]
    rw [u2, mul_left_comm, cl1 kf kl mx hF hw h hx cc hD hκ hA hQ hE' d ev hB u1]; ring
  · simp only [whittaker_eq_of_isWhittakerFunction kf hF (isResidueVectorWhittakerFunction_power_sum kf hF rm rw _ _ _)]
    rw [v3, mul_left_comm, show B2.hd (a0 F k) (k + 1) + a - d = B2.hd (a0 F k) (k + 1) - (d - a) by ring,
      cl2 kf kl mx hF hw h hx t1 cc hD hκ hA hQ hE' d ev ta td t2 hC hη tw hκ' hB' (fun ξ e => wz ξ fun g => z g ξ e) v2, Pi.single_zero]; ring
  · simp only [whittaker_eq_of_isWhittakerFunction kf hF (isWhittakerFunction_translate (kWU kf) (fr_neg hF) (isResidueVectorWhittakerFunction_power_sum kf hF rm (residueWhittakerPair_fourierTransform kf hF (residueWhittakerPair_residueVectorTransform kf hF ch fr hE z hE' (wz 0 z) rw) (-1)) _ _ _) (ad_single _ _))]
    rw [v3, mul_left_comm, show B2.hd (a0 F k) (k + 1) + a + (k + 2) * x.deg - d = B2.hd (a0 F k) (k + 1) - (d - (a + (k + 2) * x.deg)) by ring,
      cl3 kf kl mx hF hw h hx t1 cc hD hκ hA hQ hE' d ev ta td t2 hC hη tw hκ' hB' tj (wz 0 z) v1]; ring
end PadicSections.G.FunctionFieldLanglands.Cv
