import Gln.Functoriality.Statements.LocalFields.WeilDeligneConductor.Defs
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
import Gln.Functoriality.SmallRank.LFunctions.GammaStability.UnramifiedPrincipalSeries
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.OneDimensionalAlgebra
open scoped NumberField Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter MeasureTheory WithZero SymmetricPowerDeduction.Loc Matrix
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneDictionary.AdditiveCharacterChange₂
variable {p : Pt} {ψ : AddChar p.K Circle} {n : ℕ}
theorem character_mul_trivial_weilCharacter (ρ : p.W →* Mat n ℂ) : ch ρ * chQ p 1 = ch ρ := by
  funext g
  by_cases hg : g ∈ p.W
  · lift g to p.W using hg
    simp [chQ, ch, subgroupExtendByZero_of_mem₂ _ g.2]
  · simp [ch, subgroupExtendByZero_of_not_mem _ hg]
theorem det_ne (ρ : p.W →* Mat n ℂ) (w : p.W) : (ρ w).det ≠ 0 := by
  have : IsUnit (ρ w) := (Group.isUnit w).map ρ
  exact ((Matrix.isUnit_iff_isUnit_det _).1 this).ne_zero
theorem twist_eq (ρ : p.W →* Mat n ℂ) (s : ℂ) : ch ρ * nrm p.k p.P s = ch ρ * chQ p (E.om p s) := by
  rw [← one_mul (E.om p s), E.character_mul_normQuasicharacter (rec' ClassFieldsTheory.classFieldTheory_of_reciprocity weil), ← mul_assoc, character_mul_trivial_weilCharacter]
theorem eps_change (g : GoodPsi p (psi p)) (G : GoodPsi p ψ) {α : p.Kˣ} (h : ∀ u, ψ u = psi p (α * u)) (w : p.W)
    (hw : weilReciprocityMap p w = α) (ρ : p.W →* Mat n ℂ) (sm : Smooth ρ) (s : ℂ) :
    deligneEpsilon p ψ (sd p ψ) (ch ρ * nrm p.k p.P s) = (ρ w).det * (E.om p s α : ℂ) ^ n *
      (tate p 1 ψ (sd p ψ) / tate p 1 (psi p) (sd p (psi p))) ^ n * deligneEpsilon p (psi p) (sd p (psi p)) (ch ρ * nrm p.k p.P s) := by
  have c := E.continuous_normQuasicharacter (x := p) s
  have hθ : IsCh p.k p.P n (ch ρ) := ⟨ρ, sm, rfl⟩
  have hθ' := LocalCoefficients.Stab.isCharacter_twist sm c
  have hD : ClassFieldsTheory.D.Eig (fun k : ℕ => (ch ρ * chQ p (E.om p s)) (w ^ k)) ((ρ w).det * (E.om p s α : ℂ) ^ n) := by
    refine ((LocalCoefficients.Stab.eigenvalues_character_pow_det ρ w).tw (d := n) (by simpa using (isWeilCharacter_iff.1 hθ).one) (E.om p s α : ℂ)).congr fun k => ?_
    rw [Pi.mul_apply, LocalLanglandsCorrespondence.psi.reciprocityChar_pow, hw]
  rw [twist_eq, LocalLanglandsCorrespondence.psi.eps_psi g G h w hw hθ' hD (psi'.sd p _ g).1 (psi'.sd p ψ G).1]
end WeilDeligneDictionary.AdditiveCharacterChange₂
namespace WeilDeligneDictionary
open AdditiveCharacterChange₂ in
theorem kPsi : EpsilonAdditiveCharacterChange := by
  rintro p ψ n θ a G ⟨ρ, sm, rfl⟩ ⟨c, c0, hc⟩
  have g := F.psi_good p
  obtain ⟨α, hα⟩ := ClassFieldsTheory.X.dual g G
  obtain ⟨w, hw⟩ := F.rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity p α
  have q := ClassFieldsTheory.H.q_ne p
  have t0 : tate p 1 ψ (sd p ψ) ≠ 0 := by
    rw [LocalLanglandsCorrespondence.psi.tate_one_cpow p ψ G, Complex.cpow_def_of_ne_zero q]; exact Complex.exp_ne_zero _
  have t1 : tate p 1 (psi p) (sd p (psi p)) ≠ 0 := by
    rw [LocalLanglandsCorrespondence.psi.tate_one_cpow p _ g, Complex.cpow_def_of_ne_zero q]; exact Complex.exp_ne_zero _
  refine ⟨(ρ w).det * (tate p 1 ψ (sd p ψ) / tate p 1 (psi p) (sd p (psi p))) ^ n * c,
    mul_ne_zero (mul_ne_zero (det_ne ρ w) (pow_ne_zero _ (div_ne_zero t0 t1))) c0, fun s => ?_⟩
  have o : (E.om p s α : ℂ) = (p.q : ℂ) ^ (-(F.od α : ℂ) * s) := rfl
  rw [eps_change g G hα w hw ρ sm s, hc s, o, ClassFieldsTheory.X.nPsi_eq_nPsi_add_od g G hα, ← Complex.cpow_nat_mul]
  have : (p.q : ℂ) ^ (-(((a + n * (nPsi p (psi p) + F.od α) : ℤ) : ℂ) * s)) =
      (p.q : ℂ) ^ ((n : ℂ) * (-(F.od α : ℂ) * s)) * (p.q : ℂ) ^ (-((((a : ℝ) + n * (nPsi p (psi p) : ℝ) : ℝ) : ℂ) * s)) := by
    rw [← Complex.cpow_add _ _ q]; congr 1; push_cast; ring
  rw [show ((a : ℂ) + n * ((nPsi p (psi p) + F.od α : ℤ) : ℂ)) = (((a + n * (nPsi p (psi p) + F.od α) : ℤ) : ℂ)) by push_cast; ring, this]
  ring
end WeilDeligneDictionary
namespace WeilDeligneDictionary.AdditiveCharacterChange₂
open SymplecticTransfer AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
theorem nPsi_eq_zero_of_unramified {p : Pt} {ψ : AddChar p.K Circle} (G : GoodPsi p ψ) (h : Unram p.v ψ) : nPsi p ψ = 0 := by
  have k := F.trivial_iff_le_conductor p G
  refine le_antisymm (Int.lt_add_one_iff.1 (not_le.1 fun z => ?_))
    ((k 0).1 fun y hy => h.1 y (Valued.toNormedField.norm_le_one_iff.2 hy))
  obtain ⟨y, a, b⟩ := h.2
  refine b ((k _).2 z y ?_)
  by_cases e : Valued.v y = 0
  · rw [e]; exact zero_le
  have e' := (WithZero.exp_log e).symm
  rw [norm_of_val p.v e'] at a
  rw [e', WithZero.exp_le_exp, zero_add]
  have := (zpow_le_zpow_iff_right₀ (LocalCoefficients.Loc.q1 p)).1 (a.trans_eq (zpow_one _).symm)
  exact this
theorem cond_of {p : Pt} {ψ : AddChar p.K Circle} {ρ : Rp (GLv (Fin 1) p.v)} {P Pd : Polynomial ℂ} {c : ℂ} {a : ℕ}
    (G : GoodPsi p ψ) (u : Unram p.v ψ) (g : ρ.Good) (c0 : c ≠ 0)
    (L : HasPairLAndEpsilonFactors ρ (LocalCoefficients.chr p 1) ψ P Pd fun s => c * LocalHarmonicAnalysis.MirabolicRankinSelberg.Xs p.v s ^ (a : ℤ)) : a = WeilDeligneTheory.cond p (LocalCoefficients.Loc.ch1 ρ) := by
  obtain ⟨o, i⟩ := LocalCoefficients.Loc.ch1_spec g
  have c1 : Continuous (1 : p.Kˣ →* ℂˣ) := continuous_const
  have t := (LocalCoefficients.tate11 p _ 1 ρ _ ψ o c1 (ZelevinskyClassification.sy i) Lc.RIso.refl G).2 _ _ _ L
  generalize LocalCoefficients.Loc.ch1 ρ = ω at o t ⊢
  rw [show ω * 1 = ω from MonoidHom.ext fun a => mul_one _] at t
  have e := fun s => (t s).2.2
  simp only [LocalCoefficients.Loc.eps ClassFieldsTheory.deligne41 o G, nPsi_eq_zero_of_unramified G u, add_zero] at e
  have a0 := e 0
  have b0 := e 1
  have q : (qv p.v : ℂ) ^ (-(1 : ℂ)) = ((qv p.v)⁻¹ : ℝ) := by simp [Complex.cpow_neg]
  simp only [LocalHarmonicAnalysis.MirabolicRankinSelberg.Xs, neg_zero, Complex.cpow_zero, _root_.one_zpow, mul_one] at a0 b0
  rw [← a0, q, mul_right_inj' c0] at b0
  have r : ((qv p.v)⁻¹ : ℝ) ^ (a : ℤ) = ((qv p.v)⁻¹ : ℝ) ^ (WeilDeligneTheory.cond p ω : ℤ) := by exact_mod_cast b0
  exact_mod_cast zpow_right_injective₀ (inv_pos.2 (residueCard_pos₃ p.v)) (inv_ne_one.2 (LocalCoefficients.Loc.q1 p).ne') r
theorem scalar_mem {p : Pt} {u : p.Kˣ} {l : ℕ} (a : Valued.v (u : p.K) = 1) (b : Valued.v ((u : p.K) - 1) ≤ exp (-(l : ℤ))) :
    GeneralLinearGroup.scalar (Fin 1) u ∈ GenericNewVector.KOne p.v 1 l := by
  have hn : ‖(u : p.K)‖ = 1 := by simpa using norm_of_val p.v (show Valued.v (u : p.K) = exp 0 by simpa using a)
  refine ⟨mem_integralGL_iff_norm_det.2 ⟨fun i j => ?_, ?_⟩, fun i j _ => ?_⟩
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [GeneralLinearGroup.scalar, hn]
  · simp [GeneralLinearGroup.scalar, hn]
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simpa [GeneralLinearGroup.scalar] using (LocalCoefficients.Loc.k _ _).2 b
end WeilDeligneDictionary.AdditiveCharacterChange₂
namespace WeilDeligneDictionary
open AdditiveCharacterChange₂ in
theorem newOne : NewOne := by
  intro p ρ ψ P Pd c a g cψ u c0 L l y y0
  have G : GoodPsi p ψ := ⟨cψ, fun e => by
    obtain ⟨z, _, b⟩ := u.2
    exact b (by rw [e]; rfl)⟩
  obtain ⟨o, i⟩ := LocalCoefficients.Loc.ch1_spec g
  have S := LocalCoefficients.Loc.sc_of i
  rw [cond_of G u g c0 L]
  constructor
  · intro h
    refine (ClassFieldsTheory.H.tr_iff o).1 fun z a b => ?_
    have := (S _ y).symm.trans (h _ (scalar_mem a (by simpa using b)))
    rw [LocalCoefficients.Loc.dt_scalar] at this
    exact Units.ext (smul_left_injective ℂ y0 (this.trans (one_smul ℂ y).symm))
  · intro h k hk
    rw [S, (ClassFieldsTheory.H.tr_iff o).2 (by exact_mod_cast h) _
      (by simpa using (LocalCoefficients.Loc.od_dt_integral_eq_zero ⟨k, hk.1⟩ ▸ WeilDeligneTheory.F.completion_valued_eq_exp_neg_ord₂ (LocalCoefficients.Loc.dt k) :))
      ((LocalCoefficients.Loc.k _ _).1 (by simpa [det_fin_one] using hk.2 0 0 rfl)), Units.val_one, one_smul]
end WeilDeligneDictionary
