import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SplitSurjectivity
import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SplitFunctionalHypotheses
import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SplitWeightDensity
import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.FixedVectors
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitShellWeight
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity

def BvC (m : ℕ) (C : ℝ) : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k]
  [Algebra F k] (G : Glob F k) (Q : QS G) (t : Q.x.G (m + 1)), t.val.IsDiag →
  (∀ a b : Fin (m + 1), b.val = a.val + 1 →
    (∀ y : Q.x.K, ‖y‖ ≤ 1 → Q.D.ψ (t.val a a * (t.val b b)⁻¹ * y) = 1) ∧
    ∃ y : Q.x.K, ‖y‖ ≤ Q.x.q ∧ Q.D.ψ (t.val a a * (t.val b b)⁻¹ * y) ≠ 1) →
  ∃ a₀ κ : ℂ, κ ≠ 0 ∧ Q.SplitWhittakerOfTestFunction (splitCentreMaximalCompactIndicator Q t) 1 1 = κ ∧
    ∀ (c : ℂ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), c ≠ 0 →
      (∀ s, (Q.x.q : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) < ‖s.det‖ → ‖s.det‖ ≤ 1 → Φ s = c * splitCentreMaximalCompactIndicator Q t s) →
    ∀ (φ : RamanujanSelberg.G k (m + 1) → ℂ) (σ₁ : LocalCorrespondence.Irr Q.x (m + 1)),
      (∃ v : σ₁.V, v ≠ 0 ∧ ∀ g ∈ RamanujanSelberg.KO Q.x.v (m + 1), σ₁.π g v = v) → ArtinGalois.Aut.Loc Q.w φ σ₁ →
      (∃ σ₂ : LocalCorrespondence.Irr Q.x (m + 1), σ₁.IsDual σ₂) ∧ ∀ σ₂ : LocalCorrespondence.Irr Q.x (m + 1), σ₁.IsDual σ₂ →
        ∃ ρ : ℝ, C⁻¹ ≤ ρ ∧ ρ ≤ C ∧ Q.Bv Φ σ₁ σ₂ (c * a₀ * ρ) ∧ ∀ b : ℂ, Q.Bv Φ σ₁ σ₂ b → b = c * a₀ * ρ

example (h : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.SplitDistributionUnramified) (m : ℕ) : ∃ C : ℝ, 0 < C ∧ BvC m C := h m

section loc
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)

theorem q_gt : (1 : ℝ) < (Q.x.q : ℝ) := by
  have := HeightOneSpectrum.one_lt_absNorm Q.x.v
  unfold LocalCorrespondence.LF.q
  exact_mod_cast this

theorem det_upperUnitriangular_eq_one₂ {N : ℕ} (b : QL.Tri N → Q.x.K) : (Q.uT b).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [QS.uT]
  · intro i j hij
    have h1 : i ≠ j := fun h => (lt_irrefl _ (h ▸ hij))
    have h2 : ¬ i < j := fun h => lt_asymm h hij
    simp [QS.uT, h1, h2]

theorem localWeight_eq_mul_of_eq_on_det_shell {N : ℕ} (hN : 0 < N) (Φ Ψ : Matrix (Fin N) (Fin N) Q.x.K → ℂ) (c : ℂ)
    (h : ∀ s, (Q.x.q : ℝ) ^ (-(N : ℤ)) < ‖s.det‖ → ‖s.det‖ ≤ 1 → Φ s = c * Ψ s) :
    Q.SplitWhittakerOfTestFunction Φ 1 1 = c * Q.SplitWhittakerOfTestFunction Ψ 1 1 := by
  unfold QS.SplitWhittakerOfTestFunction
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  funext b
  have hd : ‖((Q.uT b)⁻¹).det‖ = 1 := by
    rw [Matrix.det_nonsing_inv, det_upperUnitriangular_eq_one₂]; simp
  have hs : ((1 : Q.x.G N).val)⁻¹ * (Q.uT b)⁻¹ * (1 : Q.x.G N).val = (Q.uT b)⁻¹ := by simp
  rw [hs, h _ ?_ hd.le]
  · ring
  · rw [hd]
    exact zpow_lt_one_of_neg₀ (q_gt Q) (by simpa using hN)
end loc

section ko
variable {k : Type} [Field k] [NumberField k] {w : IsDedekindDomain.HeightOneSpectrum (𝓞 k)}

theorem mem_glIntegers_iff_norm_det_eq_one {N : ℕ} (M : GL (Fin N) (w.adicCompletion k)) :
    M ∈ RamanujanSelberg.KO w N ↔ (∀ i j, ‖M.val i j‖ ≤ 1) ∧ ‖M.val.det‖ = 1 := by
  constructor
  · rintro ⟨M₀, rfl⟩
    refine ⟨fun i j => (SymplecticTransfer.mem_int_iff _).1 (M₀.val i j).2, ?_⟩
    have hu : IsUnit (M₀.val.det) := Matrix.isUnits_det_units M₀
    have hd : (Matrix.GeneralLinearGroup.map (w.adicCompletionIntegers k).subtype M₀).val.det =
        (((M₀.val.det : w.adicCompletionIntegers k)) : w.adicCompletion k) := by
      show ((w.adicCompletionIntegers k).subtype.mapMatrix (M₀ : Matrix (Fin N) (Fin N) _)).det = _
      rw [← RingHom.map_det]; rfl
    rw [hd, LocalLanglandsCorrespondence.ch.n1]
    exact (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one).1 hu
  · rintro ⟨h1, h2⟩
    let M₀ : Matrix (Fin N) (Fin N) (w.adicCompletionIntegers k) :=
      Matrix.of fun i j => ⟨M.val i j, (SymplecticTransfer.mem_int_iff _).2 (h1 i j)⟩
    have hdet : ((M₀.det : w.adicCompletionIntegers k) : w.adicCompletion k) = M.val.det := by
      have : ((w.adicCompletionIntegers k).subtype).mapMatrix M₀ = M.val := by ext i j; rfl
      rw [← this, ← RingHom.map_det]; rfl
    have hu : IsUnit M₀.det :=
      (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one).2
        (by rw [hdet]; exact (LocalLanglandsCorrespondence.ch.n1 _).1 h2)
    refine ⟨Matrix.GeneralLinearGroup.mk'' M₀ hu, ?_⟩
    ext i j
    rfl
theorem norm_one_of_shell {k : Type} [Field k] [NumberField k] {w : IsDedekindDomain.HeightOneSpectrum (𝓞 k)}
    {N : ℕ} (hN : 0 < N) (z : w.adicCompletion k) (hz : z ≠ 0)
    (h1 : (Ideal.absNorm w.asIdeal : ℝ) ^ (-(N : ℤ)) < ‖z‖ ^ N) (h2 : ‖z‖ ^ N ≤ 1) : ‖z‖ = 1 := by
  obtain ⟨m, hm⟩ := SymplecticTransfer.exists_norm_zpow hz
  have hq : (1 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm w
  have hm' : ‖z‖ = (Ideal.absNorm w.asIdeal : ℝ) ^ m := hm
  rw [hm'] at h1 h2 ⊢
  rw [← zpow_natCast, ← zpow_mul] at h1 h2
  have a1 : m * (N : ℤ) ≤ 0 := by
    have := (zpow_le_zpow_iff_right₀ hq).1 (h2.trans_eq (zpow_zero _).symm)
    exact this
  have a2 : -(N : ℤ) < m * (N : ℤ) := (zpow_lt_zpow_iff_right₀ hq).1 h1
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hm0 : m = 0 := by nlinarith
  rw [hm0, zpow_zero]

end ko

section
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ}

theorem basePair_condition_of_massFormula_split (S : Sys T Tw n gc g κ O) (hY : ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S) :
    ArtinGalois.AutomorphicHeckeAnalysis.L12.EOk S (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S) := by
  have h : ∃ x, ArtinGalois.AutomorphicHeckeAnalysis.L12.EOk S x := hY.2
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 ArtinGalois.AutomorphicHeckeAnalysis.L12.T0
  rw [dif_pos h, dif_pos h]
  exact Classical.choose_spec h

theorem key_v (hSurj : SplitComponentSurjective) (hLoc : ArtinGalois.AutomorphicHeckeAnalysis.Uw.LocExM) (hSpan : SpanLoc) (hN : Tw.N = 2 * n + 1)
    (S : Sys T Tw n gc g κ O) (hY : ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S) (C : ℝ) (hBvC : BvC (2 * n) C)
    (v : (places k).V) (hv : v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S \ (W0 T Tw n gc).S) (h : (places k).split v) :
    ∃ A : ℂ, ∀ i (τ : ArtinGalois.PW.Mem Tw i), ∃ ρ : ℝ, C⁻¹ ≤ ρ ∧ ρ ≤ C ∧
      weightAtPlace T Tw n gc g (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi τ v = A * ρ := by
  have hw : (g.Qs v h).w = v.1 := (g.hs v h).1
  have hE := basePair_condition_of_massFormula_split S hY
  have hvS : v ∉ (W0 T Tw n gc).S := (Finset.mem_sdiff.1 hv).2
  let t : (g.Qs v h).x.G (2 * n + 1) := cpt (g.Qs v h).w (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)
  have hdiag : t.val.IsDiag := by
    intro a b hab
    have := hE.2.2.2.1 hab
    show ((ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S).val a b).2 _ = 0
    rw [this]; rfl
  rcases isEmpty_or_nonempty (ArtinGalois.PW.Fam Tw) with hF | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i => (hF.false i).elim⟩
  have off0 : IsSupportedOffS T Tw n gc 0 := fun p hp => by simp at hp
  obtain ⟨D₀, -, hψall⟩ := hE.2.2.2.2.2.2 i₀ 0 off0
  have hψ : ∀ a b : Fin (2 * n + 1), b.val = a.val + 1 →
      (∀ y : (g.Qs v h).x.K, ‖y‖ ≤ 1 → (g.Qs v h).D.ψ (t.val a a * (t.val b b)⁻¹ * y) = 1) ∧
      ∃ y : (g.Qs v h).x.K, ‖y‖ ≤ (g.Qs v h).x.q ∧ (g.Qs v h).D.ψ (t.val a a * (t.val b b)⁻¹ * y) ≠ 1 := by
    intro a b hab
    have hcl := hψall v hvS v.1 (by simp) a b hab
    rw [← hw] at hcl
    have hD : ∀ z, (g.Qs v h).D.ψ z = (g.Z (2 * n + 1)).ψl (g.Qs v h).w z := by
      intro z
      rw [(g.hs v h).2.2.2 z]
      show _ = (g.Z (2 * n + 1)).ψ _
      rw [g.hψ.1]
      rfl
    simp only [hD]
    refine ⟨hcl.1, ?_⟩
    obtain ⟨y, hy1, hy2⟩ := hcl.2
    exact ⟨y, hy1, hy2⟩
  obtain ⟨a₀, κ', hκ, hWκ, hmain⟩ := hBvC _ _ g.G (g.Qs v h) t hdiag hψ
  refine ⟨κ'⁻¹ * a₀, fun i τ => ?_⟩
  obtain ⟨c, hc0, hshell, hone⟩ : ∃ c : ℂ, c ≠ 0 ∧
      (∀ s, ((g.Qs v h).x.q : ℝ) ^ (-((2 * n + 1 : ℕ) : ℤ)) < ‖s.det‖ → ‖s.det‖ ≤ 1 →
        (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs v h s = c * splitCentreMaximalCompactIndicator (g.Qs v h) t s) ∧
      (g.Qs v h).SplitWhittakerOfTestFunction ((ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs v h) 1 1 = 1 := by
    have hStd : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S) i 0 (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0) := by
      have hex : ∃ D, ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S) i 0 D :=
        ⟨_, (hE.2.2.2.2.2.2 i 0 off0).choose_spec.1⟩
      unfold ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW
      rw [dif_pos hex]
      exact hex.choose_spec
    obtain ⟨f, -, hf1, hPure, -, hpin⟩ := hStd
    have hfv : f v = 1 := hf1 v (fun p hp => by simp at hp)
    obtain ⟨c, hc0, -, hcs⟩ := hpin v hvS (fun p hp => by simp at hp)
    refine ⟨c, hc0, ?_, ?_⟩
    · intro s hs1 hs2
      have hq := q_gt (g.Qs v h)
      have hdet0 : s.det ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hs1
        exact absurd hs1 (not_lt.2 (zpow_pos (by linarith) _).le)
      let y : (g.Qs v h).x.G (2 * n + 1) := Matrix.GeneralLinearGroup.mkOfDetNeZero s hdet0
      have hSurj' : ∀ y : GL (Fin (2 * n + 1)) ((g.Qs v h).w.adicCompletion k),
          ∃ s, g.InAdelicSymmetricSpace s ∧ cpt (g.Qs v h).w s = y := by
        rw [hw]; exact hSurj k g (2 * n + 1) v h
      obtain ⟨sa, hInS, hsa⟩ := hSurj' (t⁻¹ * y * t)
      have hb : g.bar (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)⁻¹ = (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)⁻¹ := by
        unfold GlobalChoices.bar; rw [map_inv]; congr 1; exact hE.2.1
      have hx : cpt (g.Qs v h).w (g.act sa (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)⁻¹) = y := by
        unfold GlobalChoices.act
        rw [hb, inv_inv, map_mul, map_mul, map_inv, hsa]
        show t * (t⁻¹ * y * t) * t⁻¹ = y
        group
      have hcs' := hcs sa hInS
      simp only [dif_pos h] at hcs'
      rw [hx] at hcs'
      rw [← hw] at hcs'
      obtain ⟨hK, hsupp⟩ := hcs'
      have hys : y.val = s := rfl
      rw [hys] at hK hsupp
      have hMv : (t⁻¹ * y * t).val = (t⁻¹).val * s * t.val := by
        rw [Units.val_mul, Units.val_mul, hys]
      have htt : (t⁻¹).val.det * t.val.det = 1 := by
        rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
      have hdetM : ((t⁻¹).val * s * t.val).det = s.det := by
        rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, htt, one_mul]
      unfold ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity.splitCentreMaximalCompactIndicator
      split_ifs with hu
      · rw [mul_one]
        apply hK
        rw [hsa, mem_glIntegers_iff_norm_det_eq_one, hMv]
        obtain ⟨z₀, hz1, hz2⟩ := hu
        have hz0 : (z₀ : (g.Qs v h).x.K) ≠ 0 := z₀.ne_zero
        rw [Matrix.det_smul, norm_mul, norm_pow, hdetM, Fintype.card_fin, norm_inv] at hz2
        have hds : ‖s.det‖ = ‖(z₀ : (g.Qs v h).x.K)‖ ^ (2 * n + 1) := by
          have e : ‖s.det‖ = ‖(z₀ : (g.Qs v h).x.K)‖ ^ (2 * n + 1) *
              (‖(z₀ : (g.Qs v h).x.K)‖⁻¹ ^ (2 * n + 1) * ‖s.det‖) := by
            rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz0), one_pow, one_mul]
          rw [e, hz2, mul_one]
        have hz1' : ‖(z₀ : (g.Qs v h).x.K)‖ = 1 :=
          norm_one_of_shell (N := 2 * n + 1) (Nat.succ_pos _) _ hz0 (by rw [← hds]; exact hs1) (by rw [← hds]; exact hs2)
        refine ⟨fun i j => ?_, by rw [hdetM, hds, hz1', one_pow]⟩
        have := hz1 i j
        rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, hz1', inv_one, one_mul] at this
        exact this
      · rw [mul_zero]
        by_contra hne
        obtain ⟨z, -, hz1, -⟩ := hsupp hne
        rw [map_mul, hsa, mem_glIntegers_iff_norm_det_eq_one] at hz1
        let zw : (g.Qs v h).x.K := (z.val).2 (g.Qs v h).w
        have hcd : (cpt (g.Qs v h).w (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z : RamanujanSelberg.G k (2 * n + 1))).val = Matrix.diagonal (fun _ => zw) := by
          ext i j
          by_cases hij : i = j
          · subst hij
            have hi : (i : ℕ) ≤ 2 * n := Nat.lt_succ_iff.1 i.2
            simp [ArtinGalois.AutomorphicAnalyticInputs.cpt, RamanujanSelberg.blockScalarDiagonal, zw, hi]
            try rfl
          · simp [ArtinGalois.AutomorphicAnalyticInputs.cpt, RamanujanSelberg.blockScalarDiagonal, hij]
        have hprod : (cpt (g.Qs v h).w (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z : RamanujanSelberg.G k (2 * n + 1)) * (t⁻¹ * y * t)).val =
            zw • ((t⁻¹).val * s * t.val) := by
          rw [Units.val_mul, hcd, hMv, Matrix.smul_eq_diagonal_mul]
        rw [hprod] at hz1
        have hzw : zw ≠ 0 := by
          intro h0
          have hmul : (z.val * (z⁻¹).val).2 (g.Qs v h).w = 1 := by rw [Units.mul_inv]; rfl
          have e : (z.val * (z⁻¹).val).2 (g.Qs v h).w = zw * ((z⁻¹).val).2 (g.Qs v h).w := rfl
          rw [e, h0, zero_mul] at hmul
          exact zero_ne_one hmul
        apply hu
        refine ⟨(Units.mk0 zw hzw)⁻¹, ?_, ?_⟩
        · intro i j
          simpa [Units.val_inv_eq_inv_val] using hz1.1 i j
        · simpa [Units.val_inv_eq_inv_val] using hz1.2
    · obtain ⟨ω, E, -, -, -, hif⟩ := hPure.2.2.1 v h
      rw [if_neg hvS] at hif
      obtain ⟨p, -, -, hp⟩ := hif
      have := E.prob
      rw [E.mean 1 1]
      have h1 : ∀ o, E.f o * E.W₁ o 1 * E.W₂ o 1 = 1 := fun o => by
        rw [(hp o).1, hfv, (E.one o).1, (E.one o).2]; simp
      simp [h1]
  have hcκ : (g.Qs v h).SplitWhittakerOfTestFunction ((ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs v h) 1 1 = c * κ' := by
    rw [localWeight_eq_mul_of_eq_on_det_shell _ (by omega) _ _ c hshell, hWκ]
  have hc : c = κ'⁻¹ := by
    rw [hone] at hcκ
    exact eq_inv_of_mul_eq_one_left hcκ.symm
  have hSat : ∀ φ : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsFormOfMember τ φ → ∃ a, RamanujanSelberg.Sat (g.Qs v h).w φ a := by
    rintro φ ⟨hφ, hMem⟩
    have hw' : (g.Qs v h).w ∉ Tw.S := by
      rw [hw]; intro hin; apply hvS; exact Finset.mem_subtype.2 hin
    exact ⟨_, hMem.2.2.1 ⟨_, hw'⟩⟩
  have hUnr : ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ₁ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)), IsFormOfMember τ φ →
      ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁ → ∃ a : σ₁.V, a ≠ 0 ∧ ∀ x ∈ RamanujanSelberg.KO (g.Qs v h).x.v (2 * n + 1), σ₁.π x a = a := by
    rintro φ σ₁ ⟨hφ, hMem⟩ hL
    obtain ⟨a, hSa⟩ := hSat φ ⟨hφ, hMem⟩
    let Sg : Subgroup (GL (Fin (2 * n + 1)) ((g.Qs v h).w.adicCompletion k)) :=
      { carrier := {x | ∀ y, φ (y * RamanujanSelberg.finitePlaceEmbedding (g.Qs v h).w x) = φ y}
        one_mem' := fun y => by simp
        mul_mem' := fun {a b} ha hb y => by rw [map_mul, ← mul_assoc, hb, ha]
        inv_mem' := fun {a} ha y => by
          have := ha (y * RamanujanSelberg.finitePlaceEmbedding (g.Qs v h).w a⁻¹)
          rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
          exact this.symm }
    have hKS : RamanujanSelberg.KO (g.Qs v h).w (2 * n + 1) ≤ Sg := fun x hx y => hSa.2.1 x hx y
    have hKo : IsOpen (RamanujanSelberg.KO (g.Qs v h).w (2 * n + 1) : Set (GL (Fin (2 * n + 1)) ((g.Qs v h).w.adicCompletion k))) := by
      exact ArtinGaloisProofs.FixedVectorsInvariantFunctionals.isOpen_integralMaximalCompact (x := LocalCorrespondence.lf (g.Qs v h).w) (n := 2 * n + 1)
    have hopen : IsOpen {x | ∀ y, φ (y * RamanujanSelberg.finitePlaceEmbedding (g.Qs v h).w x) = φ y} := Subgroup.isOpen_mono hKS hKo
    have hmem : φ ∈ ArtinGalois.Aut.SatakeSpan φ := Submodule.subset_span ⟨hL.1, hφ, Filter.Eventually.of_forall fun _ _ h => h⟩
    obtain ⟨a', ha', hfix⟩ := hSpan (↥k) ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ (g.Qs v h).w σ₁
      (RamanujanSelberg.KO (g.Qs v h).w (2 * n + 1)) (fun _ => 1) φ hL hmem hφ.ne hopen
      (fun x hx y => by simp [hSa.2.1 x hx y])
    exact ⟨a', ha', fun x hx => by simpa using hfix x hx⟩
  obtain ⟨φ₀, σ₀, hM₀, hL₀⟩ := hLoc k Tw n i τ (g.Qs v h).w hN
  obtain ⟨⟨σ₂₀, hd₀⟩, hall₀⟩ := hmain c _ hc0 hshell φ₀ σ₀ (hUnr φ₀ σ₀ hM₀ hL₀) hL₀
  obtain ⟨ρ₀, -, -, hB₀, -⟩ := hall₀ σ₂₀ hd₀
  have hex : ∃ b : ℂ, ∃ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)), IsFormOfMember τ φ ∧
      ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁ ∧ σ₁.IsDual σ₂ ∧ (g.Qs v h).Bv ((ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs v h) σ₁ σ₂ b :=
    ⟨_, φ₀, σ₀, σ₂₀, hM₀, hL₀, hd₀, hB₀⟩
  unfold weightAtPlace
  rw [dif_pos h]
  unfold wtS
  rw [dif_pos hex]
  obtain ⟨φ', σ₁', σ₂', hM', hL', hd', hB'⟩ := hex.choose_spec
  obtain ⟨-, hall⟩ := hmain c _ hc0 hshell φ' σ₁' (hUnr φ' σ₁' hM' hL') hL'
  obtain ⟨ρ, h1, h2, -, huniq⟩ := hall σ₂' hd'
  refine ⟨ρ, h1, h2, ?_⟩
  rw [huniq _ hB', hc]

theorem main : ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightUnramifiedDensity.SplitWeightOfUnramifiedDistribution := by
  intro hSurj hBv hLoc hA4 hL1 hPl hEll hSp hWSU hWSp hHyps
  intro k _ _ k' L K _ _ hS T gc hB g n O hn
  refine ⟨0, fun κ _ Tw hN S hY => ?_⟩
  obtain ⟨C, hC, hBvC⟩ := hBv (2 * n)
  have hk : ∀ v, ∃ A : ℂ, v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S \ (W0 T Tw n gc).S → (places k).split v →
      ∀ i (τ : ArtinGalois.PW.Mem Tw i), ∃ ρ : ℝ, C⁻¹ ≤ ρ ∧ ρ ≤ C ∧
        weightAtPlace T Tw n gc g (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi τ v = A * ρ := by
    intro v
    by_cases hv : v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S \ (W0 T Tw n gc).S
    · by_cases h : (places k).split v
      · obtain ⟨A, hA⟩ := key_v hSurj hLoc hHyps.2.2.2.2.2.2.1 hN S hY C hBvC v hv h
        exact ⟨A, fun _ _ => hA⟩
      · exact ⟨0, fun _ h' => absurd h' h⟩
    · exact ⟨0, fun h' => absurd h' hv⟩
  choose a ha using hk
  exact ⟨a, C, hC, fun i τ v hv h => ha v hv h i τ⟩
end
end ArtinGaloisProofs.SplitShellWeight
