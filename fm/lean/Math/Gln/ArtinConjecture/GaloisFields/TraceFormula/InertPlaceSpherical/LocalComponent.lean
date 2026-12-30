import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertPlaceSpherical.LocalEmbedding
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InertOutsideComparison
open DworkFamily.St ArtinGalois.PW ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {k : Fld} [NumberField k] [IsCMField k]

section loc
variable (w : RamanujanSelberg.Pl k)

theorem norm_le_one_iff' (x : w.adicCompletion k) : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 :=
  Valued.toNormedField.norm_le_one_iff

theorem int_sub {x y : w.adicCompletion k} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 := by
  rw [norm_le_one_iff'] at *
  exact (Valuation.map_sub _ x y).trans (max_le hx hy)

theorem norm_q_le : ‖((Ideal.absNorm w.asIdeal : ℕ) : w.adicCompletion k)‖ ≤ ((Ideal.absNorm w.asIdeal : ℕ) : ℝ)⁻¹ := by
  have hmem : ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 k) ∈ w.asIdeal := Ideal.absNorm_mem _
  have hv : Valued.v ((Ideal.absNorm w.asIdeal : ℕ) : w.adicCompletion k) ≤ WithZero.exp (-((1 : ℕ) : ℤ)) := by
    have h1 := (w.intValuation_le_pow_iff_mem ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 k) 1).mpr (by simpa using hmem)
    have h2 : Valued.v ((Ideal.absNorm w.asIdeal : ℕ) : w.adicCompletion k) =
        w.intValuation ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 k) := by
      rw [← HeightOneSpectrum.valuation_of_algebraMap (K := k)]
      rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation]
      simp
    rw [h2]; exact h1
  rw [FinitePlace.norm_def]
  have hm := (WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)).monotone hv
  have : (WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero w) (WithZero.exp (-((1 : ℕ) : ℤ))) : ℝ) =
      ((Ideal.absNorm w.asIdeal : ℕ) : ℝ)⁻¹ := by
    rw [WithZeroMulInt.toNNReal_neg_apply _ (WithZero.exp_ne_zero)]
    have h4 : ∀ (h : WithZero.exp (-((1 : ℕ) : ℤ)) ≠ 0), Multiplicative.toAdd (WithZero.unzero h) = -1 := fun h => by
      have := WithZero.coe_unzero h
      have h5 : WithZero.unzero h = Multiplicative.ofAdd (-1 : ℤ) :=
        WithZero.coe_injective (this.trans (by simp [WithZero.exp]))
      rw [h5]; rfl
    rw [h4]; simp
  exact (NNReal.coe_le_coe.mpr hm).trans this.le

theorem norm_entry_le_one_and_norm_det_of_mem_KO {N : ℕ} {x : GL (Fin N) (w.adicCompletion k)} (hx : x ∈ RamanujanSelberg.KO w N) :
    (∀ i j, ‖x.val i j‖ ≤ 1) ∧ ‖x.val.det‖ = 1 := by
  obtain ⟨M, rfl⟩ := hx
  refine ⟨fun i j => (norm_le_one_iff' w _).mpr
    ((HeightOneSpectrum.mem_adicCompletionIntegers ..).mp (M.val i j).2), ?_⟩
  have key : ∀ u : (w.adicCompletionIntegers k)ˣ, ‖((u : w.adicCompletionIntegers k) : w.adicCompletion k)‖ = 1 := by
    intro u
    have h1 : ‖((u : w.adicCompletionIntegers k) : w.adicCompletion k)‖ ≤ 1 := (norm_le_one_iff' w _).mpr
      ((HeightOneSpectrum.mem_adicCompletionIntegers ..).mp (u : w.adicCompletionIntegers k).2)
    have h2 : ‖(((u⁻¹ : (w.adicCompletionIntegers k)ˣ) : w.adicCompletionIntegers k) : w.adicCompletion k)‖ ≤ 1 :=
      (norm_le_one_iff' w _).mpr ((HeightOneSpectrum.mem_adicCompletionIntegers ..).mp
        ((u⁻¹ : (w.adicCompletionIntegers k)ˣ) : w.adicCompletionIntegers k).2)
    have h4 : ((u : w.adicCompletionIntegers k) : w.adicCompletion k) *
        (((u⁻¹ : (w.adicCompletionIntegers k)ˣ) : w.adicCompletionIntegers k) : w.adicCompletion k) = 1 := by
      have := congrArg (fun z : w.adicCompletionIntegers k => (z : w.adicCompletion k)) u.mul_inv
      exact this
    have h3 := congrArg norm h4
    rw [norm_mul, norm_one] at h3
    nlinarith [norm_nonneg ((u : w.adicCompletionIntegers k) : w.adicCompletion k),
      norm_nonneg (((u⁻¹ : (w.adicCompletionIntegers k)ˣ) : w.adicCompletionIntegers k) : w.adicCompletion k)]
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mp M.isUnit
  have hd : (Matrix.GeneralLinearGroup.map (w.adicCompletionIntegers k).subtype M).val.det =
      (((M.val.det : w.adicCompletionIntegers k)) : w.adicCompletion k) := by
    show ((w.adicCompletionIntegers k).subtype.mapMatrix M.val).det = _
    rw [← RingHom.map_det]; rfl
  rw [hd, ← hu]; exact key u

theorem exists_mem_KO_of_norm_le_one_of_norm_det_eq_one {N : ℕ} (S : Matrix (Fin N) (Fin N) (w.adicCompletion k)) (h1 : ∀ i j, ‖S i j‖ ≤ 1)
    (h2 : ‖S.det‖ = 1) : ∃ x : GL (Fin N) (w.adicCompletion k), x ∈ RamanujanSelberg.KO w N ∧ x.val = S := by
  let M0 : Matrix (Fin N) (Fin N) (w.adicCompletionIntegers k) := fun i j =>
    ⟨S i j, (HeightOneSpectrum.mem_adicCompletionIntegers ..).mpr ((norm_le_one_iff' w _).mp (h1 i j))⟩
  have hM : (w.adicCompletionIntegers k).subtype.mapMatrix M0 = S := by ext i j; rfl
  have hdet : ((M0.det : w.adicCompletionIntegers k) : w.adicCompletion k) = S.det := by
    rw [← hM, ← RingHom.map_det]; rfl
  have hne : S.det ≠ 0 := by intro h; rw [h, norm_zero] at h2; exact zero_ne_one h2
  have hinvmem : (S.det)⁻¹ ∈ w.adicCompletionIntegers k :=
    (HeightOneSpectrum.mem_adicCompletionIntegers ..).mpr ((norm_le_one_iff' w _).mp (by rw [norm_inv, h2, inv_one]))
  have hmul : M0.det * (⟨_, hinvmem⟩ : w.adicCompletionIntegers k) = 1 := Subtype.ext (by
    show ((M0.det : w.adicCompletionIntegers k) : w.adicCompletion k) * S.det⁻¹ = 1
    rw [hdet, mul_inv_cancel₀ hne])
  have hu : IsUnit M0.det := ⟨⟨_, _, hmul, (mul_comm _ _).trans hmul⟩, rfl⟩
  have hU := (Matrix.isUnit_iff_isUnit_det M0).mpr hu
  refine ⟨Matrix.GeneralLinearGroup.map (w.adicCompletionIntegers k).subtype hU.unit, ⟨hU.unit, rfl⟩, ?_⟩
  show (w.adicCompletionIntegers k).subtype.mapMatrix (hU.unit : Matrix (Fin N) (Fin N) _) = S
  rw [IsUnit.unit_spec]; exact hM

end loc

section ql
variable {G : Glob (maximalRealSubfield k) k} (Q : QL G)

theorem congO_of_mem_KO_inert {N : ℕ} {x : GL (Fin N) (Q.w.adicCompletion k)} (hx : x ∈ RamanujanSelberg.KO Q.w N) :
    ArtinGalois.AutomorphicHeckeAnalysis.Sx.IsPrincipalCongruent (x := Q.x) x.val 0 := by
  obtain ⟨h1, h2⟩ := norm_entry_le_one_and_norm_det_of_mem_KO Q.w hx
  refine ⟨h1, h2, fun i j => ?_⟩
  have : ‖(x.val - 1) i j‖ ≤ 1 := by
    rw [Matrix.sub_apply]
    refine int_sub _ (h1 i j) ?_
    rw [Matrix.one_apply]; split_ifs <;> simp
  simpa using this

theorem barMatrix_one {N : ℕ} : Q.entrywiseConjugate (1 : Matrix (Fin N) (Fin N) Q.x.K) = 1 := by
  unfold QL.entrywiseConjugate; simp

theorem barMatrix_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) Q.x.K) : Q.entrywiseConjugate (A * B) = Q.entrywiseConjugate A * Q.entrywiseConjugate B := by
  unfold QL.entrywiseConjugate; exact Matrix.map_mul (f := (Q.σ : Q.x.K →+* Q.x.K))

theorem act_one' {N : ℕ} (S : Matrix (Fin N) (Fin N) Q.x.K) : Q.act S 1 = S := by
  unfold QL.act; rw [barMatrix_one, inv_one, one_mul, mul_one]

theorem act_act {N : ℕ} (S : Matrix (Fin N) (Fin N) Q.x.K) (X Y : GL (Fin N) Q.x.K) :
    Q.act (Q.act S X.val) Y.val = Q.act S (X * Y).val := by
  unfold QL.act
  rw [Units.val_mul, Matrix.mul_inv_rev, barMatrix_mul]
  simp only [mul_assoc]
end ql

section glob
variable (g : GlobalChoices k) (Q : QL g.G) (hinv : ∀ x, g.c (g.c x) = x)
    (hn : ∀ (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k), ‖(g.c x).2 w‖ = ‖x.2 (conjOf w)‖)
    (hi : ∀ x : RamanujanSelberg.Ad k, x.1 = 0 → (g.c x).1 = 0) (hw : conjOf Q.w = Q.w)
include hinv hn hi hw

theorem cpt_bar {N : ℕ} (x : RamanujanSelberg.G k N) : (cpt Q.w (g.bar x)).val = Q.entrywiseConjugate (cpt Q.w x).val := by
  exact Matrix.ext fun i j => c_snd g Q hinv hn hi hw (x.val i j)

theorem cpt_act {N : ℕ} (s x : RamanujanSelberg.G k N) :
    (cpt Q.w (g.act s x)).val = Q.act (cpt Q.w s).val (cpt Q.w x).val := by
  unfold GlobalChoices.act QL.act
  rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, cpt_bar g Q hinv hn hi hw]

theorem inS_localComponent {N : ℕ} (s : RamanujanSelberg.G k N) (hs : g.InAdelicSymmetricSpace s) : Q.InLocalSymmetricSpace (cpt Q.w s).val := by
  have := congrArg (fun x => (cpt Q.w x).val) hs
  simp only [map_mul, Units.val_mul, map_one, Units.val_one] at this
  rw [cpt_bar g Q hinv hn hi hw] at this
  exact this
end glob
end ArtinGaloisProofs.InertOutsideComparison
