import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.ExponentialChart
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamDifferential.FiniteInfiniteCommute
import Gln.ArtinConjecture.GaloisFields.LieTheory.ChevalleyEilenberg.MinorExpansion
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical Matrix
namespace ArtinGaloisProofs.ChevalleyEilenbergMinorExpansion
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

theorem realToLie_of_mem_cmType (Y : RealLieAlgebraCoordinates D j) (ι : D.K →+* ℂ) (h : Phi D j ι) : rl D j Y ι = Matrix.of (Y ⟨ι, h⟩) := by
  unfold rl; rw [dif_pos h]

theorem rl_cj_eq_neg_conjTranspose (Y : RealLieAlgebraCoordinates D j) (ι : D.K →+* ℂ) (h : Phi D j ι) :
    rl D j Y (cj D ι) = -(Matrix.of (Y ⟨ι, h⟩))ᴴ := by
  have h1 : ¬ Phi D j (cj D ι) := (ArtinGaloisProofs.drd.phi_xor D j ι).1 h
  have h2 : Phi D j (cj D (cj D ι)) := by rw [ArtinGaloisProofs.drd.conjEmbedding_conj_self]; exact h
  have e : (⟨cj D (cj D ι), h2⟩ : EmbeddingsInPhi D j) = ⟨ι, h⟩ := Subtype.ext (ArtinGaloisProofs.drd.conjEmbedding_conj_self D ι)
  unfold rl; rw [dif_neg h1, dif_pos h2, e]

theorem cmType_conj_of_not {ι : D.K →+* ℂ} (h : ¬ Phi D j ι) : Phi D j (cj D ι) := by
  have := ArtinGaloisProofs.drd.phi_xor D j (cj D ι); rw [ArtinGaloisProofs.drd.conjEmbedding_conj_self] at this; exact this.2 h

theorem realToLie_conj (Y : RealLieAlgebraCoordinates D j) (ι : D.K →+* ℂ) : rl D j Y (cj D ι) = -(rl D j Y ι)ᴴ := by
  by_cases h : Phi D j ι
  · rw [rl_cj_eq_neg_conjTranspose D j Y ι h, realToLie_of_mem_cmType D j Y ι h]
  · have h' := cmType_conj_of_not D j h
    have e : rl D j Y ι = -(Matrix.of (Y ⟨cj D ι, h'⟩))ᴴ := by
      have := rl_cj_eq_neg_conjTranspose D j Y (cj D ι) h'; rwa [ArtinGaloisProofs.drd.conjEmbedding_conj_self] at this
    rw [realToLie_of_mem_cmType D j Y (cj D ι) h', e, Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, neg_neg]

theorem tr_herm {N : ℕ} {A H : Matrix (Fin N) (Fin N) ℂ} (hA : Aᴴ = A) (hH : Hᴴ = H) :
    (A * H).trace = ((UnitaryBaseChange.Sy.ip A H : ℝ) : ℂ) := by
  have hc : star (A * H).trace = (A * H).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA, hH, Matrix.trace_mul_comm]
  apply Complex.ext
  · simp [UnitaryBaseChange.Sy.ip, hA]
  · have := congrArg Complex.im hc
    simp only [Complex.star_def, Complex.conj_im] at this
    simp only [Complex.ofReal_im]
    linarith

theorem rc {N : ℕ} (r : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) : (r : ℂ) • A = r • A := by
  ext a b; simp [Complex.real_smul]

theorem exp_herm {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} (hH : Hᴴ = H) :
    ∑ i, (UnitaryBaseChange.Sy.HermitianBasisMatrix₂ i * H).trace • UnitaryBaseChange.Sy.HermitianBasisMatrix₂ i = H := by
  conv_rhs => rw [← UnitaryBaseChange.Sy.sum_ip_smul_Yv_of_hermitian hH]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tr_herm (UnitaryBaseChange.Sy.hermitian_conjTranspose_Yv i) hH, rc]

theorem tr_exp {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    ∑ i, (UnitaryBaseChange.Sy.HermitianBasisMatrix₂ i * M).trace • UnitaryBaseChange.Sy.HermitianBasisMatrix₂ i = M := by
  obtain ⟨H1, h1, H2, h2, hM⟩ : ∃ H1 : Matrix (Fin N) (Fin N) ℂ, H1ᴴ = H1 ∧
      ∃ H2 : Matrix (Fin N) (Fin N) ℂ, H2ᴴ = H2 ∧ M = H1 + Complex.I • H2 := by
    refine ⟨(1 / 2 : ℂ) • (M + Mᴴ), ?_, (-(Complex.I / 2)) • (M - Mᴴ), ?_, ?_⟩
    · ext a b; simp [Matrix.conjTranspose_apply]; ring
    · ext a b; simp [Matrix.conjTranspose_apply]; ring
    · ext a b; simp; ring_nf; rw [Complex.I_sq]; ring
  subst hM
  have key : ∀ i, (UnitaryBaseChange.Sy.HermitianBasisMatrix₂ i * (H1 + Complex.I • H2)).trace • UnitaryBaseChange.Sy.HermitianBasisMatrix₂ i =
      (UnitaryBaseChange.Sy.HermitianBasisMatrix₂ i * H1).trace • UnitaryBaseChange.Sy.HermitianBasisMatrix₂ i + Complex.I • ((UnitaryBaseChange.Sy.HermitianBasisMatrix₂ i * H2).trace • UnitaryBaseChange.Sy.HermitianBasisMatrix₂ i) := by
    intro i
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, add_smul, smul_eq_mul, mul_smul]
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib, ← Finset.smul_sum, exp_herm h1, exp_herm h2]

section ord
variable [LinearOrder (xPT D j)]

theorem xYc_of (p : xIx D j) (a : xPT D j) :
    Matrix.of (chartBasisCoord D j p a) = if (ofLex p).1 = a then UnitaryBaseChange.Sy.HermitianBasisMatrix₂ (ofLex p).2 else 0 := by
  ext r s
  simp only [chartBasisCoord, Matrix.of_apply, chartSymmetricPair, UnitaryBaseChange.symP, UnitaryBaseChange.Sym.pi, UnitaryBaseChange.SP.symPi, UnitaryBaseChange.SP.ProductNoncompactBasis, UnitaryBaseChange.SP.sg, UnitaryBaseChange.complexGLSymmetricSpace, Pi.single_apply]
  by_cases h : (ofLex p).1 = a
  · subst h; simp
  · have h' : a ≠ (ofLex p).1 := fun e => h e.symm
    simp [h', h]

theorem xE_apply_eq_ite_Yv (p : xIx D j) (a : xPT D j) :
    xE D j p a.e = if (ofLex p).1 = a then UnitaryBaseChange.Sy.HermitianBasisMatrix₂ (ofLex p).2 else 0 := by
  unfold xE
  rw [realToLie_of_mem_cmType D j _ a.e (show EmbeddingsInPhi D j from a).2]
  exact xYc_of D j p a

theorem herm_pos (p : xIx D j) (ι : D.K →+* ℂ) (h : Phi D j ι) : (xE D j p ι)ᴴ = xE D j p ι := by
  have := xE_apply_eq_ite_Yv D j p (show xPT D j from (⟨ι, h⟩ : EmbeddingsInPhi D j))
  change xE D j p ι = _ at this
  rw [this]
  split_ifs
  · exact UnitaryBaseChange.Sy.hermitian_conjTranspose_Yv _
  · simp

theorem hermitian_xE_conjTranspose (p : xIx D j) (ι : D.K →+* ℂ) : (xE D j p ι)ᴴ = xE D j p ι := by
  by_cases h : Phi D j ι
  · exact herm_pos D j p ι h
  · have h' := cmType_conj_of_not D j h
    have e : xE D j p ι = -(xE D j p (cj D ι))ᴴ := by
      have := realToLie_conj D j (chartBasisCoord D j p) (cj D ι); rw [ArtinGaloisProofs.drd.conjEmbedding_conj_self] at this; exact this
    rw [e, Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, herm_pos D j p _ h']

theorem basisVector_conj (p : xIx D j) (ι : D.K →+* ℂ) : xE D j p (cj D ι) = -xE D j p ι := by
  have := realToLie_conj D j (chartBasisCoord D j p) ι
  change xE D j p (cj D ι) = -(xE D j p ι)ᴴ at this
  rw [this, hermitian_xE_conjTranspose]

def LL : (xIx D j → ℂ) →ₗ[ℂ] ComplexLieAlgebraCoordinates D where
  toFun c := ∑ p, c p • xE D j p
  map_add' c c' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp [Finset.smul_sum, smul_smul]

theorem basisCombination_apply₂ (c : xIx D j → ℂ) (ι : D.K →+* ℂ) : LL D j c ι = ∑ p, c p • xE D j p ι := by
  simp [LL, Finset.sum_apply]

theorem LL_cj_eq_neg (c : xIx D j → ℂ) (ι : D.K →+* ℂ) : LL D j c (cj D ι) = -LL D j c ι := by
  rw [basisCombination_apply₂, basisCombination_apply₂, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [basisVector_conj, smul_neg]

theorem basisCombination_single (p : xIx D j) : LL D j (Pi.single p 1) = xE D j p := by
  show ∑ q, (Pi.single p (1 : ℂ) : xIx D j → ℂ) q • xE D j q = xE D j p
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq; simp [hq]
  · intro h; exact absurd (Finset.mem_univ p) h

theorem LL_xPr_eq_half_smul_sub_at_xPT (X : ComplexLieAlgebraCoordinates D) (a : xPT D j) :
    LL D j (fun p => chartProjectionCoord D j X p) a.e = (1 / 2 : ℂ) • (X a.e - X (cj D a.e)) := by
  rw [basisCombination_apply₂]
  simp_rw [xE_apply_eq_ite_Yv]
  rw [← Equiv.sum_comp toLex, Fintype.sum_sigma, Finset.sum_eq_single a]
  · simp only [ofLex_toLex, if_true]
    conv_rhs => rw [← tr_exp ((1 / 2 : ℂ) • (X a.e - X (cj D a.e)))]
    rfl
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ a) h

theorem LL_xPr_eq_half_smul_sub (X : ComplexLieAlgebraCoordinates D) (ι : D.K →+* ℂ) :
    LL D j (fun p => chartProjectionCoord D j X p) ι = (1 / 2 : ℂ) • (X ι - X (cj D ι)) := by
  by_cases h : Phi D j ι
  · exact LL_xPr_eq_half_smul_sub_at_xPT D j X (show xPT D j from (⟨ι, h⟩ : EmbeddingsInPhi D j))
  · have h' := cmType_conj_of_not D j h
    have hp := LL_xPr_eq_half_smul_sub_at_xPT D j X (show xPT D j from (⟨cj D ι, h'⟩ : EmbeddingsInPhi D j))
    change LL D j (fun p => chartProjectionCoord D j X p) (cj D ι) = (1 / 2 : ℂ) • (X (cj D ι) - X (cj D (cj D ι))) at hp
    have e := LL_cj_eq_neg D j (fun p => chartProjectionCoord D j X p) (cj D ι)
    rw [ArtinGaloisProofs.drd.conjEmbedding_conj_self] at e hp
    rw [e, hp, ← smul_neg, neg_sub]

theorem decomp (X : ComplexLieAlgebraCoordinates D) :
    X = (fun ι => (1 / 2 : ℂ) • (X ι + X (cj D ι))) + LL D j (fun p => chartProjectionCoord D j X p) := by
  funext ι
  rw [Pi.add_apply, LL_xPr_eq_half_smul_sub]
  module

theorem expandK {W : Type} [AddCommGroup W] [Module ℂ W] {k : ℕ} (ω : ComplexLieAlgebraCoordinates D [⋀^Fin k]→ₗ[ℂ] W)
    (hω : ∀ X : Fin k → ComplexLieAlgebraCoordinates D, (∃ m, ∀ ι, X m (cj D ι) = X m ι) → ω X = 0) (X : Fin k → ComplexLieAlgebraCoordinates D) :
    ω X = ∑ P : {P : Finset (xIx D j) // P.card = k},
      xDet D j P.1 P.2 X • ω (fun m => xE D j (P.1.orderEmbOfFin P.2 m)) := by
  have h1 : ω X = ω (fun m => LL D j (fun p => chartProjectionCoord D j (X m) p)) := by
    let a : Fin k → ComplexLieAlgebraCoordinates D := fun m => (fun ι => (1 / 2 : ℂ) • (X m ι + X m (cj D ι)))
    let b : Fin k → ComplexLieAlgebraCoordinates D := fun m => LL D j (fun p => chartProjectionCoord D j (X m) p)
    have hX : X = a + b := funext fun m => decomp D j (X m)
    have hs : ω (a + b) = ∑ s : Finset (Fin k), ω (s.piecewise a b) := ω.toMultilinearMap.map_add_univ a b
    rw [congrArg ω hX, hs, Finset.sum_eq_single ∅]
    · rw [Finset.piecewise_empty]
    · intro s _ hs0
      obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 hs0
      apply hω
      refine ⟨m, fun ι => ?_⟩
      rw [Finset.piecewise_eq_of_mem _ _ _ hm]
      simp only [a]
      rw [ArtinGaloisProofs.drd.conjEmbedding_conj_self, add_comm]
    · intro h; exact absurd (Finset.mem_univ ∅) h
  rw [h1]
  have h2 := expand (ω.compLinearMap (LL D j)) (fun m p => chartProjectionCoord D j (X m) p)
  simp only [AlternatingMap.compLinearMap_apply] at h2
  rw [h2]
  refine Finset.sum_congr rfl fun P _ => ?_
  congr 1
  congr 1
  funext m
  convert basisCombination_single D j _

end ord

end ArtinGaloisProofs.ChevalleyEilenbergMinorExpansion
