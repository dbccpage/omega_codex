import Gln.ArtinConjecture.GaloisFields.LinearAlgebra.Minors.Coordinates
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GaloisChainMap.CoordinatePermutation
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Matrix.Norms.Operator
namespace ArtinGaloisProofs.linalgp
open Matrix ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison

section basis
variable {n : ℕ}
open UnitaryBaseChange.Sy

theorem trace_real {A C : Matrix (Fin n) (Fin n) ℂ} (hA : Aᴴ = A) (hC : Cᴴ = C) :
    (((A * C).trace.re : ℝ) : ℂ) = (A * C).trace := by
  refine Complex.conj_eq_iff_re.1 ?_
  show star (A * C).trace = (A * C).trace
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA, hC, Matrix.trace_mul_comm]

theorem ip_Yv_eq_trace {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : Zᴴ = Z) (i : ιP n) :
    ((ip (HermitianBasisMatrix₂ i) Z : ℝ) : ℂ) = (HermitianBasisMatrix₂ i * Z).trace := by
  rw [ip_eq_re_trace_of_hermitian (hermitian_conjTranspose_Yv i)]
  exact trace_real (hermitian_conjTranspose_Yv i) hZ

theorem trace_hermitianBasis_mul (i l : ιP n) : (HermitianBasisMatrix₂ i * HermitianBasisMatrix₂ l).trace = if i = l then (1 : ℂ) else 0 := by
  rw [← ip_Yv_eq_trace (hermitian_conjTranspose_Yv l) i, ip_Yv_Yv_orthonormal]
  split_ifs <;> simp

theorem expand (M : Matrix (Fin n) (Fin n) ℂ) : ∑ i : ιP n, (HermitianBasisMatrix₂ i * M).trace • HermitianBasisMatrix₂ i = M := by
  have key : ∀ H : Matrix (Fin n) (Fin n) ℂ, Hᴴ = H → ∑ i : ιP n, (HermitianBasisMatrix₂ i * H).trace • HermitianBasisMatrix₂ i = H := by
    intro H hH
    conv_rhs => rw [← sum_ip_smul_Yv_of_hermitian hH]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ip_Yv_eq_trace hH i, Complex.coe_smul]
  set H1 : Matrix (Fin n) (Fin n) ℂ := (1 / 2 : ℂ) • (M + Mᴴ) with h1
  set H2 : Matrix (Fin n) (Fin n) ℂ := (1 / 2 : ℂ) • (Complex.I • (Mᴴ - M)) with h2
  have e : M = H1 + Complex.I • H2 := by
    ext a b
    simp [h1, h2]
    linear_combination -(1 / 2 * ((starRingEnd ℂ) (M b a) - M a b)) * Complex.I_mul_I
  have t1 : H1ᴴ = H1 := by
    ext a b; simp [h1, Matrix.conjTranspose_apply]; ring
  have t2 : H2ᴴ = H2 := by
    ext a b; simp [h2, Matrix.conjTranspose_apply]; ring
  conv_rhs => rw [e, ← key H1 t1, ← key H2 t2, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [e]
  simp [mul_add, Matrix.trace_add, add_smul, smul_smul]

theorem adp_eq_trace {u : GL (Fin n) ℂ} (hu : (u : Matrix (Fin n) (Fin n) ℂ)ᴴ * (u : Matrix (Fin n) (Fin n) ℂ) = 1)
    (i l : ιP n) : ((adp u i l : ℝ) : ℂ) = (HermitianBasisMatrix₂ i * ((u : Matrix (Fin n) (Fin n) ℂ) * HermitianBasisMatrix₂ l *
      ((u⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))).trace := by
  have hi : ((u⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = (u : Matrix (Fin n) (Fin n) ℂ)ᴴ :=
    calc _ = ((u : Matrix (Fin n) (Fin n) ℂ)ᴴ * (u : Matrix (Fin n) (Fin n) ℂ)) *
          ((u⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by rw [hu, one_mul]
      _ = _ := by rw [mul_assoc, Units.mul_inv, mul_one]
  have h := ip_Yv_eq_trace (Z := (u : Matrix (Fin n) (Fin n) ℂ) * HermitianBasisMatrix₂ l *
    ((u⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) (by
      simp [hi, Matrix.conjTranspose_mul, Matrix.mul_assoc, hermitian_conjTranspose_Yv]) i
  rw [← h]
  simp [adp, Matrix.coe_units_inv]

theorem trace_conj {u : GL (Fin n) ℂ} (hu : (u : Matrix (Fin n) (Fin n) ℂ)ᴴ * (u : Matrix (Fin n) (Fin n) ℂ) = 1)
    (M : Matrix (Fin n) (Fin n) ℂ) (i : ιP n) :
    (HermitianBasisMatrix₂ i * ((u : Matrix (Fin n) (Fin n) ℂ) * M * ((u⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))).trace =
      ∑ l, ((adp u i l : ℝ) : ℂ) * (HermitianBasisMatrix₂ l * M).trace := by
  conv_lhs => rw [← expand M]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, adp_eq_trace hu]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end basis

section coords
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) [LinearOrder (xPT D j)]

omit [LinearOrder (xPT D j)] in
theorem phi_e (a : xPT D j) : Phi D j a.e := (show EmbeddingsInPhi D j from a).2

def hf (X : ComplexLieAlgebraCoordinates D) (a : xPT D j) : Matrix (Fin D.N) (Fin D.N) ℂ := (1 / 2 : ℂ) • (X a.e - X (cj D a.e))

omit [LinearOrder (xPT D j)] in
theorem xPr_eq (X : ComplexLieAlgebraCoordinates D) (p : xIx D j) :
    chartProjectionCoord D j X p = (UnitaryBaseChange.Sy.HermitianBasisMatrix₂ (ofLex p).2 * hf D j X (ofLex p).1).trace := rfl

def prL : ComplexLieAlgebraCoordinates D →ₗ[ℂ] (xIx D j → ℂ) where
  toFun X p := chartProjectionCoord D j X p
  map_add' X Y := by
    funext p
    simp only [chartProjectionCoord, Pi.add_apply]
    rw [← Matrix.trace_add, ← Matrix.mul_add, ← smul_add]
    congr 3; abel
  map_smul' c X := by
    funext p
    simp only [chartProjectionCoord, Pi.smul_apply, RingHom.id_apply, ← smul_sub, Matrix.mul_smul, Matrix.trace_smul]
    rw [smul_comm]

theorem xYc_eq (p : xIx D j) (a : xPT D j) :
    Matrix.of (chartBasisCoord D j p a) = (Pi.single (ofLex p).1 (UnitaryBaseChange.Sy.HermitianBasisMatrix₂ (ofLex p).2) : xPT D j → Matrix (Fin D.N) (Fin D.N) ℂ) a := by
  exact congrFun ((UnitaryBaseChange.SP.lieSingle_val (fun i : xPT D j => (UnitaryBaseChange.complexGLSymmetricSpace D.N).toLG) _ _).trans rfl) a

theorem xE_apply_eq_single (p : xIx D j) (a : xPT D j) :
    xE D j p a.e = (Pi.single (ofLex p).1 (UnitaryBaseChange.Sy.HermitianBasisMatrix₂ (ofLex p).2) : xPT D j → Matrix (Fin D.N) (Fin D.N) ℂ) a := by
  rw [← xYc_eq D j p a, xE, ArtinGaloisProofs.GaloisConjugateCochains.realToLie_eq_of_cmType D j _ _ (phi_e D j a)]
  rfl

theorem oddBasis_conj_eq_neg (p : xIx D j) (a : xPT D j) : xE D j p (cj D a.e) = -(xE D j p a.e) := by
  rw [show xE D j p (cj D a.e) = -(xE D j p a.e)ᴴ from ArtinGaloisProofs.GaloisConjugateCochains.realToLie_conj_eq_neg_conjTranspose D j _ _, xE_apply_eq_single]
  by_cases h : a = (ofLex p).1
  · subst h; simp [UnitaryBaseChange.Sy.hermitian_conjTranspose_Yv]
  · simp [Pi.single_eq_of_ne h]

theorem hermitianFlip_basisElement (p : xIx D j) (a : xPT D j) : hf D j (xE D j p) a = xE D j p a.e := by
  rw [hf, oddBasis_conj_eq_neg, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
  norm_num

theorem prL_xE (q : xIx D j) : prL D j (xE D j q) = bv q := by
  funext p
  show chartProjectionCoord D j (xE D j q) p = _
  obtain ⟨⟨a, i⟩, rfl⟩ := (toLex (α := Σ _ : xPT D j, UnitaryBaseChange.Sy.ιP D.N)).surjective p
  obtain ⟨⟨b, l⟩, rfl⟩ := (toLex (α := Σ _ : xPT D j, UnitaryBaseChange.Sy.ιP D.N)).surjective q
  rw [xPr_eq, hermitianFlip_basisElement, xE_apply_eq_single]
  simp only [ofLex_toLex]
  by_cases hab : a = b
  · subst hab
    rw [Pi.single_eq_same, trace_hermitianBasis_mul]
    by_cases hil : i = l
    · subst hil; simp [bv]
    · rw [if_neg hil, bv, Pi.single_eq_of_ne]
      simp [hil]
  · rw [Pi.single_eq_of_ne hab, bv, Pi.single_eq_of_ne]
    · simp
    · simp [hab]

theorem oddProjection_eq_zero_of_even (X : ComplexLieAlgebraCoordinates D) (h : ∀ ι, X (cj D ι) = X ι) : prL D j X = 0 := by
  funext p
  show chartProjectionCoord D j X p = _
  simp [chartProjectionCoord, h]

def oddBasisCombination : (xIx D j → ℂ) →ₗ[ℂ] ComplexLieAlgebraCoordinates D where
  toFun c := ∑ p, c p • xE D j p
  map_add' c d := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r c := by simp [Finset.smul_sum, smul_smul]

theorem oddBasisCombination_basisVector (q : xIx D j) : oddBasisCombination D j (bv q) = xE D j q := by
  show ∑ p, bv q p • xE D j p = _
  rw [Finset.sum_eq_single q]
  · simp [bv]
  · intro p _ hp; simp [bv, hp]
  · simp

theorem comb_e (c : xIx D j → ℂ) (a : xPT D j) :
    oddBasisCombination D j c a.e = ∑ i, c (toLex ⟨a, i⟩) • UnitaryBaseChange.Sy.HermitianBasisMatrix₂ i := by
  show (∑ p, c p • xE D j p) a.e = _
  rw [Finset.sum_apply, ← Equiv.sum_comp (toLex (α := Σ _ : xPT D j, UnitaryBaseChange.Sy.ιP D.N)), Fintype.sum_sigma]
  simp only [Pi.smul_apply, xE_apply_eq_single, ofLex_toLex]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne (Ne.symm hb)]
  · simp

theorem oddBasisCombination_conj_eq_neg (c : xIx D j → ℂ) (a : xPT D j) : oddBasisCombination D j c (cj D a.e) = -(oddBasisCombination D j c a.e) := by
  show (∑ p, c p • xE D j p) (cj D a.e) = -((∑ p, c p • xE D j p) a.e)
  simp [Finset.sum_apply, oddBasis_conj_eq_neg]

theorem rest_even (X : ComplexLieAlgebraCoordinates D) (ι : D.K →+* ℂ) :
    (X - oddBasisCombination D j (prL D j X)) (cj D ι) = (X - oddBasisCombination D j (prL D j X)) ι := by
  have h : ∀ a : xPT D j, (X - oddBasisCombination D j (prL D j X)) (cj D a.e) = (X - oddBasisCombination D j (prL D j X)) a.e := by
    intro a
    have e : oddBasisCombination D j (prL D j X) a.e = hf D j X a := by
      rw [comb_e]
      exact expand (hf D j X a)
    rw [Pi.sub_apply, Pi.sub_apply, oddBasisCombination_conj_eq_neg, e, hf]
    ext r s
    simp
    ring
  by_cases hp : Phi D j ι
  · exact h (show xPT D j from ⟨ι, hp⟩)
  · have h' := h (show xPT D j from ⟨cj D ι, (ArtinGaloisProofs.GaloisConjugateCochains.cmType_conjEmbedding_iff₂ D j ι).2 hp⟩)
    have e : cj D (cj D ι) = ι := ArtinGaloisProofs.GaloisConjugateCochains.conjEmbedding_conjEmbedding₂ D ι
    exact ((congrArg _ e.symm).trans h').symm

theorem conjTranspose_mul_self_of_inUnitaryCompactSubgroup (κ : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (hk : InUnitaryCompactSubgroup D κ) (ι : D.K →+* ℂ) :
    (κ ι : Matrix (Fin D.N) (Fin D.N) ℂ)ᴴ * (κ ι : Matrix (Fin D.N) (Fin D.N) ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff'.1 (hk ι).2

theorem mem_chartSymmetricPair_of_inUnitaryCompactSubgroup (κ : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (hk : InUnitaryCompactSubgroup D κ) :
    (fun a : xPT D j => κ a.e) ∈ (chartSymmetricPair D j).K :=
  (Subgroup.mem_pi (H := fun _ : xPT D j => (UnitaryBaseChange.complexGLSymmetricSpace D.N).K) Set.univ).2 fun a _ => Subgroup.subset_closure (conjTranspose_mul_self_of_inUnitaryCompactSubgroup D κ hk a.e)

theorem oddProjection_ad (κ : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (hk : InUnitaryCompactSubgroup D κ) (X : ComplexLieAlgebraCoordinates D) :
    prL D j (ArtinGalois.HarmonicFormComparison.ad D κ X) = ((chartSymmetricPair D j).adp fun a => κ a.e).map Complex.ofReal *ᵥ prL D j X := by
  funext p
  obtain ⟨⟨a, i⟩, rfl⟩ := (toLex (α := Σ _ : xPT D j, UnitaryBaseChange.Sy.ιP D.N)).surjective p
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (toLex (α := Σ _ : xPT D j, UnitaryBaseChange.Sy.ιP D.N)),
    Fintype.sum_sigma, Finset.sum_eq_single a]
  · show chartProjectionCoord D j (ArtinGalois.HarmonicFormComparison.ad D κ X) (toLex ⟨a, i⟩) = _
    rw [xPr_eq]
    have e : hf D j (ArtinGalois.HarmonicFormComparison.ad D κ X) a = (κ a.e : Matrix (Fin D.N) (Fin D.N) ℂ) * hf D j X a *
        (((κ a.e)⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) := by
      simp [hf, ArtinGalois.HarmonicFormComparison.ad, (hk a.e).1, Matrix.mul_sub, Matrix.sub_mul, Matrix.coe_units_inv]
    show (UnitaryBaseChange.Sy.HermitianBasisMatrix₂ i * hf D j (ArtinGalois.HarmonicFormComparison.ad D κ X) a).trace = _
    rw [e]
    rw [trace_conj (conjTranspose_mul_self_of_inUnitaryCompactSubgroup D κ hk a.e) (hf D j X a) i]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    show _ = ((Matrix.blockDiagonal' (fun b : xPT D j => UnitaryBaseChange.Sy.adp (κ b.e)) (⟨a, i⟩ : Σ _ : xPT D j, UnitaryBaseChange.Sy.ιP D.N) ⟨a, l⟩ : ℝ) : ℂ)
    rw [Matrix.blockDiagonal'_apply_eq]
  · intro b _ hb
    refine Finset.sum_eq_zero fun l _ => ?_
    show ((Matrix.blockDiagonal' (fun b : xPT D j => UnitaryBaseChange.Sy.adp (κ b.e)) (⟨a, i⟩ : Σ _ : xPT D j, UnitaryBaseChange.Sy.ιP D.N) ⟨b, l⟩ : ℝ) : ℂ) * _ = 0
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hb)]
    simp
  · simp

end coords
end ArtinGaloisProofs.linalgp
