import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.BoundedCoordinates.TraceStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Polynomial

theorem mul_mem_gaussIntegralClosure {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]
    {O : ValuationSubring k₁} {z x y : L} (hx : x ∈ gaussIntegralClosure O z) (hy : y ∈ gaussIntegralClosure O z) :
    x * y ∈ gaussIntegralClosure O z :=
  ⟨IsIntegral.mul hx.1 hy.1, fun W hW => W.mul_mem _ _ (hx.2 W hW) (hy.2 W hW)⟩

def grdNineCCutTGlueSO {k₁ : Type} [Field k₁] (O : ValuationSubring k₁) : Subring (Polynomial k₁) :=
  (Polynomial.mapRingHom (algebraMap O k₁)).range

theorem mem_polynomialSubring_iff_coeff_mem {k₁ : Type} [Field k₁] (O : ValuationSubring k₁) (F : Polynomial k₁) :
    F ∈ grdNineCCutTGlueSO O ↔ ∀ n, F.coeff n ∈ O := by
  constructor
  · rintro ⟨F', rfl⟩ n
    rw [coe_mapRingHom, coeff_map]
    exact (F'.coeff n).2
  · intro h
    obtain ⟨F', hF'⟩ : F ∈ Polynomial.lifts (algebraMap O k₁) :=
      (lifts_iff_coeff_lifts F).2 (fun n => ⟨⟨F.coeff n, h n⟩, rfl⟩)
    exact RingHom.mem_range.2 ⟨F', by rw [coe_mapRingHom]; exact hF'⟩

theorem det_adjugate_mem_polynomialSubring {k₁ : Type} [Field k₁] (O : ValuationSubring k₁) {d : ℕ}
    (M : Matrix (Fin d) (Fin d) (Polynomial k₁)) (h : ∀ i j, M i j ∈ grdNineCCutTGlueSO O) :
    M.det ∈ grdNineCCutTGlueSO O ∧ ∀ i j, M.adjugate i j ∈ grdNineCCutTGlueSO O := by
  choose M' hM' using h
  set f := Polynomial.mapRingHom (algebraMap O k₁)
  have hM : f.mapMatrix (Matrix.of M') = M := by
    exact Matrix.ext (fun i j => hM' i j)
  refine ⟨⟨(Matrix.of M').det, ?_⟩, fun i j => ⟨(Matrix.of M').adjugate i j, ?_⟩⟩
  · rw [RingHom.map_det, hM]
  · rw [← hM, ← RingHom.map_adjugate]; rfl

theorem GrdNineCCutT_coord (hFin : FiniteOverRationalSubfield) (hTr : TraceIntegralPolynomial)
    (hDet : TraceMatrixInvertible) (hG : GaussLemmaBoundedDenominator) : IntegralBasisBoundedCoordinates := by
  intro k₁ L _ _ _ p O z hS d e heB hspan huniq
  classical
  have : Module.Finite (IntermediateField.adjoin k₁ {z}) L := hFin k₁ L p z hS
  set K := IntermediateField.adjoin k₁ {z}
  set zK : K := IntermediateField.AdjoinSimple.gen k₁ z
  have hzL : (zK : L) = z := IntermediateField.AdjoinSimple.algebraMap_gen k₁ z
  have haev : ∀ P : Polynomial k₁, ((Polynomial.aeval zK P : K) : L) = Polynomial.aeval z P := by
    intro P
    rw [← hzL]
    exact (Polynomial.aeval_algHom_apply K.val zK P).symm
  have hinj : Function.Injective (Polynomial.aeval zK : Polynomial k₁ →ₐ[k₁] K) := by
    intro P Q h
    apply transcendental_iff_injective.1 hS.2.2.2.2.2.1
    rw [← haev, ← haev, h]
  have hTB : ∀ y ∈ gaussIntegralClosure O z, ∃ P : Polynomial k₁, P ∈ grdNineCCutTGlueSO O ∧
      Algebra.trace K L y = Polynomial.aeval zK P := by
    intro y hy
    obtain ⟨P, hPO, hP⟩ := hTr k₁ L p O z hS y hy
    exact ⟨P, (mem_polynomialSubring_iff_coeff_mem O P).2 hPO, Subtype.val_injective (hP.trans (haev P).symm)⟩
  choose Pt hPtO hPt using fun j k => hTB (e j * e k) (mul_mem_gaussIntegralClosure (heB j) (heB k))
  set Mp : Matrix (Fin d) (Fin d) (Polynomial k₁) := Matrix.of fun j k => Pt j k
  set M : Matrix (Fin d) (Fin d) K := Matrix.of fun j k => Algebra.trace K L (e j * e k)
  set f : Polynomial k₁ →+* K := (Polynomial.aeval zK).toRingHom
  have hMM : f.mapMatrix Mp = M := by
    exact Matrix.ext (fun j k => (hPt j k).symm)
  have hdetM : M.det ≠ 0 := hDet k₁ L p z hS d e hspan huniq (fun j => (heB j).1)
  obtain ⟨hΔO, hadjO⟩ := det_adjugate_mem_polynomialSubring O Mp (fun j k => hPtO j k)
  have hΔ : Mp.det ≠ 0 := by
    intro h
    apply hdetM
    rw [← hMM, ← RingHom.map_det, h, map_zero]
  obtain ⟨a₀, ha₀, hga⟩ := hG k₁ O Mp.det hΔ ((mem_polynomialSubring_iff_coeff_mem O _).1 hΔO)
  refine ⟨a₀, ha₀, ?_⟩
  intro P hx j n
  set x := ∑ j, Polynomial.aeval z (P j) * e j with hxdef
  choose Cv hCvO hCv using fun k => hTB (x * e k) (mul_mem_gaussIntegralClosure hx (heB k))
  set pv : Fin d → K := fun j => Polynomial.aeval zK (P j)
  have hrel : Matrix.vecMul pv M = fun k => f (Cv k) := by
    funext k
    show _ = Polynomial.aeval zK (Cv k)
    rw [← hCv k, hxdef, Finset.sum_mul, map_sum]
    simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← haev, mul_assoc]
    show _ = Algebra.trace K L (algebraMap K L (pv i) * _)
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  have hcr : M.det • pv = Matrix.vecMul (fun k => f (Cv k)) M.adjugate := by
    rw [← hrel, Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  have hpoly : Mp.det * P j = Matrix.vecMul Cv Mp.adjugate j := by
    apply hinj
    have h1 := congrFun hcr j
    rw [Pi.smul_apply, smul_eq_mul] at h1
    show f (Mp.det * P j) = f (Matrix.vecMul Cv Mp.adjugate j)
    rw [map_mul, RingHom.map_det, hMM]
    refine h1.trans ?_
    rw [← hMM, ← RingHom.map_adjugate]
    simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, RingHom.mapMatrix_apply, Matrix.map_apply]
  have hmem : Mp.det * P j ∈ grdNineCCutTGlueSO O := by
    rw [hpoly]
    simp only [Matrix.vecMul, dotProduct]
    exact Subring.sum_mem _ (fun k _ => Subring.mul_mem _ (hCvO k) (hadjO k j))
  exact hga (P j) ((mem_polynomialSubring_iff_coeff_mem O _).1 hmem) n

end G
end PadicSections
