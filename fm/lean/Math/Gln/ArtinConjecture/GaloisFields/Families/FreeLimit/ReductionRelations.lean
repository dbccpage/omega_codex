import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.CompatibleSystems
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FreeComplexLimit
open ArtinGalois.Fam
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

theorem quotientReduction_mk₂ {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) (x : LevelWeightDiamondAlgebra D c n) :
    levelQuotientReduction₂ h (Ideal.Quotient.mk 𝔞 x) = Ideal.Quotient.mk 𝔟 x := by
  simp [levelQuotientReduction₂]

theorem qB_qB_eq_trans {𝔞 𝔟 𝔠 : Ideal (LevelWeightDiamondAlgebra D c n)} (h1 : 𝔞 ≤ 𝔟) (h2 : 𝔟 ≤ 𝔠) (x : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) :
    levelQuotientReduction₂ h2 (levelQuotientReduction₂ h1 x) = levelQuotientReduction₂ (h1.trans h2) x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp [quotientReduction_mk₂]

theorem moduleReduction_tmul₂ (W0 : BasicWeightData D) {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) (a : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (v : DescendedBasicLattice c W0) :
    coefficientModuleReduction W0 h (a ⊗ₜ v) = levelQuotientReduction₂ h a ⊗ₜ v := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  simp [coefficientModuleReduction, quotientReduction_mk₂]

theorem qM_map_smul (W0 : BasicWeightData D) {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) (r : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (m : LatticeCoefficientModule D c W0 n 𝔞) :
    coefficientModuleReduction W0 h (r • m) = levelQuotientReduction₂ h r • coefficientModuleReduction W0 h m := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => rw [TensorProduct.smul_tmul', moduleReduction_tmul₂, moduleReduction_tmul₂, TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, map_mul]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

theorem qM_qM (W0 : BasicWeightData D) {𝔞 𝔟 𝔠 : Ideal (LevelWeightDiamondAlgebra D c n)} (h1 : 𝔞 ≤ 𝔟) (h2 : 𝔟 ≤ 𝔠) (m : LatticeCoefficientModule D c W0 n 𝔞) :
    coefficientModuleReduction W0 h2 (coefficientModuleReduction W0 h1 m) = coefficientModuleReduction W0 (h1.trans h2) m := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => rw [moduleReduction_tmul₂, moduleReduction_tmul₂, moduleReduction_tmul₂, qB_qB_eq_trans]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]


section rel
variable (W0 : BasicWeightData D) (cc : ℕ)

theorem relC_add {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) {q : ℕ}
    {y' z' : (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc)).X q} {y z : (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)).X q}
    (h1 : IsCochainReduction W0 cc h q y' y) (h2 : IsCochainReduction W0 cc h q z' z) : IsCochainReduction W0 cc h q (y' + z') (y + z) := by
  intro σ g
  change (y' σ).1 g + (z' σ).1 g = coefficientModuleReduction W0 h ((y σ).1 g + (z σ).1 g)
  rw [map_add, h1, h2]

theorem relC_smul {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) {q : ℕ} (r : LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
    {y' : (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc)).X q} {y : (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)).X q}
    (h1 : IsCochainReduction W0 cc h q y' y) : IsCochainReduction W0 cc h q (levelQuotientReduction₂ h r • y') (r • y) := by
  intro σ g
  change levelQuotientReduction₂ h r • (y' σ).1 g = coefficientModuleReduction W0 h (r • (y σ).1 g)
  rw [qM_map_smul, h1]

theorem relC_zero {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) {q : ℕ} :
    IsCochainReduction W0 cc h q (0 : (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc)).X q) 0 := by
  intro σ g
  change (0 : LatticeCoefficientModule D c W0 n 𝔟) = coefficientModuleReduction W0 h 0
  rw [map_zero]

theorem relC_unique {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) {q : ℕ}
    {y1 y2 : (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc)).X q} {y : (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)).X q}
    (h1 : IsCochainReduction W0 cc h q y1 y) (h2 : IsCochainReduction W0 cc h q y2 y) : y1 = y2 := by
  funext σ
  apply Subtype.ext
  funext g
  rw [h1 σ g, h2 σ g]

theorem relC_trans {𝔞 𝔟 𝔠 : Ideal (LevelWeightDiamondAlgebra D c n)} (h1 : 𝔞 ≤ 𝔟) (h2 : 𝔟 ≤ 𝔠) {q : ℕ}
    {y : (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)).X q} {y1 : (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc)).X q}
    {y2 : (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔠 cc)).X q}
    (e1 : IsCochainReduction W0 cc h1 q y1 y) (e2 : IsCochainReduction W0 cc (h1.trans h2) q y2 y) : IsCochainReduction W0 cc h2 q y2 y1 := by
  intro σ g
  rw [e2 σ g, e1 σ g, qM_qM]

theorem relC_differential {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) (q q' : ℕ)
    {y' : (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc)).X q} {y : (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)).X q}
    (h1 : IsCochainReduction W0 cc h q y' y) :
    IsCochainReduction W0 cc h q' (((LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc)).d q q').hom y')
      (((LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)).d q q').hom y) := by
  by_cases hq : q + 1 = q'
  · subst hq
    intro σ g
    rw [groupCohomology.inhomogeneousCochains.d_def, groupCohomology.inhomogeneousCochains.d_def]
    simp only [inhomogeneousCochains.d_hom_apply, Submodule.coe_add, Pi.add_apply, Submodule.coe_sum,
      Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, map_add, map_sum, qM_map_smul, map_pow, map_neg, map_one]
    congr 1
    · exact h1 (fun i => σ i.succ) _
    · exact Finset.sum_congr rfl fun x _ => by rw [h1]
  · rw [HomologicalComplex.shape _ _ _ (by simpa using hq), HomologicalComplex.shape _ _ _ (by simpa using hq)]
    exact relC_zero W0 cc h
end rel

section relb
variable {W0 : BasicWeightData D} (C : Cx D c (RamifiedHeckeFunction D c W0))

theorem map_mk_mulVec_qB {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) {r s : ℕ} (M : Matrix (Fin r) (Fin s) (LevelWeightDiamondAlgebra D c n))
    (x : Fin s → LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (i : Fin r) :
    (M.map (Ideal.Quotient.mk 𝔟) *ᵥ fun l => levelQuotientReduction₂ h (x l)) i = levelQuotientReduction₂ h ((M.map (Ideal.Quotient.mk 𝔞) *ᵥ x) i) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, quotientReduction_mk₂]

def baseCochainReduction {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) (q : ℕ) (x : (C.base n (Ideal.Quotient.mk 𝔞)).X q) :
    (C.base n (Ideal.Quotient.mk 𝔟)).X q :=
  (fun i => levelQuotientReduction₂ h ((x : Fin (C.rk n q) → LevelWeightDiamondAlgebra D c n ⧸ 𝔞) i) : Fin (C.rk n q) → LevelWeightDiamondAlgebra D c n ⧸ 𝔟)

theorem relB_baseCochainReduction {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) (q : ℕ) (x : (C.base n (Ideal.Quotient.mk 𝔞)).X q) :
    IsChainReduction C h q (baseCochainReduction C h q x) x := fun _ => rfl

theorem relB_unique {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) {q : ℕ} {x1 x2 : (C.base n (Ideal.Quotient.mk 𝔟)).X q}
    {x : (C.base n (Ideal.Quotient.mk 𝔞)).X q} (h1 : IsChainReduction C h q x1 x) (h2 : IsChainReduction C h q x2 x) : x1 = x2 := by
  funext i
  exact (h1 i).trans (h2 i).symm

theorem relB_add {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) {q : ℕ} {x' z' : (C.base n (Ideal.Quotient.mk 𝔟)).X q}
    {x z : (C.base n (Ideal.Quotient.mk 𝔞)).X q} (h1 : IsChainReduction C h q x' x) (h2 : IsChainReduction C h q z' z) :
    IsChainReduction C h q (x' + z') (x + z) := by
  intro i
  change x' i + z' i = levelQuotientReduction₂ h (x i + z i)
  rw [map_add, h1, h2]

theorem relB_smul {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) {q : ℕ} (r : LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
    {x' : (C.base n (Ideal.Quotient.mk 𝔟)).X q} {x : (C.base n (Ideal.Quotient.mk 𝔞)).X q} (h1 : IsChainReduction C h q x' x) :
    IsChainReduction C h q (levelQuotientReduction₂ h r • x') (r • x) := by
  intro i
  change levelQuotientReduction₂ h r * x' i = levelQuotientReduction₂ h (r * x i)
  rw [map_mul, h1]

theorem relB_zero {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) {q : ℕ} :
    IsChainReduction C h q (0 : (C.base n (Ideal.Quotient.mk 𝔟)).X q) 0 := by
  intro i
  change (0 : LevelWeightDiamondAlgebra D c n ⧸ 𝔟) = levelQuotientReduction₂ h 0
  rw [map_zero]

theorem relB_trans {𝔞 𝔟 𝔠 : Ideal (LevelWeightDiamondAlgebra D c n)} (h1 : 𝔞 ≤ 𝔟) (h2 : 𝔟 ≤ 𝔠) {q : ℕ}
    {x : (C.base n (Ideal.Quotient.mk 𝔞)).X q} {x1 : (C.base n (Ideal.Quotient.mk 𝔟)).X q}
    {x2 : (C.base n (Ideal.Quotient.mk 𝔠)).X q}
    (e1 : IsChainReduction C h1 q x1 x) (e2 : IsChainReduction C (h1.trans h2) q x2 x) : IsChainReduction C h2 q x2 x1 := by
  intro i
  rw [e2 i, e1 i, qB_qB_eq_trans]

theorem relB_differential {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) (q q' : ℕ) {x' : (C.base n (Ideal.Quotient.mk 𝔟)).X q}
    {x : (C.base n (Ideal.Quotient.mk 𝔞)).X q} (h1 : IsChainReduction C h q x' x) :
    IsChainReduction C h q' (((C.base n (Ideal.Quotient.mk 𝔟)).d q q').hom x') (((C.base n (Ideal.Quotient.mk 𝔞)).d q q').hom x) := by
  by_cases hq : q + 1 = q'
  · subst hq
    have e : x' = (fun l => levelQuotientReduction₂ h ((x : Fin (C.rk n q) → LevelWeightDiamondAlgebra D c n ⧸ 𝔞) l) : Fin (C.rk n q) → LevelWeightDiamondAlgebra D c n ⧸ 𝔟) :=
      funext h1
    subst e
    intro i
    simp only [Cx.base, toCC, CochainComplex.of_d, ModuleCat.hom_ofHom]
    exact map_mk_mulVec_qB h _ _ i
  · rw [HomologicalComplex.shape _ _ _ (by simpa using hq), HomologicalComplex.shape _ _ _ (by simpa using hq)]
    exact relB_zero C h

theorem relB_opA {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) (t : ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n))
    (ht : IsChain (C.d n) t) (q : ℕ) {x' : (C.base n (Ideal.Quotient.mk 𝔟)).X q}
    {x : (C.base n (Ideal.Quotient.mk 𝔞)).X q} (h1 : IsChainReduction C h q x' x) :
    IsChainReduction C h q (((C.opA n 𝔟 t ht).f q).hom x') (((C.opA n 𝔞 t ht).f q).hom x) := by
  have e : x' = (fun l => levelQuotientReduction₂ h ((x : Fin (C.rk n q) → LevelWeightDiamondAlgebra D c n ⧸ 𝔞) l) : Fin (C.rk n q) → LevelWeightDiamondAlgebra D c n ⧸ 𝔟) :=
    funext h1
  subst e
  intro i
  exact map_mk_mulVec_qB h (t q) _ i
end relb
end ArtinGaloisProofs.FreeComplexLimit
