import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.Retracts
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
section fl

variable {B : Base} (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n j cc : ℕ)

theorem freeIdeal_le_indexedIdeal (k : ℕ) : aFree D c n j ≤ aK D c n j k := le_sup_left

theorem aK_succ_le_aK (k : ℕ) : aK D c n j (k + 1) ≤ aK D c n j k := by
  unfold aK
  refine sup_le_sup_left ?_ _
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, pow_succ]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

variable {D c n}
def levelQuotientReduction₂ {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) : LevelWeightDiamondAlgebra D c n ⧸ 𝔞 →+* LevelWeightDiamondAlgebra D c n ⧸ 𝔟 := Ideal.Quotient.factor h

def coefficientModuleReduction (W0 : BasicWeightData D) {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) : LatticeCoefficientModule D c W0 n 𝔞 →ₗ[c.O] LatticeCoefficientModule D c W0 n 𝔟 :=
  LinearMap.rTensor (DescendedBasicLattice c W0) (Ideal.Quotient.factorₐ c.O h).toLinearMap

variable (C : Cx D c (RamifiedHeckeFunction D c W0))
variable {W0} in
def IsChainReduction {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) (q : ℕ) (x' : (C.base n (Ideal.Quotient.mk 𝔟)).X q)
    (x : (C.base n (Ideal.Quotient.mk 𝔞)).X q) : Prop :=
  ∀ i, (x' : Fin (C.rk n q) → LevelWeightDiamondAlgebra D c n ⧸ 𝔟) i = levelQuotientReduction₂ h ((x : Fin (C.rk n q) → LevelWeightDiamondAlgebra D c n ⧸ 𝔞) i)

def IsCochainReduction {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) (q : ℕ) (y' : (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc)).X q)
    (y : (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)).X q) : Prop :=
  ∀ (σ : Fin q → GL (Fin D.N) D.K) (g : FiniteAdelicGL₁₁ D),
    ((y' : (Fin q → GL (Fin D.N) D.K) → Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc)) σ).1 g =
      coefficientModuleReduction W0 h (((y : (Fin q → GL (Fin D.N) D.K) → Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) σ).1 g)


end fl

def CompSys {B : Base} (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)) (n j cc : ℕ) : Prop :=
  ∃ (i : ∀ k, C.base n (Ideal.Quotient.mk (aK D c n j k)) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aK D c n j k) cc))
    (r : ∀ k, LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aK D c n j k) cc) ⟶ C.base n (Ideal.Quotient.mk (aK D c n j k)))
    (H : ∀ k, Homotopy (i k ≫ r k) (𝟙 _)),
    (∀ k q x' x, IsChainReduction C (aK_succ_le_aK D c n j k) q x' x →
      IsCochainReduction W0 cc (aK_succ_le_aK D c n j k) q (((i k).f q).hom x') (((i (k + 1)).f q).hom x)) ∧
    (∀ k q y' y, IsCochainReduction W0 cc (aK_succ_le_aK D c n j k) q y' y →
      IsChainReduction C (aK_succ_le_aK D c n j k) q (((r k).f q).hom y') (((r (k + 1)).f q).hom y)) ∧
    (∀ k q q' x' x, IsChainReduction C (aK_succ_le_aK D c n j k) q x' x →
      IsChainReduction C (aK_succ_le_aK D c n j k) q' (((H k).hom q q').hom x') (((H (k + 1)).hom q q').hom x)) ∧
    ∀ (w : PlaceOutsideLevel D n) (kk : Fin D.N) (ψ : ∀ k, FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aK D c n j k) cc) ⟶
        FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aK D c n j k) cc)),
      (∀ k, IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aK D c n j k) cc) w.1 (kk.val + 1) (ψ k)) →
      (∀ k q y' y, IsCochainReduction W0 cc (aK_succ_le_aK D c n j k) q y' y →
        IsCochainReduction W0 cc (aK_succ_le_aK D c n j k) q (((cochainMapOfHom D (ψ k)).f q).hom y') (((cochainMapOfHom D (ψ (k + 1))).f q).hom y)) →
      ∃ G : ∀ k, Homotopy (C.opA n (aK D c n j k) _ (C.opT_isChain n (T D c n w (kk.val + 1))) ≫ i k) (i k ≫ cochainMapOfHom D (ψ k)),
        ∀ k q q' x' x, IsChainReduction C (aK_succ_le_aK D c n j k) q x' x →
          IsCochainReduction W0 cc (aK_succ_le_aK D c n j k) q' (((G k).hom q q').hom x') (((G (k + 1)).hom q q').hom x)

def FreeLimC : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)),
  D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → ∀ (n j cc : ℕ), CompSys D c W0 C n j cc → RetAt D c W0 C n (aFree D c n j) cc

def LimInter : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (n j : ℕ), ⨅ k, aK D c n j k = aFree D c n j

def LimRing : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (n j : ℕ) (a : ∀ k, LevelWeightDiamondAlgebra D c n ⧸ aK D c n j k),
  (∀ k, levelQuotientReduction₂ (aK_succ_le_aK D c n j k) (a (k + 1)) = a k) → ∃! x : LevelWeightDiamondAlgebra D c n ⧸ aFree D c n j, ∀ k, levelQuotientReduction₂ (freeIdeal_le_indexedIdeal D c n j k) x = a k

def LimCc : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n j cc q : ℕ),
  (∀ (y : (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc)).X q) (k : ℕ),
      ∃ y', IsCochainReduction W0 cc (freeIdeal_le_indexedIdeal D c n j k) q y' y) ∧
  ∀ y : ∀ k, (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aK D c n j k) cc)).X q,
    (∀ k, IsCochainReduction W0 cc (aK_succ_le_aK D c n j k) q (y k) (y (k + 1))) →
    ∃! y0, ∀ k, IsCochainReduction W0 cc (freeIdeal_le_indexedIdeal D c n j k) q (y k) y0

def LimTop : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n j cc : ℕ) (w : PlaceOutsideLevel D n) (kk : Fin D.N)
  (ψ0 : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc)),
  IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc) w.1 (kk.val + 1) ψ0 →
  ∃ ψ : ∀ k, FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aK D c n j k) cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aK D c n j k) cc),
    (∀ k, IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aK D c n j k) cc) w.1 (kk.val + 1) (ψ k)) ∧
    (∀ k q y' y, IsCochainReduction W0 cc (aK_succ_le_aK D c n j k) q y' y →
      IsCochainReduction W0 cc (aK_succ_le_aK D c n j k) q (((cochainMapOfHom D (ψ k)).f q).hom y') (((cochainMapOfHom D (ψ (k + 1))).f q).hom y)) ∧
    ∀ k q y' y, IsCochainReduction W0 cc (freeIdeal_le_indexedIdeal D c n j k) q y' y →
      IsCochainReduction W0 cc (freeIdeal_le_indexedIdeal D c n j k) q (((cochainMapOfHom D (ψ k)).f q).hom y') (((cochainMapOfHom D ψ0).f q).hom y)


def FreeLimitOfLimitProperties : Prop := LimInter → LimRing → LimCc → LimTop → FreeLimC
end ArtinGalois.Fam
