import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam.F8_trace
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
set_option maxHeartbeats 800000
set_option genInjectivity false
set_option genSizeOf false
variable {B : Base} {D : Datum B} {c : Coef B}

abbrev PB (D : Datum B) (c : Coef B) : Type := ∀ n, Sbr D c n

def breveMatrixFamilyImage {A : Type} [CommRing A] (l : PB D c →+* A) {rk rk' : ℕ → ℕ} (a b : ℕ)
    (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (Sbr D c n)) : Matrix (Fin b) (Fin a) A := fun i j =>
  l (fun n => if h : i.val < rk' n ∧ j.val < rk n then M n ⟨i, h.1⟩ ⟨j, h.2⟩ else 0)

def IsLimitMapExtension (Λ : PB D c →+* SrW D c) : Prop :=
  (∀ s : PB D c, (∀ᶠ n in NatHyperfilter₂, s n = 0) → Λ s = 0) ∧
  ∀ (s : bS D c) (x : WeightDiamondIwasawaAlgebra D c), IsLimS D c s x →
    Λ (fun n => toBreveLevelRing D c n ((show ∀ n, LevelWeightDiamondAlgebra D c n from s) n)) = algebraMap (WeightDiamondIwasawaAlgebra D c) (SrW D c) x

def LimAt [CanP] {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) (Λ : PB D c →+* SrW D c) : Prop :=
  ∀ (χ : Arith D) (x : 𝓕.TT →+* Ql B.p) (X : 𝓕.HeckeRingScalarExtension →+* PadicComplexUltrapower B.p) (e : ∀ n, Sbr D c n →+* ℂ_[B.p]),
    𝓕.Cl χ x → 𝓕.Ext x X → (∀ᶠ n in NatHyperfilter₂, IsEvalByCharacter χ n (e n)) →
    ∀ s : PB D c, ArtinSoluble.Ultra.HasLim (fun n => e n (s n)) (X (𝓕.sW (Λ s)))

def ptW [CanP] {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) {L : Type} [Field L]
    (X : 𝓕.HeckeRingScalarExtension →+* L) : bT D c →+* L := X.comp (𝓕.toW.comp 𝓕.πT)

def opAt [CanP] {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) (Λ : PB D c →+* SrW D c) (m : ℕ)
    (U : ∀ n, Matrix (Fin (𝔊.rk n (m + 1))) (Fin (𝔊.rk n (m + 1))) (Sbr D c n)) {L : Type} [Field L]
    (X : 𝓕.HeckeRingScalarExtension →+* L) :
    Matrix (Fin (rankAtPoint (ptW 𝓕 X) fun n => 𝔊.rk n (m + 1))) (Fin (rankAtPoint (ptW 𝓕 X) fun n => 𝔊.rk n (m + 1))) L :=
  breveMatrixFamilyImage (X.comp (𝓕.sW.comp Λ)) _ _ U

def ActsAt (𝔊 : Loci D c) (m : ℕ) {L : Type} [Field L] (y : bT D c →+* L)
    (M : Matrix (Fin (rankAtPoint y fun n => 𝔊.rk n (m + 1))) (Fin (rankAtPoint y fun n => 𝔊.rk n (m + 1))) L) (z : L) : Prop :=
  ∀ x ∈ GEy y 𝔊.rk 𝔊.d 𝔊.opT (m + 1), ∃ e : List (bT D c × L), (e.map fun p => p.2 * y p.1).sum ≠ 0 ∧
    (e.map fun p => p.2 • matrixFamilyAtPoint y (fun n => 𝔊.opT n (p.1.at n) (m + 1))).sum *ᵥ (M *ᵥ x - z • x) ∈
      BoundariesAtPoint₂ y 𝔊.rk 𝔊.d (m + 1)

def ExistsLimitMapExtension : Prop := ∀ [CanP], CoefficientRingProperties → WeightRingProperties → UltrapowerFamilyRingProperties → ∀ (B : Base) (D : Datum B) (c : Coef B),
  ∃ Λ : PB D c →+* SrW D c, IsLimitMapExtension Λ ∧ ∀ (𝔊 : Loci D c) (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (𝓕 : FamilyThroughAnchor 𝔊 φ0), LimAt 𝓕 Λ

def PCl : Prop := ∀ [CanP], Up → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → UltrapowerFamilyRingProperties → ∀ (B : Base) (D : Datum B) (c : Coef B)
  (𝔊 : Loci D c) (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (𝓕 : FamilyThroughAnchor 𝔊 φ0) (Λ : PB D c →+* SrW D c), IsLimitMapExtension Λ → LimAt 𝓕 Λ →
  ∀ m, D.β = m + 1 → ∀ U, Scalar 𝔊 m U → ∀ (χ : Arith D) x X, 𝓕.Cl χ x → 𝓕.Ext x X →
    (∃ w, ActsAt 𝔊 m (ptW 𝓕 X) (opAt 𝓕 Λ m U X) w) ∧
    ∀ Fs (z : ℕ → ℂ_[B.p]), 𝓕.Appr χ x Fs → (∀ᶠ n in NatHyperfilter₂, ActsBy 𝔊 m n (U n) χ (Fs n) (z n)) →
      ∃ w, ArtinSoluble.Ultra.HasLim z w ∧ ActsAt 𝔊 m (ptW 𝓕 X) (opAt 𝓕 Λ m U X) w

def GenericTraceRational : Prop := ∀ [CanP], Up → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → UltrapowerFamilyRingProperties → ∀ (B : Base) (D : Datum B) (c : Coef B)
  (𝔊 : Loci D c) (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (𝓕 : FamilyThroughAnchor 𝔊 φ0) (Λ : PB D c →+* SrW D c), IsLimitMapExtension Λ → LimAt 𝓕 Λ →
  ∀ m, D.β = m + 1 → ∀ U, Scalar 𝔊 m U →
  (∀ (χ : Arith D) x X, 𝓕.Cl χ x → 𝓕.Ext x X → ∃ w, ActsAt 𝔊 m (ptW 𝓕 X) (opAt 𝓕 Λ m U X) w) →
  ∃ u v : 𝓕.HeckeRingScalarExtension, v ≠ 0 ∧ (IsDefinedOverCoefficientRing 𝔊 m U → u ∈ 𝓕.toW.range ∧ v ∈ 𝓕.toW.range) ∧
    ∀ (χ : Arith D) x X, 𝓕.Cl χ x → 𝓕.Ext x X → ∃ s t : 𝓕.HeckeRingScalarExtension, X s ≠ 0 ∧ s * u = t * v ∧
      ∀ w, ActsAt 𝔊 m (ptW 𝓕 X) (opAt 𝓕 Λ m U X) w → X t = w * X s



def N_join : Prop := ExistsLimitMapExtension → GenericTraceRational → PCl → TraceRationalImplication
end ArtinGalois.Fam.F8_trace
