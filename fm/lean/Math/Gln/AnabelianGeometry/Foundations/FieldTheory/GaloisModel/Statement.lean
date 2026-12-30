import Gln.AnabelianGeometry.Foundations.Statements.DigitWordLemma.GaloisData

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) (om : TeichmullerMapData X.k p) [NeZero (qq X)]
  (Gt : HzMdG.Geo (WittRingOfSource X om) (p : WittRingOfSource X om) (Idx X.J X.t) (qq X))
  (Kt : IntermediateField K (AlgebraicClosure K)) (yt : Kt) (Fs : Finset X.k) (ht : Idx X.J X.t → Kt)
  (ist : Idx X.J X.t) (b : ℕ)

def ScalingGaloisElements : Set (Kt ≃ₐ[IntermediateField.adjoin X.k {yt}] Kt) :=
  {de | ∀ i, ∃ c : X.k, de (ht i) = algebraMap X.k Kt c * ht i}

def hpt (x : Idx X.J X.t → ℕ) : Kt := ∏ i, ht i ^ x i

def IsCuspValuation (v : ValuationSubring Kt) : Prop :=
  v ≠ ⊤ ∧ yt ∈ v ∧ v.valuation (LinearFactorProduct₃ yt Fs) < 1 ∧ ∃ i, ht i ∉ v ∨ (ht i)⁻¹ ∉ v

def IsGoodExponent (κ n0 : ℕ) (x0 : Idx X.J X.t → ℕ) : Prop :=
  (∀ i, x0 i < qq X ^ n0) ∧ p ^ b * qq X ^ (κ + 1) ∣ qq X ^ n0 ∧
  (∀ de ∈ ScalingGaloisElements X Kt yt ht, de (hpt X Kt ht x0) = hpt X Kt ht x0) ∧
  (∀ de ∉ ScalingGaloisElements X Kt yt ht, ∀ z : Kt, de (hpt X Kt ht x0) / hpt X Kt ht x0 ≠ z ^ (qq X ^ n0 - 1)) ∧
  (∀ v : ValuationSubring Kt, IsCuspValuation X Kt yt Fs ht v →
    ∀ u : Kt, v.valuation (hpt X Kt ht x0 ^ (qq X - 1) / u ^ (qq X ^ n0 - 1)) ≠ 1) ∧
  x0 ist < qq X ^ n0 - 1

def LevelThetaOperator (κ n0 : ℕ) (x0 : Idx X.J X.t → ℕ) (i : ℕ) (a : Gt.A (κ + 1)) : Gt.A (κ + 1) :=
  (PsiSemilinearData.psi (Gt.D (κ + 1)))^[n0] ((∏ j, Gt.H (κ + 1) j ^ (Function.update x0 ist i) j) * a)

def ThetaFixedPoints (κ n0 : ℕ) (x0 : Idx X.J X.t → ℕ) : Set (Gt.A (κ + 1)) :=
  {et | LevelThetaOperator X om Gt ist κ n0 x0 (x0 ist) et = et}

def TwI (κ : ℕ) (u : List (Idx X.J X.t → ℕ)) (a : Gt.A (κ + 1)) : Gt.A (κ + 1) :=
  u.foldl (fun c d => PsiSemilinearData.psi (Gt.D (κ + 1)) ((∏ j, Gt.H (κ + 1) j ^ d j) * c)) a

def NNt (κ n0 : ℕ) (x0 : Idx X.J X.t → ℕ) : Set (Gt.A (κ + 1)) :=
  ThetaFixedPoints X om Gt ist κ n0 x0 ∩ (Submodule.span (Wkk X om (κ + 1)) {z | ∃ et ∈ ThetaFixedPoints X om Gt ist κ n0 x0,
    ∃ u u' : List (Idx X.J X.t → ℕ), (∀ d ∈ u, ∀ j, d j < qq X) ∧ u.Perm u' ∧
    z = TwI X om Gt κ u et - TwI X om Gt κ u' et} : Set (Gt.A (κ + 1)))

def groupRingAction (act : ∀ κ, (Kt ≃ₐ[IntermediateField.adjoin X.k {yt}] Kt) →* (Gt.A κ ≃ₐ[Wkk X om κ] Gt.A κ))
    (κ : ℕ) {n : ℕ} (i : ScalingGaloisElements X Kt yt ht → Fin n → Wkk X om (κ + 1)) (a : Gt.A (κ + 1)) :
    Fin n → Gt.A (κ + 1) :=
  fun c => ∑ᶠ de : ScalingGaloisElements X Kt yt ht, act (κ + 1) de a * algebraMap (Wkk X om (κ + 1)) (Gt.A (κ + 1)) (i de c)

end

def GaloisModelSubmoduleStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K) [NeZero (qq X)], SrcAx p X →
  ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om →
  ∀ (ist : Idx X.J X.t) (b : ℕ) (y : K) (Fs : Finset X.k) (th : K), X.h ist = y ^ (p ^ b) →
    IsMonogenicModelData X.k y Fs th →
  ∀ (Kt : IntermediateField K (AlgebraicClosure K)), FiniteDimensional K Kt →
    IsGalois (IntermediateField.adjoin X.k {(algebraMap K Kt y)}) Kt → B.IsFunField X.k Kt →
    (∃ tht : Kt, IsMonogenicModelData X.k (algebraMap K Kt y) Fs tht) →
    (∀ v ∈ NonUnitPlacesOfTranslates X.k (algebraMap K Kt y) Fs, Nat.card (IsLocalRing.ResidueField v) = qq X) →
  ∀ Gt : HzMdG.Geo (WittRingOfSource X om) (p : WittRingOfSource X om) (Idx X.J X.t) (qq X), Gt.IsGeometricModel →
  ∀ rd act hu, IsGaloisCoverData X om Gt Kt (algebraMap K Kt y) Fs (fun i => algebraMap K Kt (X.h i)) ist b rd act hu →
  ∀ κ n0 x0, IsGoodExponent (p := p) X Kt (algebraMap K Kt y) Fs (fun i => algebraMap K Kt (X.h i)) ist b κ n0 x0 →
  ∀ n : ℕ, 1 ≤ n → ∀ E' : Submodule (Wkk X om (κ + 1)) (Fin n → Gt.A (κ + 1)),
    (∀ m ∈ E', ∀ c, m c ∈ ThetaFixedPoints X om Gt ist κ n0 x0) →
    (∀ l : List ℕ, (∀ i ∈ l, i < qq X ^ n0) → ∀ m ∈ E',
      (fun c => LevelThetaOperator X om Gt ist κ n0 x0 (x0 ist) (l.foldr (fun i a => LevelThetaOperator X om Gt ist κ n0 x0 i a) (m c))) ∈ E') →
  ∃ Is : Set (ScalingGaloisElements X Kt (algebraMap K Kt y) (fun i => algebraMap K Kt (X.h i)) → Fin n → Wkk X om (κ + 1)),
    (∀ i ∈ Is, ∀ et ∈ NNt X om Gt ist κ n0 x0, groupRingAction X om Gt Kt _ _ act κ i et ∈ E') ∧
    ∀ m ∈ E', ∃ D : Polynomial (Wkk X om (κ + 1)), (∃ j, IsUnit (D.coeff j)) ∧
      (fun c => (D.map (algebraMap _ (Gt.A (κ + 1)))).eval (Gt.D (κ + 1)).y * m c) ∈
        AddSubmonoid.closure {z | ∃ i ∈ Is, ∃ a, z = groupRingAction X om Gt Kt _ _ act κ i a}

end Hzk
end G
end PadicSections
