import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.WittVectorInclusion

noncomputable section

namespace PadicSections
namespace G
namespace GeoOfTrT

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfTrD Classical

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

def tQ (om : TeichmullerMapData k p) (Q : ℕ) (x : AlgebraicClosure k) : ConstructionWittRing om Q :=
  if h : om.om x ∈ TeichmullerWittSubring k om Q then ⟨_, h⟩ else 0

def mu (om : TeichmullerMapData k p) (q n κ : ℕ) : Finset (WittLevelRing om (q ^ (2 * n)) κ) :=
  (nthRoots (q ^ n - 1) (1 : AlgebraicClosure k)).toFinset.image
    (fun x => Ideal.Quotient.mk _ (tQ om (q ^ (2 * n)) x))

def bw {om : TeichmullerMapData k p} {q : ℕ} [NeZero q] {Fs : Finset k} {Fb : Polynomial (Polynomial k)}
    {I : Type} [Fintype I] (hP : I → MvPolynomial (Fin 3) k) (hf : Facts om q Fs Fb) (κ : ℕ)
    (w : List (I → Fin q)) : LevelAdjoinRootRing om q κ Fs Fb :=
  ∏ i, (GeoOf om hP hf).H κ i ^ ModelConstruction.xw w i

def TruncatedWittTeichmullerFacts : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p] (om : TeichmullerMapData k p) (q : ℕ),
    q = Nat.card k → ∀ (κ : ℕ) (Fs : Finset k), (0 : k) ∉ Fs →
    (p : WittLevelRing om q κ) ^ κ = 0 ∧ ∀ a ∈ TeichmullerLiftedPoints om q κ Fs, a ^ q = a ∧ IsUnit a

def TruncatedWittRootsOfUnity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p] (om : TeichmullerMapData k p),
    IsAdditiveModMaximalIdeal om → ∀ q : ℕ, q = Nat.card k → ∀ (n κ f : ℕ) (Fs : Finset k), 1 ≤ n → 1 ≤ κ →
    q ^ n = p ^ f → (0 : k) ∉ Fs →
    (p : WittLevelRing om (q ^ (2 * n)) κ) ^ κ = 0 ∧
    (∀ a ∈ TeichmullerLiftedPoints om (q ^ (2 * n)) κ Fs, a ^ (p ^ f) = a ∧ IsUnit a) ∧
    TeichmullerLiftedPoints om (q ^ (2 * n)) κ Fs ⊆ mu om q n κ ∧ (mu om q n κ).card = p ^ f - 1 ∧
    (∀ z ∈ mu om q n κ, z ^ (p ^ f - 1) = 1) ∧
    (∀ z ∈ mu om q n κ, ∀ z' ∈ mu om q n κ, z ≠ z' → IsUnit (z - z')) ∧
    (∀ i : ℕ, ∑ z ∈ mu om q n κ, z ^ i =
      if (p ^ f - 1) ∣ i then ((p ^ f - 1 : ℕ) : WittLevelRing om (q ^ (2 * n)) κ) else 0) ∧
    ∃ ev : WittLevelRing om (q ^ (2 * n)) κ → (A0k om (q ^ (2 * n)) κ Fs →+* WittLevelRing om (q ^ (2 * n)) κ),
      ∀ z ∈ mu om q n κ \ TeichmullerLiftedPoints om (q ^ (2 * n)) κ Fs,
        ev z (yA _ _) = z ∧ ∀ r, ev z (algebraMap _ (A0k om (q ^ (2 * n)) κ Fs) (C r)) = r

def WordBlockMatrixExpansion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K],
    B.IsFunField k K → ∀ (y : K) (Fs : Finset k) (th : K) (Fb : Polynomial (Polynomial k)),
    MDb k y Fs th Fb → ∀ om : TeichmullerMapData k p, IsAdditiveModMaximalIdeal om → ∀ (q : ℕ) [NeZero q], q = Nat.card k →
    ∀ (I : Type) [Fintype I] (h : I → K),
    (∀ i, h i ≠ 0 ∧ ∀ v ∈ PlacesOverSubfield (K := K) k, v ∉ NonUnitPlacesOfTranslates k y Fs → v.valuation (h i) = 1) →
    ∀ (hP : I → MvPolynomial (Fin 3) k), (∀ i, MvPolynomial.aeval ![y, (LinearFactorProduct₃ y Fs)⁻¹, th] (hP i) = h i) →
    ∀ hf : Facts om q Fs Fb, ∀ κ, 1 ≤ κ → ∀ w : List (I → Fin q), κ ≤ w.length →
    ∀ D0 : PsiSemilinearData.Dat (A0k om q κ Fs) q,
    (∀ r, D0.si (algebraMap (WittLevelRing om q κ)[X] (A0 (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) (C r)) = algebraMap (WittLevelRing om q κ)[X] (A0 (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) (C r)) →
    D0.si (yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) = yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) ^ (q) → D0.y = yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) →
    ∃ M : Fin Fb.natDegree → Fin Fb.natDegree → A0k om q κ Fs,
      (∀ l : Fin Fb.natDegree, bw hP hf κ w * levelAdjoinedRoot om q κ Fs Fb ^ (l : ℕ) =
        ∑ j, AdjoinRoot.of _ (M j l) * (LevelFrobeniusLiftData om hf κ).si^[w.length] (levelAdjoinedRoot om q κ Fs Fb ^ (j : ℕ))) ∧
      ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
      ∃ φ : Fin Fb.natDegree → Module.End (WittLevelRing om q κ) (A0k om q κ Fs),
        (∀ l c, φ l c = (PsiSemilinearData.psi D0)^[w.length] (M l l * c)) ∧
      ∃ hφ : ∀ l, ∀ c ∈ PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) N, φ l c ∈ PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) N,
      ∀ hst : ∀ x ∈ LevelAlgebraFiltration om q κ Fs Fb N, (GeoOf om hP hf).toModel.ModelWordOperator κ w x ∈ LevelAlgebraFiltration om q κ Fs Fb N,
        LinearMap.trace (WittLevelRing om q κ) (LevelAlgebraFiltration om q κ Fs Fb N) (((GeoOf om hP hf).toModel.ModelWordOperator κ w).restrict hst) =
          ∑ l, LinearMap.trace (WittLevelRing om q κ) (PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) N) ((φ l).restrict (hφ l))

def Base : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p] (om : TeichmullerMapData k p),
    IsAdditiveModMaximalIdeal om → ∀ (q : ℕ) [NeZero q], q = Nat.card k → ∀ (n κ f : ℕ) (Fs : Finset k), 1 ≤ n → 1 ≤ κ →
    q ^ n = p ^ f → (0 : k) ∉ Fs → [NeZero (p ^ f)] →
    ∀ D0 : PsiSemilinearData.Dat (A0k om q κ Fs) q,
    (∀ r, D0.si (algebraMap (WittLevelRing om q κ)[X] (A0 (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) (C r)) = algebraMap (WittLevelRing om q κ)[X] (A0 (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) (C r)) →
    D0.si (yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) = yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) ^ (q) → D0.y = yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) →
    ∀ D2 : PsiSemilinearData.Dat (A0k om (q ^ (2 * n)) κ Fs) (p ^ f),
    (∀ r, D2.si (algebraMap (WittLevelRing om (q ^ (2 * n)) κ)[X] (A0k om (q ^ (2 * n)) κ Fs) (C r)) = algebraMap (WittLevelRing om (q ^ (2 * n)) κ)[X] (A0k om (q ^ (2 * n)) κ Fs) (C r)) →
    D2.si (yA _ _) = yA _ _ ^ (p ^ f) → D2.y = yA _ _ →
    ∀ (a : A0k om q κ Fs) (N : ℕ) (φ : Module.End (WittLevelRing om q κ) (A0k om q κ Fs)),
    (∀ c, φ c = (PsiSemilinearData.psi D0)^[n] (a * c)) →
    ∀ hφ : ∀ c ∈ PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) N, φ c ∈ PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) N,
    ∃ φ' : Module.End (WittLevelRing om (q ^ (2 * n)) κ) (A0k om (q ^ (2 * n)) κ Fs),
      (∀ c, φ' c = PsiSemilinearData.psi D2 (i0 om q (2 * n) κ Fs a * c)) ∧
    ∃ hφ' : ∀ c ∈ PoleOrderFiltrationStep (WittLevelRing om (q ^ (2 * n)) κ) (TeichmullerLiftedPoints om (q ^ (2 * n)) κ Fs) N,
        φ' c ∈ PoleOrderFiltrationStep (WittLevelRing om (q ^ (2 * n)) κ) (TeichmullerLiftedPoints om (q ^ (2 * n)) κ Fs) N,
      iR om q (2 * n) κ (LinearMap.trace (WittLevelRing om q κ) (PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) N) (φ.restrict hφ)) =
        LinearMap.trace (WittLevelRing om (q ^ (2 * n)) κ) (PoleOrderFiltrationStep (WittLevelRing om (q ^ (2 * n)) κ) (TeichmullerLiftedPoints om (q ^ (2 * n)) κ Fs) N)
          (φ'.restrict hφ')

def FibPts : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K],
    B.IsFunField k K → ∀ (y : K) (Fs : Finset k) (th : K) (Fb : Polynomial (Polynomial k)),
    MDb k y Fs th Fb → ∀ om : TeichmullerMapData k p, IsAdditiveModMaximalIdeal om → ∀ (q : ℕ) [NeZero q], q = Nat.card k →
    ∀ (I : Type) [Fintype I] (h : I → K),
    (∀ i, h i ≠ 0 ∧ ∀ v ∈ PlacesOverSubfield (K := K) k, v ∉ NonUnitPlacesOfTranslates k y Fs → v.valuation (h i) = 1) →
    ∀ (hP : I → MvPolynomial (Fin 3) k), (∀ i, MvPolynomial.aeval ![y, (LinearFactorProduct₃ y Fs)⁻¹, th] (hP i) = h i) →
    ∀ hf : Facts om q Fs Fb, ∀ κ, 1 ≤ κ → ∀ w : List (I → Fin q), κ ≤ w.length →
    ∀ f : ℕ, q ^ w.length = p ^ f →
    ∀ M : Fin Fb.natDegree → Fin Fb.natDegree → A0k om q κ Fs,
      (∀ l : Fin Fb.natDegree, bw hP hf κ w * levelAdjoinedRoot om q κ Fs Fb ^ (l : ℕ) =
        ∑ j, AdjoinRoot.of _ (M j l) * (LevelFrobeniusLiftData om hf κ).si^[w.length] (levelAdjoinedRoot om q κ Fs Fb ^ (j : ℕ))) →
    ∀ ev : WittLevelRing om (q ^ (2 * w.length)) κ → (A0k om (q ^ (2 * w.length)) κ Fs →+* WittLevelRing om (q ^ (2 * w.length)) κ),
      (∀ z ∈ mu om q w.length κ \ TeichmullerLiftedPoints om (q ^ (2 * w.length)) κ Fs,
        ev z (yA _ _) = z ∧ ∀ r, ev z (algebraMap _ (A0k om (q ^ (2 * w.length)) κ Fs) (C r)) = r) →
    ∀ s : ConstructionWittRing om (q ^ (2 * w.length)), (Ideal.Quotient.mk _ s : WittLevelRing om (q ^ (2 * w.length)) κ) =
        ∑ z ∈ mu om q w.length κ \ TeichmullerLiftedPoints om (q ^ (2 * w.length)) κ Fs,
          ev z (i0 om q (2 * w.length) κ Fs (∑ l, M l l)) →
    ‖(s : PadicAlgCl p) - ∑ᶠ x ∈ Pts (K := K) k (NonUnitPlacesOfTranslates k y Fs) (q ^ w.length),
        om.om (x.2 (resid x.1 (∏ i, h i ^ ModelConstruction.xw w i)) ^ (q ^ (κ - 1)))‖ ≤ ‖(p : PadicAlgCl p) ^ κ‖

end GeoOfTrT
end G
end PadicSections
