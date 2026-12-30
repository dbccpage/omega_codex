import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.PsiOperator
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Reduction

noncomputable section

namespace PadicSections
namespace G
namespace InverseFrobeniusLinearOrders

open Polynomial

variable {k0 Kt : Type} [Field k0] [Field Kt] [Algebra k0 Kt] {y : Kt}

abbrev RationalBaseField₂ (k0 : Type) {Kt : Type} [Field k0] [Field Kt] [Algebra k0 Kt] (y : Kt) :
    IntermediateField k0 Kt := IntermediateField.adjoin k0 {y}

def ElementsEqualTo {F : Type} [SetLike F Kt] (S : F) (x : Kt) : Set S := {t | (t : Kt) = x}

def OrdOne {F : Type} [Field F] (v : ValuationSubring F) (t : F) : Prop :=
  v.valuation t < 1 ∧ ∀ a : F, v.valuation a < 1 → v.valuation a ≤ v.valuation t

def Unr (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (Si : Finset k0) : Prop :=
  ∀ v ∈ KummerReductionSourceData.PlacesOverSubfield (K := C) k0,
    (∀ a ∈ Si, ∀ t ∈ ElementsEqualTo C (y - algebraMap k0 Kt a), v.valuation t < 1 → OrdOne v t) ∧
    ∀ t ∈ ElementsEqualTo C y⁻¹, v.valuation t < 1 → OrdOne v t

def SubfieldClauses [Finite k0] (F : IntermediateField (RationalBaseField₂ k0 y) Kt) (Fs : Finset k0) (g : Kt) : Prop :=
  ∃ yF ∈ ElementsEqualTo F y, (∃ th : F, KummerReductionSourceData.IsMonogenicModelData k0 yF Fs th) ∧
    (∀ v ∈ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yF Fs, Nat.card (IsLocalRing.ResidueField v) = Nat.card k0) ∧
    ∀ v ∈ KummerReductionSourceData.PlacesOverSubfield (K := F) k0, v ∉ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yF Fs → ∀ t ∈ ElementsEqualTo F g, v.valuation t = 1

def bw (y g : Kt) (e : ℕ) {Si : Finset k0} {m : ℕ} (x : Si → ZMod m) : Kt :=
  g ^ e * ∏ a : Si, (y - algebraMap k0 Kt a) ^ (x a).val

def Ord [Finite k0] {p : ℕ} [Fact p.Prime] (om : KummerReductionSourceData.TeichmullerMapData k0 p) (C : IntermediateField (RationalBaseField₂ k0 y) Kt)
    (Fs : Finset k0) (n : ℕ) (f : Kt) (ga : ℤ) : Prop :=
  ∀ yC ∈ ElementsEqualTo C y, ∀ fC ∈ ElementsEqualTo C f, ∃ L : Polynomial (PadicAlgCl p),
    KummerReductionSourceData.Belongs (K := C) k0 om (KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs) (Nat.card k0) (fC ^ ((Nat.card k0 - 1) / n)) L ∧
    ‖L.coeff (ga.toNat - 1 + Nat.card (KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs))‖ = 1

def KummerMonomialHypotheses [Finite k0] {p : ℕ} [Fact p.Prime] (om : KummerReductionSourceData.TeichmullerMapData k0 p)
    (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (Fs Si : Finset k0) (n : ℕ) (f f' : Kt) : Prop :=
  ∃ r B : ℕ, 1 ≤ r ∧ 1 ≤ B ∧ ∀ N : ℕ, 1 ≤ N → ∀ x : Si → ZMod (Nat.card k0 ^ N - 1), B • x ≠ 0 →
    ∀ yC ∈ ElementsEqualTo C y, ∀ yK ∈ ElementsEqualTo K1 y,
    ∀ bV ∈ ElementsEqualTo C (bw y f ((Nat.card k0 ^ N - 1) / n) x), ∀ bU ∈ ElementsEqualTo K1 (bw y f' ((Nat.card k0 ^ N - 1) / n) x),
    ∃ LV LU : Polynomial (PadicAlgCl p), LV.natDegree ≤ r ∧ LU.natDegree ≤ r ∧
      KummerReductionSourceData.Belongs (K := C) k0 om (KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs) (Nat.card k0 ^ N) bV LV ∧
      KummerReductionSourceData.Belongs (K := K1) k0 om (KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yK Fs) (Nat.card k0 ^ N) bU LU ∧
      ∀ al : PadicAlgCl p, ‖al‖ = 1 → LV.eval al⁻¹ = 0 → LU.eval al⁻¹ = 0 ∨ ∃ M : ℕ, 1 ≤ M ∧ al ^ M = 1

structure FrobeniusSemilinearHypotheses (p : ℕ) [Fact p.Prime] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt)
    (Si Fs : Finset k0) (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) : Prop where
  fun_field : B.IsFunField k0 Kt
  galois : IsGalois (RationalBaseField₂ k0 y) Kt
  le : C ≤ K1
  galois1 : IsGalois (RationalBaseField₂ k0 y) K1
  dvd : n ∣ Nat.card k0 - 1
  w_ne : w ≠ 0
  w'_ne : w' ≠ 0
  f_mem : w ^ n ∈ C
  f'_mem : w' ^ n ∈ K1
  dis : ∀ de : Kt ≃ₐ[RationalBaseField₂ k0 y] Kt, de w / w ∈ K1 → ∀ c ∈ C, de c = c
  zero : (0 : k0) ∉ Si
  card : 30 * p ^ 2 ≤ Si.card
  unr : Unr C Si
  sub : Si ⊆ Fs
  onC : SubfieldClauses C Fs (w ^ n)
  onK1 : SubfieldClauses K1 Fs (w' ^ n)
  onF_top : SubfieldClauses (⊤ : IntermediateField (RationalBaseField₂ k0 y) Kt) Fs 1
  div : ∀ v ∈ KummerReductionSourceData.PlacesOverSubfield (K := C) k0, ∀ fC ∈ ElementsEqualTo C (w ^ n), ∃ t : C, v.valuation fC = v.valuation t ^ n
  genus : B.IsGenus k0 C ga
  two : 2 ≤ ga
  sep : ¬ p ∣ Module.finrank (RationalBaseField₂ k0 y) C
  ord : Ord om C Fs n (w ^ n) ga
  hyp : KummerMonomialHypotheses om C K1 Fs Si n (w ^ n) (w' ^ n)
  add : KummerReductionSourceData.IsAdditiveModMaximalIdeal om

def QuotientMembershipStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt)
    (Si Fs : Finset k0) (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p),
    FrobeniusSemilinearHypotheses p k0 Kt y C K1 n w w' Si Fs ga om → ∃ de : Kt ≃ₐ[RationalBaseField₂ k0 y] Kt, w' / de w ∈ K1

end InverseFrobeniusLinearOrders
end G
end PadicSections
