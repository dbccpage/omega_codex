import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointsFromCrossedMaps.Statement
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.CharTwo
import Gln.AnabelianGeometry.Foundations.Curves.BoxPrinciple.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.UltrafilterFamilies
import Gln.AnabelianGeometry.Foundations.Curves.MasonInequality.Statement

noncomputable section

namespace PadicSections
namespace G
namespace CrossedMapsToPoints

open GenusZeroPrimeToP Filter

variable {K : Type} [Field K]

def placeBelowCompositum₂ (ka' : Type) [Finite ka'] (u : ValuationSubring (HE.Cl K)) :
    ValuationSubring (ConstantFieldCompositum₃ ka' K) :=
  u.comap (algebraMap (ConstantFieldCompositum₃ ka' K) (HE.Cl K))

def EntriesMemCompositum (ka' : Type) [Finite ka'] {n : ℕ} (z : Fin n → Option (HE.Cl K)) : Prop :=
  ∀ i c, z i = some c → c ∈ ConstantFieldCompositum₃ ka' K

def Match (p : ℕ) {n : ℕ}
    (R : ValuationSubring (HE.Cl K) → ℕ → (Fin n → Option (HR.kF (K := K) p)) → Prop)
    (ka : Fin n × Fin n × Fin n → ℕ → HE.GK K → HE.Cl K) (z : Fin n → Option (HE.Cl K))
    (m D : ℕ) (u : ValuationSubring (HE.Cl K)) : Prop :=
  ∀ d b, R u d b → d ∣ D → ∀ g, HE.Fr p g u D → ∀ x ∈ finiteCuspTriples n,
    u.valuation (ka x D g - xOf z x ^ (p ^ m)) < 1

def IsDivisibilityCofinal (V : Ultrafilter ℕ) : Prop := ∀ m : ℕ, 0 < m → {D : ℕ | 0 < D ∧ m ∣ D} ∈ V

def CofinalUltrafilterExists : Prop := ∃ V : Ultrafilter ℕ, IsDivisibilityCofinal V

def IsGaloisFixedTuple {n : ℕ} (z : Fin n → Option (HE.Cl K)) : Prop := ∀ (g : HE.GK K) i, Option.map (⇑g) (z i) = z i

def LvlOut (p d0 : ℕ) (ka' : Type) [Finite ka'] (S : Set (ValuationSubring K)) {n : ℕ}
    (R : ValuationSubring (HE.Cl K) → ℕ → (Fin n → Option (HR.kF (K := K) p)) → Prop)
    (ka : Fin n × Fin n × Fin n → ℕ → HE.GK K → HE.Cl K) (V : Ultrafilter ℕ) : Prop :=
  ∃ de : ℝ, 0 < de ∧
  let dense := fun (z : Fin n → Option (HE.Cl K)) (m D : ℕ) =>
    ∃ X : Finset (ValuationSubring (ConstantFieldCompositum₃ ka' K)), de * (p : ℝ) ^ D ≤ X.card ∧ ∀ v ∈ X, v ≠ ⊤ ∧
      ∀ u, placeBelowCompositum₂ ka' u = v → HE.below u ∉ S → (∃ d, HE.DegIs p u d ∧ d ∣ D) ∧ Match p R ka z m D u
  (∀ᶠ D in (V : Filter ℕ), d0 ∣ D ∧ ∃ z : Fin n → Option (HE.Cl K), HR.PtNorm z ∧
      (∀ i c, z i = some c → c ∈ HE.kSet (K := K) p) ∧ ∃ m, dense z m D) ∨
  ∃ z : Fin n → Option (HE.Cl K), HR.PtNorm z ∧ EntriesMemCompositum ka' z ∧
    (∃ i c, z i = some c ∧ c ∉ HE.kSet (K := K) p) ∧ ∀ᶠ D in (V : Filter ℕ), d0 ∣ D ∧ ∃ m, dense z m D

def GlobalCrossedMapCoboundaryForm (p d0 : ℕ) (ka' : Type) [Finite ka'] (S : Set (ValuationSubring K)) {n : ℕ}
    (R : ValuationSubring (HE.Cl K) → ℕ → (Fin n → Option (HR.kF (K := K) p)) → Prop)
    (ka : Fin n × Fin n × Fin n → ℕ → HE.GK K → HE.Cl K) (V : Ultrafilter ℕ)
    (z : Fin n → Option (HE.Cl K)) (be : ℕ → ℕ) : Prop :=
  HR.PtNorm z ∧ EntriesMemCompositum ka' z ∧ (∀ D D', 0 < D → 0 < D' → d0 ∣ D → D ∣ D' → be D' % D = be D % D) ∧
    (∀ x ∈ finiteCuspTriples n, ∀ D : ℕ, 0 < D → d0 ∣ D → ∀ g, FixesConstants₂ p g → ∀ w : HE.Cl K,
      w ^ (p ^ D - 1) = xOf z x → ka x D g = (g w / w) ^ (p ^ be D)) ∧
    ∀ᶠ D in (V : Filter ℕ), ∃ u ∈ closurePlacesOffSet S, (∃ d b, R u d b ∧ d ∣ D) ∧
      (∀ x ∈ finiteCuspTriples n, u.valuation (xOf z x) = 1) ∧ Match p R ka z (be D) D u


def CrossedMapConstantOnFrobenius : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka' K : Type) [Field ka'] [Finite ka'] [CharP ka' p] [Field K] [Algebra ka' K],
    B.IsFunField ka' K → ∀ D : ℕ, 0 < D → ∀ c : HE.GK K → HE.Cl K, (∀ g, c g ^ (p ^ D - 1) = 1) →
    (∀ g h, c (g * h) = c g * g (c h)) → (∀ g, FixesConstants₂ p g → c g = 1) →
    ∃ ga : ka', ga ≠ 0 ∧ ∀ (u : ValuationSubring (HE.Cl K)) (g : HE.GK K), HE.Fr p g u D →
      c g = algebraMap K (HE.Cl K) (algebraMap ka' K ga)

def LevelTuplesExist : Prop :=
  UltrafilterFamiliesMonomial → GenusZeroPrimeToP.MasonTupleFiniteness →
  ∀ (p n : ℕ), p.Prime → 3 ≤ n →
  ∀ (ka' K : Type) [Field ka'] [Finite ka'] [CharP ka' p] [Field K] [Algebra ka' K], B.IsFunField ka' K →
  ∀ (S : Set (ValuationSubring K)), S.Finite →
  ∀ (R : ValuationSubring (HE.Cl K) → ℕ → (Fin n → Option (HR.kF (K := K) p)) → Prop),
    (∀ u d b, R u d b → HE.DegIs p u d ∧ HR.PtNorm b ∧
      ∀ i, Option.map (fun x => x ^ (p ^ d)) (b i) = b i) →
    (∀ u ∈ closurePlacesOffSet S, ∃ d b, R u d b) →
  ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, R u0 d0 b0 → ∀ ka, KSk p S R u0 d0 b0 ka →
    SUnitKummerForm p d0 S ka' ka →
    ∀ V : Ultrafilter ℕ, IsDivisibilityCofinal V → LvlOut p d0 ka' S R ka V

def CrossedMapLimitStatement : Prop :=
  DirichletBoxPowerProductBound →
  ∀ (p n : ℕ), p.Prime → 3 ≤ n →
  ∀ (ka' K : Type) [Field ka'] [Finite ka'] [CharP ka' p] [Field K] [Algebra ka' K], B.IsFunField ka' K →
  ∀ (S : Set (ValuationSubring K)), S.Finite →
  ∀ (R : ValuationSubring (HE.Cl K) → ℕ → (Fin n → Option (HR.kF (K := K) p)) → Prop),
    (∀ u d b, R u d b → HE.DegIs p u d ∧ HR.PtNorm b ∧
      ∀ i, Option.map (fun x => x ^ (p ^ d)) (b i) = b i) →
    (∀ u ∈ closurePlacesOffSet S, ∃ d b, R u d b) →
  ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, R u0 d0 b0 → ∀ ka, KSk p S R u0 d0 b0 ka →
    SUnitKummerForm p d0 S ka' ka →
    ∀ V : Ultrafilter ℕ, IsDivisibilityCofinal V → LvlOut p d0 ka' S R ka V → ∃ z be, GlobalCrossedMapCoboundaryForm p d0 ka' S R ka V z be

def LimitTupleGaloisFixed : Prop :=
  CrossedMapConstantOnFrobenius →
  ∀ (p n : ℕ), p.Prime → 3 ≤ n →
  ∀ (ka' K : Type) [Field ka'] [Finite ka'] [CharP ka' p] [Field K] [Algebra ka' K], B.IsFunField ka' K →
  ∀ (S : Set (ValuationSubring K)), S.Finite →
  ∀ (R : ValuationSubring (HE.Cl K) → ℕ → (Fin n → Option (HR.kF (K := K) p)) → Prop),
    (∀ u d b, R u d b → HE.DegIs p u d ∧ HR.PtNorm b ∧
      ∀ i, Option.map (fun x => x ^ (p ^ d)) (b i) = b i) →
    (∀ u ∈ closurePlacesOffSet S, ∃ d b, R u d b) →
  ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, R u0 d0 b0 → ∀ ka, KSk p S R u0 d0 b0 ka →
    SUnitKummerForm p d0 S ka' ka →
    ∀ V : Ultrafilter ℕ, IsDivisibilityCofinal V → ∀ z be, GlobalCrossedMapCoboundaryForm p d0 ka' S R ka V z be → IsGaloisFixedTuple z

def ConstantsStatement : Prop :=
  CrossedMapConstantOnFrobenius →
  ∀ (p n : ℕ), p.Prime → 3 ≤ n →
  ∀ (ka' K : Type) [Field ka'] [Finite ka'] [CharP ka' p] [Field K] [Algebra ka' K], B.IsFunField ka' K →
  ∀ (S : Set (ValuationSubring K)), S.Finite →
  ∀ (R : ValuationSubring (HE.Cl K) → ℕ → (Fin n → Option (HR.kF (K := K) p)) → Prop),
    (∀ u d b, R u d b → HE.DegIs p u d ∧ HR.PtNorm b ∧
      ∀ i, Option.map (fun x => x ^ (p ^ d)) (b i) = b i) →
    (∀ u ∈ closurePlacesOffSet S, ∃ d b, R u d b) →
  ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, R u0 d0 b0 → ∀ ka, KSk p S R u0 d0 b0 ka →
    SUnitKummerForm p d0 S ka' ka →
    ∀ V : Ultrafilter ℕ, IsDivisibilityCofinal V → ∀ z be, GlobalCrossedMapCoboundaryForm p d0 ka' S R ka V z be → IsGaloisFixedTuple z →
      ∀ x ∈ finiteCuspTriples n, ∀ D : ℕ, 0 < D → d0 ∣ D → ∃ y w₀ : HE.Cl K, y ≠ 0 ∧ (∀ g, FixesConstantsOfDegree p D g → g y = y) ∧
        w₀ ^ (p ^ D - 1) = xOf z x ^ (p ^ be D) * y ^ (p ^ D - 1) ∧ ∀ g : HE.GK K, ka x D g = g w₀ / w₀

def FixedTupleReduction : Prop :=
  ∀ (p n : ℕ), p.Prime → 3 ≤ n →
  ∀ (ka' K : Type) [Field ka'] [Finite ka'] [CharP ka' p] [Field K] [Algebra ka' K], B.IsFunField ka' K →
  ∀ (S : Set (ValuationSubring K)), S.Finite →
  ∀ (R : ValuationSubring (HE.Cl K) → ℕ → (Fin n → Option (HR.kF (K := K) p)) → Prop),
    (∀ u d b, R u d b → HE.DegIs p u d ∧ HR.PtNorm b ∧
      ∀ i, Option.map (fun x => x ^ (p ^ d)) (b i) = b i) →
    (∀ u ∈ closurePlacesOffSet S, ∃ d b, R u d b) →
  ∀ u0 ∈ closurePlacesOffSet S, ∀ d0 b0, R u0 d0 b0 → ∀ ka, KSk p S R u0 d0 b0 ka →
    SUnitKummerForm p d0 S ka' ka →
    ∀ z, HR.PtNorm z → IsGaloisFixedTuple z → CrossedMapKummerForm p d0 ka z → PointsForRelation p S R z

end CrossedMapsToPoints
end G
end PadicSections
