import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.RescalingDefs

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

variable {K : Type} [Field K]

def SrcAx0 (p : ℕ) (X : Src K) : Prop :=
  Finite X.k ∧ CharP X.k p ∧ X.c ≠ 0 ∧ X.c ≠ 1 ∧
  X.S.Finite ∧ X.S.Nonempty ∧ X.S ⊆ PlacesOverSubfield (K := K) X.k ∧
  (∀ i, X.h i ≠ 0 ∧ ∀ v ∈ PlacesOverSubfield (K := K) X.k, v ∉ X.S → v.valuation (X.h i) = 1) ∧
  (∀ w, X.cw w ≠ 0) ∧
  (∀ j m n, 1 ≤ n → m ∣ n → ZMod.cast (X.la j n) = X.la j m) ∧
  (∀ i w m n, 1 ≤ n → m ∣ n → ZMod.cast (X.s i w n) = X.s i w m)

def KummerSourceExtension : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (F : Type) [Field F] [Finite F] [CharP F p] (c : F),
    (∀ i, 1 ≤ i → i < p → c ^ (p ^ i) ≠ c) →
  ∀ (ka K' : Type) [Field ka] [Finite ka] [Field K'] [Algebra ka K'] [Algebra F K'],
    B.IsFunField ka K' → ∀ (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) j, KummerReductionHypotheses p c th j →
    ∀ (K2 : IntermediateField K' (Cl K')) (X : Src K2), SrcAx0 p X → Far X → Ind X →
      KummerClassPullback th j K2 X → ∀ (K3 : IntermediateField K' (Cl K')) (hle : K2 ≤ K3),
      FiniteDimensional K' K3 → ∀ T : Set (ValuationSubring K3), T.Finite → (∀ v ∈ T, v ≠ ⊤) →
      ∃ (X3 : Src K3) (f : ℕ), 1 ≤ f ∧ qq X3 = qq X ^ f ∧ SrcAx p X3 ∧ Far X3 ∧ Ind X3 ∧
        KummerClassPullback th j K3 X3 ∧ ∃ (hJ : X3.J = X.J) (ht : X3.t = X.t),
        X3.S = {v | v ≠ ⊤ ∧ v.comap (IntermediateField.inclusion hle).toRingHom ∈ X.S} ∪ T ∧
        (∀ (jj : Fin X3.J) (w : Fin 3), ((X3.h (Sum.inl (jj, w)) : K3) : Cl K') =
          ((X.h (Sum.inl (Fin.cast hJ jj, w)) : K2) : Cl K') ^ (qq X ^ (X.la (Fin.cast hJ jj) f).val)) ∧
        ∀ i : Fin X3.t, ((X3.h (Sum.inr i) : K3) : Cl K') = ((X.h (Sum.inr (Fin.cast ht i)) : K2) : Cl K')

def RescalingFarExplicitShift : Prop :=
  ∀ (q : ℕ), 2 ≤ q → ∀ (f : ℕ), 1 ≤ f → ∀ (J : ℕ) (la : Fin J → (n : ℕ) → ZMod n),
    (∀ j m n, 1 ≤ n → m ∣ n → ZMod.cast (la j n) = la j m) → ExponentsPairwiseFar la →
    ∃ la' : Fin J → (n : ℕ) → ZMod n,
      (∀ j m n, 1 ≤ n → m ∣ n → ZMod.cast (la' j n) = la' j m) ∧ ExponentsPairwiseFar la' ∧
      ∀ j n, 1 ≤ n →
        ((q : ZMod ((q ^ f) ^ n - 1)) ^ (la j (f * n)).val =
          ((q ^ f : ℕ) : ZMod ((q ^ f) ^ n - 1)) ^ (la' j n).val * (q : ZMod ((q ^ f) ^ n - 1)) ^ (la j f).val)

def RadicalCoverSourceBase : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (F : Type) [Field F] [Finite F] [CharP F p] (c : F),
    (∀ i, 1 ≤ i → i < p → c ^ (p ^ i) ≠ c) →
  ∀ (ka K' : Type) [Field ka] [Finite ka] [Field K'] [Algebra ka K'] [Algebra F K'],
    B.IsFunField ka K' → ∀ (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) j, KummerReductionHypotheses p c th j →
    ∀ D : SUnitKummerData ka K', IsSUnitKummerData th j D → ∀ A : AdaptedBasisData (Nat.card ka) D.r, IsAdaptedBasis p (Nat.card ka) D.e A →
    ∃ (K2 : IntermediateField K' (Cl K')) (X : Src K2), FiniteDimensional K' K2 ∧
      SrcAx0 p X ∧ Far X ∧ Ind X ∧ KummerClassPullback th j K2 X

theorem radicalCoverSource_of (h0 : RadicalCoverSourceBase) (hE : KummerSourceExtension) : RadicalCoverSource := by
  intro p hp F _ _ _ c hc ka K' _ _ _ _ _ hK th j hI D hD A hA
  obtain ⟨K2, X, hfd, hX, hF, hN, hk⟩ := h0 p hp F c hc ka K' hK th j hI D hD A hA
  obtain ⟨X3, -, -, -, hX3, hF3, hN3, hk3, -⟩ :=
    hE p hp F c hc ka K' hK th j hI K2 X hX hF hN hk K2 le_rfl hfd ∅ Set.finite_empty (by simp)
  exact ⟨K2, X3, hX3, hF3, hN3, hk3⟩

end KummerReductionSourceData
end G
end PadicSections
