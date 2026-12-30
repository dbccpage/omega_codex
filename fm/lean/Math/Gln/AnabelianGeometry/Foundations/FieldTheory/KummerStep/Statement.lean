import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.DecompositionGroup.Kummer

noncomputable section

namespace PadicSections
namespace G
namespace PrimeIndexKummerExtension

open GenusZeroSpecialisation HR SpecialisationGaussData Polynomial

variable {K : Type} [Field K]

def lin (x : Option (HE.Cl K)) : RatFunc (HE.Cl K) :=
  match x with
  | some c => RatFunc.X - algebraMap (HE.Cl K) (RatFunc (HE.Cl K)) c
  | none => 1

def fP {n : ℕ} (a : Fin n → Option (HE.Cl K)) (m : Fin n → ℕ) : RatFunc (HE.Cl K) :=
  ∏ i, lin (a i) ^ m i

end PrimeIndexKummerExtension

open PrimeIndexKummerExtension GenusZeroSpecialisation HR SpecialisationGaussData Polynomial

def IndexPrimeSubgroupIsCharacterKernel : Prop :=
  ∀ (K : Type) [Field K] (l n : ℕ) (a : Fin n → Option (HE.Cl K)), l.Prime →
    ∀ N : Subgroup (MarkedLineGaloisGroup l a), IsOpen (N : Set (MarkedLineGaloisGroup l a)) → N.Normal → N.index = l →
      ∃ χ : MarkedLineGaloisGroup l a →* Multiplicative (ZMod l), χ.ker = N

def TowerCharacterIsKummer : Prop :=
  ∀ (K : Type) [Field K] (l n : ℕ) (a : Fin n → Option (HE.Cl K)), l.Prime → (l : HE.Cl K) ≠ 0 →
    3 ≤ n → PtNorm a → ∀ ζ : HE.Cl K, IsPrimitiveRoot ζ l →
    ∀ χ : MarkedLineGaloisGroup l a →* Multiplicative (ZMod l), IsOpen (χ.ker : Set (MarkedLineGaloisGroup l a)) →
      ∃ (y : MarkedLineTower l a) (m : Fin n → ℕ), (∀ i, m i < l) ∧
        y ^ l = algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) (fP a m) ∧
        ∀ σ : MarkedLineGaloisGroup l a, σ y = cM l a ζ ^ (Multiplicative.toAdd (χ σ)).val * y

def ReducedKummerPolynomialIrreducible : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → 3 ≤ n → PtNorm a → Good p l u a → ∀ P : Pre l a u, ∀ m : Fin n → ℕ, (∀ i, m i < l) →
      (∃ i, a i ≠ none ∧ m i ≠ 0) →
      ∃ hf : fP a m ∈ P.Ot, Irreducible (X ^ l - C (IsLocalRing.residue P.Ot ⟨_, hf⟩))

def ExistsPrimitiveRootAtGoodPlace : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → Good p l u a → (l : HE.Cl K) ≠ 0 ∧ ∃ ζ : HE.Cl K, IsPrimitiveRoot ζ l

theorem existsKummerGeneratorIrreducible_of (hC : IndexPrimeSubgroupIsCharacterKernel) (hK : TowerCharacterIsKummer) (hI : ReducedKummerPolynomialIrreducible) (hZ : ExistsPrimitiveRootAtGoodPlace) :
    ExistsKummerGeneratorIrreducible := by
  intro K _ p l n a u hl hn ha hu P N hNo hNn hNi
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨hl0, ζ, hζ⟩ := hZ K p l n a u hl hu
  obtain ⟨χ, hχ⟩ := hC K l n a hl N hNo hNn hNi
  have hko : IsOpen (χ.ker : Set (MarkedLineGaloisGroup l a)) := by rw [hχ]; exact hNo
  obtain ⟨y, m, hml, hy, hrel⟩ := hK K l n a hl hl0 hn ha ζ hζ χ hko
  have hζ' : IsPrimitiveRoot (cM l a ζ) l :=
    hζ.map_of_injective (f := (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)).comp
      (algebraMap (HE.Cl K) _)) (RingHom.injective _)
  have hf0 : fP a m ≠ 0 := by
    unfold fP
    refine Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ?_
    unfold lin
    split
    · rw [RatFunc.algebraMap_eq_C]; exact PadicSections.G.RatFuncLinearPrimes.lin_ne_zero _
    · exact one_ne_zero
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hl.ne_zero] at hy
    exact hf0 ((map_eq_zero_iff _ (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)).injective).mp hy.symm)
  obtain ⟨σ, hσ⟩ : ∃ σ, σ ∉ N := by
    by_contra h
    push Not at h
    have : N = ⊤ := eq_top_iff.mpr fun x _ => h x
    rw [this, Subgroup.index_top] at hNi
    exact hl.one_lt.ne hNi
  have hχσ : (Multiplicative.toAdd (χ σ)).val ≠ 0 := by
    intro h0
    apply hσ
    rw [← hχ, MonoidHom.mem_ker]
    have : Multiplicative.toAdd (χ σ) = 0 := (ZMod.val_eq_zero _).mp h0
    exact this
  have hσy : σ y ≠ y := by
    rw [hrel σ]
    intro h
    have h1 : (cM l a ζ ^ (Multiplicative.toAdd (χ σ)).val - 1) * y = 0 := by rw [sub_mul, h]; ring
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hζ'.pow_ne_one_of_pos_of_lt hχσ (ZMod.val_lt _) (sub_eq_zero.mp h2)
    · exact hy0 h2
  have hN : ∀ ν ∈ N, ν y = y := by
    intro ν hν
    rw [hrel ν]
    have : χ ν = 1 := by rw [← MonoidHom.mem_ker, hχ]; exact hν
    rw [this]
    simp
  have hex : ∃ i, a i ≠ none ∧ m i ≠ 0 := by
    by_contra h
    push Not at h
    have hf1 : fP a m = 1 := by
      unfold fP
      refine Finset.prod_eq_one fun i _ => ?_
      by_cases hi : a i = none
      · unfold lin; rw [hi, one_pow]
      · rw [h i hi, pow_zero]
    rw [hf1, map_one] at hy
    obtain ⟨j, -, hj⟩ := hζ'.eq_pow_of_pow_eq_one hy
    apply hσy
    rw [← hj, map_pow]
    congr 1
    exact AlgEquiv.commutes σ _
  obtain ⟨hf, hirr⟩ := hI K p l n a u hl hn ha hu P m hml hex
  exact ⟨y, fP a m, hf, hN, ⟨σ, hσy⟩, hy, hirr⟩

end G
end PadicSections
