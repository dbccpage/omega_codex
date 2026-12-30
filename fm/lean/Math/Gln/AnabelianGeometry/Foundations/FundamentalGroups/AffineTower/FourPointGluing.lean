import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AffineTower.DifferenceCorrespondence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.Statements

noncomputable section

namespace PadicSections
namespace G
namespace Add

def muF {F' : Type} [Field F'] [DecidableEq F'] (b b' : F') : Option F' → Option F'
  | none => some 1
  | some t => if t = b' then none else some ((t - b) / (t - b'))

end Add

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap CapF

def FourPointsExtend : Prop :=
  ∀ p : ℕ, p.Prime → ∃ (n : ℕ) (hn : 3 ≤ n) (C : ℕ), ∀ (F' : Type) [Field F'] [Finite F'] [CharP F' p],
    C ≤ Nat.card F' → ∀ t : Fin 4 → F', Function.Injective t → (∀ i, t i ≠ 0) →
    ∃ (a : Fin n → F') (b : Fin n → Option F') (x : Fin 3 → F'), ∀ v v', Add.K4Edge v v' →
      Add.GoodAll (Function.update a ⟨2, by omega⟩ (Sum.elim x t v))
        (Function.update b ⟨2, by omega⟩ (some (Sum.elim x t v')))

def PartnerFitUnique : Prop :=
  ∀ (p : ℕ) (K : Type) [Field K] [CharP K p] (F' : Type) [Field F'] (ι : F' →+* kF (K := K) p)
    (si : kF (K := K) p →+* kF (K := K) p) (kp : Option F' → HE.Cl K) (Sg Sg' : Set (Option F')) (Z Z' : HE.Cl K)
    (ep ep' : ℤ), p.Prime → Add.Fit (p := p) ι si kp Sg Z ep → Add.Fit (p := p) ι si kp Sg' Z' ep' →
    some 0 ∈ Sg → none ∈ Sg → some 1 ∈ Sg → some 0 ∈ Sg' → none ∈ Sg' → some 1 ∈ Sg' → Z = Z' ∧ ep = ep'

def PartnerFitOfMobiusFit : Prop :=
  ∀ (p : ℕ) (K : Type) [Field K] (F' : Type) [Field F'] [DecidableEq F'] (ι : F' →+* kF (K := K) p)
    (si : kF (K := K) p →+* kF (K := K) p) (kp kq : Option F' → HE.Cl K) (b b' : F') (Sg : Set (Option F'))
    (Z' : HE.Cl K) (ep : ℤ), p.Prime → b ≠ b' → (∀ x, kp x ≠ 0) → (∀ x, kq x ≠ 0) →
    (∀ x, Add.Sim (p := p) (kq (Add.muF b b' x)) (kp x / kp (some b'))) → some b' ∉ Sg →
    Add.Fit (p := p) ι si kq (Add.muF b b' '' Sg) Z' ep →
    Add.Fit (p := p) ι si kp Sg (((si (ι b') : HE.Cl K) * Z' - (si (ι b) : HE.Cl K)) / (Z' - 1)) ep

def PartnersFourPointFit : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S → 1 ≤ n → Add.HasPrimeRoots (K := K) (p := p) S T →
  ∀ (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    Add.IsOpenGaloisMap (K := K) (p := p) om F0 S0 →
  ∃ C : ℕ, ∀ (F' : Type) [Field F'] [Finite F'] (ι : F' →+* kF (K := K) p), C ≤ Nat.card F' →
    ∀ z : T, z ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) → (∀ t : F', IsUnitOffCusps₂ (K := K) (p := p) S T (z - constantsToIntermediateField (K := K) (p := p) T (ι t))) →
    ∀ si kq, Add.KummerPartnerFamily (K := K) (p := p) om ι si z kq → ∀ t : Fin 4 → F', Function.Injective t → (∀ i, t i ≠ 0) →
    ∃ (Z : HE.Cl K) (ep : ℤ), Add.Fit (p := p) ι si kq (Set.range (some ∘ t)) Z ep

def MobiusPartners : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S → 1 ≤ n → Add.HasPrimeRoots (K := K) (p := p) S T →
  ∀ (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    Add.IsOpenGaloisMap (K := K) (p := p) om F0 S0 →
  ∀ (F' : Type) [Field F'] [Finite F'] [DecidableEq F'] (ι : F' →+* kF (K := K) p) (s : T), s ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) →
    (∀ t : F', IsUnitOffCusps₂ (K := K) (p := p) S T (s - constantsToIntermediateField (K := K) (p := p) T (ι t))) → ∀ si kp, Add.KummerPartnerFamily (K := K) (p := p) om ι si s kp →
    ∀ b b' : F', b ≠ b' →
    (s - constantsToIntermediateField (K := K) (p := p) T (ι b)) / (s - constantsToIntermediateField (K := K) (p := p) T (ι b')) ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) ∧
    (∀ t : F', IsUnitOffCusps₂ (K := K) (p := p) S T ((s - constantsToIntermediateField (K := K) (p := p) T (ι b)) / (s - constantsToIntermediateField (K := K) (p := p) T (ι b')) - constantsToIntermediateField (K := K) (p := p) T (ι t))) ∧
    ∃ kq, Add.KummerPartnerFamily (K := K) (p := p) om ι si ((s - constantsToIntermediateField (K := K) (p := p) T (ι b)) / (s - constantsToIntermediateField (K := K) (p := p) T (ι b'))) kq ∧
      ∀ x, Add.Sim (p := p) (kq (Add.muF b b' x)) (kp x / kp (some b'))


def PartnersArePowersReduction : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S → 1 ≤ n → Add.HasPrimeRoots (K := K) (p := p) S T →
  ∀ (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    Add.IsOpenGaloisMap (K := K) (p := p) om F0 S0 →
  ∀ [Fact p.Prime], ∀ (F' : Type) [Field F'] [Finite F'] (ι : F' →+* kF (K := K) p) (nn : ℕ) (a : Fin nn → F') (b : Fin nn → Option F'),
    Add.GoodAll a b → ∀ z : T, z ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) → (∀ i, IsUnitOffCusps₂ (K := K) (p := p) S T (z - constantsToIntermediateField (K := K) (p := p) T (ι (a i)))) →
    (∀ i t, b i = some t → IsUnitOffCusps₂ (K := K) (p := p) S T (z - constantsToIntermediateField (K := K) (p := p) T (ι t))) →
    ∀ (si : kF (K := K) p →+* kF (K := K) p) (h : Fin nn → HE.Cl K),
      (∀ i, Add.CompatibleRootsCondition (K := K) (p := p) om si (Add.ioT (K := K) ι z (some (a i)) / Add.ioT (K := K) ι z (b i)) (h i)) →
    ∃ (k0 : Type) (_ : Field k0) (_ : Finite k0) (_ : CharP k0 p) (jk : F' →+* k0) (K1 : Type) (_ : Field K1)
      (_ : Algebra k0 K1) (y : K1) (Fs : Finset k0) (th : K1) (h1 : Fin nn → K1) (s : ℕ),
      AddL.MonomialFormHypotheses p (fun i => jk (a i)) (fun i => (b i).map jk) y Fs th h1 s ∧
      (AddL.ValOut (fun i => jk (a i)) (fun i => (b i).map jk) h1 →
        ∃ (Z : HE.Cl K) (ep : ℤ), Z ∉ kF (K := K) p ∧ (ep = 1 ∨ ep = -1) ∧ ∀ j : Fin nn, ((j : ℕ) = 1 ∨ (j : ℕ) = 2) →
      Add.Sim (p := p) (h j) ((Add.differenceLinearForm ι si Z (some (a j)) / Add.differenceLinearForm ι si Z (b j)) ^ ep))

theorem partnersArePowers_of_reduction (hR : PartnersArePowersReduction) (hL : MonomialFormOfHypotheses) : PartnersArePowers := by
  intro p l g ka K _ _ _ _ _ L A _ _ _ _ L0 _ _ _ _ n S T hC hn hRt om F0 S0 hO F' _ _ ι nn a b hG z hz hU1 hU2 si h hK
  have : Fact p.Prime := ⟨hC.pPrime⟩
  obtain ⟨k0, _, _, _, jk, K1, _, _, y, Fs, th, h1, s, hP, hV⟩ :=
    hR p l g ka K L A L0 n S T hC hn hRt om F0 S0 hO F' ι nn a b hG z hz hU1 hU2 si h hK
  exact hV (hL p k0 nn _ _ K1 y Fs th h1 s hP)

end G
end PadicSections
