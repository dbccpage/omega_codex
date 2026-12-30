import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AffineTower.OpenMaps
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Add

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap CapF

variable {K : Type} [Field K] {p : ℕ}

def Sim (u v : HE.Cl K) : Prop :=
  ∃ c : kF (K := K) p, c ≠ 0 ∧ u = (c : HE.Cl K) * v

def differenceLinearForm {F' : Type} [Field F'] (ι : F' →+* kF (K := K) p) (si : kF (K := K) p →+* kF (K := K) p) (Z : HE.Cl K) :
    Option F' → HE.Cl K
  | some t => Z - (si (ι t) : HE.Cl K)
  | none => 1

def Fit {F' : Type} [Field F'] (ι : F' →+* kF (K := K) p) (si : kF (K := K) p →+* kF (K := K) p)
    (kp : Option F' → HE.Cl K) (Sg : Set (Option F')) (Z : HE.Cl K) (ep : ℤ) : Prop :=
  Z ∉ kF (K := K) p ∧ (ep = 1 ∨ ep = -1) ∧ ∀ x ∈ Sg, ∀ x' ∈ Sg,
    Sim (p := p) (kp x / kp x') ((differenceLinearForm ι si Z x / differenceLinearForm ι si Z x') ^ ep)

variable {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
  {L0 : Type} [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] {T : IntermediateField L A}

def KummerPartnerFamily (om : HE.GK K →* TowerAutomorphismGroup L0 T) {F' : Type} [Field F'] (ι : F' →+* kF (K := K) p)
    (si : kF (K := K) p →+* kF (K := K) p) (s : T) (kp : Option F' → HE.Cl K) : Prop :=
  kp none = 1 ∧ ∀ t : F', CompatibleRootsCondition (K := K) (p := p) om si (s - constantsToIntermediateField (K := K) (p := p) T (ι t)) (kp (some t))

end Add

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap CapF

def DifferencePartnerChoice : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S → 1 ≤ n → Add.HasPrimeRoots (K := K) (p := p) S T →
  ∀ (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    Add.IsOpenGaloisMap (K := K) (p := p) om F0 S0 →
  ∀ g0 : T, g0 ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) → IsUnitOffCusps₂ (K := K) (p := p) S T g0 → IsUnitOffCusps₂ (K := K) (p := p) S T (1 - g0) → ∀ C m0 : ℕ, 1 ≤ m0 →
    ∃ (F' : Type) (_ : Field F') (_ : Finite F') (ι : F' →+* kF (K := K) p) (m : ℕ) (s : T), 1 ≤ m ∧ Nat.card F' = p ^ m ∧
      C ≤ Nat.card F' ∧ m0 ∣ m ∧ (∃ c : F', ∀ i, 1 ≤ i → i < p → c ^ (p ^ i) ≠ c) ∧ s ^ (p ^ m - 1) = g0 ∧ s ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) ∧
      ∀ t : F', IsUnitOffCusps₂ (K := K) (p := p) S T (s - constantsToIntermediateField (K := K) (p := p) T (ι t))

def DifferencePartnerFits : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S → 1 ≤ n → Add.HasPrimeRoots (K := K) (p := p) S T →
  ∀ (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    Add.IsOpenGaloisMap (K := K) (p := p) om F0 S0 →
  ∀ (F' : Type) [Field F'] [Finite F'] (ι : F' →+* kF (K := K) p) (m : ℕ), 1 ≤ m → Nat.card F' = p ^ m →
  ∀ s : T, s ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) → (∀ t : F', IsUnitOffCusps₂ (K := K) (p := p) S T (s - constantsToIntermediateField (K := K) (p := p) T (ι t))) → (∃ c : F', ∀ i, 1 ≤ i → i < p → c ^ (p ^ i) ≠ c) →
    ∃ (si : kF (K := K) p →+* kF (K := K) p) (kp : Option F' → HE.Cl K), Add.KummerPartnerFamily (K := K) (p := p) om ι si s kp

def PartnersGlobalFit : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S → 1 ≤ n → Add.HasPrimeRoots (K := K) (p := p) S T →
  ∀ (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    Add.IsOpenGaloisMap (K := K) (p := p) om F0 S0 →
  ∃ C : ℕ, ∀ (F' : Type) [Field F'] [Finite F'] (ι : F' →+* kF (K := K) p) (m : ℕ), 1 ≤ m → Nat.card F' = p ^ m →C ≤ Nat.card F' →
    ∀ s : T, s ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) → (∀ t : F', IsUnitOffCusps₂ (K := K) (p := p) S T (s - constantsToIntermediateField (K := K) (p := p) T (ι t))) → ∀ si kp, Add.KummerPartnerFamily (K := K) (p := p) om ι si s kp →
    ∃ (Z : HE.Cl K) (ep : ℤ), Add.Fit (p := p) ι si kp Set.univ Z ep

def PartnerFitLargeFiniteField : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S → 1 ≤ n → Add.HasPrimeRoots (K := K) (p := p) S T →
  ∀ (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    Add.IsOpenGaloisMap (K := K) (p := p) om F0 S0 →
  ∀ g0 : T, g0 ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) → IsUnitOffCusps₂ (K := K) (p := p) S T g0 → IsUnitOffCusps₂ (K := K) (p := p) S T (1 - g0) → ∃ C m0 : ℕ, 1 ≤ m0 ∧
  ∀ (F' : Type) [Field F'] [Finite F'] (ι : F' →+* kF (K := K) p) (m : ℕ), 1 ≤ m → Nat.card F' = p ^ m →
    C ≤ Nat.card F' → m0 ∣ m → ∀ s : T, s ^ (p ^ m - 1) = g0 → (∀ t : F', IsUnitOffCusps₂ (K := K) (p := p) S T (s - constantsToIntermediateField (K := K) (p := p) T (ι t))) →
    ∀ si kp, Add.KummerPartnerFamily (K := K) (p := p) om ι si s kp → ∀ Z ep, Add.Fit (p := p) ι si kp Set.univ Z ep →
    ∃ (y : HE.Cl K) (c' : kF (K := K) p), c' ≠ 0 ∧ Add.CompatibleRootsCondition (K := K) (p := p) om si g0 y ∧ Add.CompatibleRootsCondition (K := K) (p := p) om si (1 - g0) ((c' : HE.Cl K) * (1 - y))

def PartnersAdditiveOfFit : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S → 1 ≤ n → Add.HasPrimeRoots (K := K) (p := p) S T →
  ∀ (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    Add.IsOpenGaloisMap (K := K) (p := p) om F0 S0 →
  ∀ g0 : T, g0 ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) → IsUnitOffCusps₂ (K := K) (p := p) S T g0 → IsUnitOffCusps₂ (K := K) (p := p) S T (1 - g0) →
    ∀ (si : kF (K := K) p →+* kF (K := K) p) (y : HE.Cl K) (c' : kF (K := K) p), c' ≠ 0 → Add.CompatibleRootsCondition (K := K) (p := p) om si g0 y → Add.CompatibleRootsCondition (K := K) (p := p) om si (1 - g0) ((c' : HE.Cl K) * (1 - y)) →
    ∀ (si2 : kF (K := K) p →+* kF (K := K) p) (y2 : HE.Cl K) (c2 : kF (K := K) p), c2 ≠ 0 → Add.CompatibleRootsCondition (K := K) (p := p) om si2 (1 - g0) y2 →
      Add.CompatibleRootsCondition (K := K) (p := p) om si2 (1 - (1 - g0)) ((c2 : HE.Cl K) * (1 - y2)) →
    Add.AddOut (K := K) (p := p) om g0

theorem unitEquationKummerPartners_of_partnerFits (hP : DifferencePartnerChoice) (h6 : DifferencePartnerFits) (hA : PartnersGlobalFit) (h1 : PartnerFitLargeFiniteField) (h2 : PartnersAdditiveOfFit) :
    UnitEquationKummerPartners := by
  intro p l g ka K _ _ _ _ _ L A _ _ _ _ L0 _ _ _ _ n S T hC hn hRt om F0 S0 hO g0 hg hU1 hU2
  obtain ⟨C, hCA⟩ := hA p l g ka K L A L0 n S T hC hn hRt om F0 S0 hO
  have chain : ∀ x : T, x ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) → IsUnitOffCusps₂ (K := K) (p := p) S T x →
      IsUnitOffCusps₂ (K := K) (p := p) S T (1 - x) → ∃ (si : kF (K := K) p →+* kF (K := K) p) (y : HE.Cl K)
        (c' : kF (K := K) p), c' ≠ 0 ∧ Add.CompatibleRootsCondition (K := K) (p := p) om si x y ∧
        Add.CompatibleRootsCondition (K := K) (p := p) om si (1 - x) ((c' : HE.Cl K) * (1 - y)) := by
    intro x hx hx1 hx2
    obtain ⟨C1, m0, hm0, hE⟩ := h1 p l g ka K L A L0 n S T hC hn hRt om F0 S0 hO x hx hx1 hx2
    obtain ⟨F', _, _, ι, m, s, hm, hcard, hCc, hdv, hc, hs, hsk, hUs⟩ :=
      hP p l g ka K L A L0 n S T hC hn hRt om F0 S0 hO x hx hx1 hx2 (max C C1) m0 hm0
    obtain ⟨si, kp, hK⟩ := h6 p l g ka K L A L0 n S T hC hn hRt om F0 S0 hO F' ι m hm hcard s hsk hUs hc
    obtain ⟨Z, ep, hF⟩ := hCA F' ι m hm hcard (le_trans (le_max_left _ _) hCc) s hsk hUs si kp hK
    exact ⟨si, hE F' ι m hm hcard (le_trans (le_max_right _ _) hCc) hdv s hs hUs si kp hK Z ep hF⟩
  have hg' : (1 - g0) ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) := by
    rintro ⟨c, hc⟩
    exact hg ⟨1 - c, by rw [map_sub, map_one, hc, sub_sub_cancel]⟩
  have hU3 : IsUnitOffCusps₂ (K := K) (p := p) S T (1 - (1 - g0)) := by rw [sub_sub_cancel]; exact hU1
  obtain ⟨si, y, c', hc', hk1, hk2⟩ := chain g0 hg hU1 hU2
  obtain ⟨si2, y2, c2, hc2, hk3, hk4⟩ := chain (1 - g0) hg' hU2 hU3
  exact h2 p l g ka K L A L0 n S T hC hn hRt om F0 S0 hO g0 hg hU1 hU2 si y c' hc' hk1 hk2 si2 y2 c2 hc2 hk3 hk4


namespace Add
open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap CapF

def K4Edge : Fin 3 ⊕ Fin 4 → Fin 3 ⊕ Fin 4 → Prop
  | Sum.inl i, Sum.inl j => i < j
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, _ => False

def GoodAll {F' : Type} [Field F'] {nn : ℕ} (a : Fin nn → F') (b : Fin nn → Option F') : Prop :=
  ∀ (k0 : Type) [Field k0] [Finite k0] (j : F' →+* k0), AddL.Good (fun i => j (a i)) (fun i => (b i).map j)

variable {K : Type} [Field K] {p : ℕ} {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]

def ioT {F' : Type} [Field F'] (ι : F' →+* kF (K := K) p) {T : IntermediateField L A} (z : T) : Option F' → T
  | some t => z - constantsToIntermediateField (K := K) (p := p) T (ι t)
  | none => 1

end Add

def EdgeDifferencesOneMap : Prop :=
  ∀ (k : Type) (u : Fin 3 ⊕ Fin 4 → (k →₀ ℤ)),
    (∀ x x', Add.K4Edge x x' → ∃ al be : k, al ≠ be ∧ u x - u x' = Finsupp.single al 1 - Finsupp.single be 1) →
    ∃ (ph : Fin 3 ⊕ Fin 4 → k) (ep : ℤ), (ep = 1 ∨ ep = -1) ∧
      ∀ x x', u x - u x' = ep • (Finsupp.single (ph x) 1 - Finsupp.single (ph x') 1)

def PartnersArePowers : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (L0 : Type) [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] (n : ℕ)
    (S : Fin n → HPlace (kF (K := K) p) L) (T : IntermediateField L A),
    CapSet (K := K) (p := p) L0 T l g ka S → 1 ≤ n → Add.HasPrimeRoots (K := K) (p := p) S T →
  ∀ (om : HE.GK K →* TowerAutomorphismGroup L0 T) (F0 : Subgroup (TowerAutomorphismGroup L0 T)) (S0 : Set (ValuationSubring K)),
    Add.IsOpenGaloisMap (K := K) (p := p) om F0 S0 →
  ∀ (F' : Type) [Field F'] [Finite F'] (ι : F' →+* kF (K := K) p) (nn : ℕ) (a : Fin nn → F') (b : Fin nn → Option F'),
    Add.GoodAll a b → ∀ z : T, z ∉ Set.range (constantsToIntermediateField (K := K) (p := p) T) → (∀ i, IsUnitOffCusps₂ (K := K) (p := p) S T (z - constantsToIntermediateField (K := K) (p := p) T (ι (a i)))) →
    (∀ i t, b i = some t → IsUnitOffCusps₂ (K := K) (p := p) S T (z - constantsToIntermediateField (K := K) (p := p) T (ι t))) →
    ∀ (si : kF (K := K) p →+* kF (K := K) p) (h : Fin nn → HE.Cl K),
      (∀ i, Add.CompatibleRootsCondition (K := K) (p := p) om si (Add.ioT (K := K) ι z (some (a i)) / Add.ioT (K := K) ι z (b i)) (h i)) →
    ∃ (Z : HE.Cl K) (ep : ℤ), Z ∉ kF (K := K) p ∧ (ep = 1 ∨ ep = -1) ∧ ∀ j : Fin nn, ((j : ℕ) = 1 ∨ (j : ℕ) = 2) →
      Add.Sim (p := p) (h j) ((Add.differenceLinearForm ι si Z (some (a j)) / Add.differenceLinearForm ι si Z (b j)) ^ ep)

end G
end PadicSections
