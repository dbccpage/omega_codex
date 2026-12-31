import Gln.ArtinConjecture.AllFieldsProofs.Statements.MainTheorem.Defs

set_option autoImplicit false

open scoped NumberField
open NumberField DworkFamily.St
open LocalCorrespondence (lf)

noncomputable section
namespace ArtinAllFieldsProofs.Top

def ReduceA : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (K : Fld) [NumberField K] (N : ℕ) (r : Rep p N),
    IsRep K r → ∃ K₁ : Fld, GalExt K K₁ ∧ (SolRed K r → SolExt K K₁) ∧ ProPImageFieldHypothesis K₁ r

def ReduceB : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K K₁ : Fld) (N : ℕ) (r : Rep p N), IsRep K r → GalExt K K₁ → HasProPImage K₁ r →
    ∃ K₂ : Fld, GalExt K K₂ ∧ GalExt K₁ K₂ ∧ IsPrimePowerDegreeExtension p K₁ K₂ ∧
      ∀ (n : ℕ) (ρ : Rep p n), Constituent K₂ r ρ → IrrOpen K₂ ρ

def HypMono : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K K' : Fld) (N : ℕ) (r : Rep p N), K ≤ K' → ProPImageFieldHypothesis K r → ProPImageFieldHypothesis K' r

def OrdRes : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K K' : Fld) [NumberField K] [NumberField K'] (h : K ≤ K') (N : ℕ) (r : Rep p N)
    (k : (K →+* Ql p) → Fin N → ℤ), IsRep K r → IsOrdinaryRegularWeight K r k → IsOrdinaryRegularWeight K' r (resWt h k)

def ConstOrd : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] (N n : ℕ) (r : Rep p N) (ρ : Rep p n)
    (k : (K →+* Ql p) → Fin N → ℤ), IsRep K r → IsOrdinaryRegularWeight K r k → Constituent K r ρ →
      ∃ k' : (K →+* Ql p) → Fin n → ℤ, IsOrdinaryRegularWeight K ρ k'

def ConstUnr : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (N n : ℕ) (r : Rep p N) (ρ : Rep p n),
    IsRep K r → RegularReciprocity.St.IsUnramifiedAlmostEverywhere K r → Constituent K r ρ → RegularReciprocity.St.IsUnramifiedAlmostEverywhere K ρ

def ConstProP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (N n : ℕ) (r : Rep p N) (ρ : Rep p n),
    IsRep K r → HasProPImage K r → Constituent K r ρ → HasProPImage K ρ

def ConstFin : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (N : ℕ) (r : Rep p N), IsRep K r →
    ∃ (m : ℕ) (d : Fin m → ℕ) (ρs : ∀ j, Rep p (d j)), (∀ j, Constituent K r (ρs j)) ∧
      ∀ (n : ℕ) (ρ : Rep p n), Constituent K r ρ → ∃ (j : Fin m) (h : d j = n), RegularReciprocity.St.Iso K (h ▸ ρs j) ρ

def ConstRes : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K₁ M : Fld) (N n : ℕ) (r : Rep p N) (ρ' : Rep p n), K₁ ≤ M →
    FiniteDimensional ℚ M → IsRep K₁ r → (∀ (m : ℕ) (ρ : Rep p m), Constituent K₁ r ρ → IrrOpen K₁ ρ) →
    Constituent M r ρ' → ∃ ρ : Rep p n, Constituent K₁ r ρ ∧ RegularReciprocity.St.Iso M ρ ρ'

def BelongsIso : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (n : ℕ) (ρ ρ' : Rep p n),
    IsRep K ρ → IsRep K ρ' → RegularReciprocity.St.Iso K ρ ρ' → Belongs ι K ρ → Belongs ι K ρ'

def RankOne : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (ρ : Rep p 1)
    (k : (K →+* Ql p) → Fin 1 → ℤ), IsRep K ρ → RegularReciprocity.St.IsUnramifiedAlmostEverywhere K ρ → IsOrdinaryRegularWeight K ρ k → Belongs ι K ρ

def Compositum : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K K₁ : Fld) (m : ℕ) (L : Fin m → Fld), GalExt K K₁ →
    (∀ j, GalExt K₁ (L j) ∧ IsPrimePowerDegreeExtension p K₁ (L j)) →
    ∃ M : Fld, GalExt K M ∧ GalExt K₁ M ∧ IsPrimePowerDegreeExtension p K₁ M ∧ ∀ j, L j ≤ M

def SubExt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K₁ L M : Fld), GalExt K₁ M → IsPrimePowerDegreeExtension p K₁ M → K₁ ≤ L → L ≤ M →
    GalExt L M ∧ IsPrimePowerDegreeExtension p L M

def SolTower : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K K₁ M : Fld), GalExt K K₁ → SolExt K K₁ → GalExt K M → GalExt K₁ M →
    IsPrimePowerDegreeExtension p K₁ M → SolExt K M

def BaseChange : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (ι : Ql p ≃+* ℂ) (L M : Fld) [NumberField L] [NumberField M] (n : ℕ)
    (ρ : Rep p n), GalExt L M → IsPrimePowerDegreeExtension p L M → IsRep L ρ → RegularReciprocity.St.IsUnramifiedAlmostEverywhere L ρ → IrrOpen L ρ → Belongs ι L ρ →
      Belongs ι M ρ

def UnramifiedMatchOfWeilDeligne : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (n : ℕ) (ρ : Rep p n) (π : AutomorphicRepresentation.Rep K n),
    IsRep K ρ → π.Cuspidal → WeilDeligneCompatible ι K ρ π → ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl K), P.IsMaximal → (p : Zb) ∉ P →
      v.asIdeal = P.under (𝓞 K) → RegularReciprocity.St.UnrAt K P ρ → ∃ a : Multiset ℂ, π.HasSatakeParameters v a ∧ RegularReciprocity.St.MatchAt ι 0 ρ P v a

def UnrOffP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (K K₁ : Fld) (N : ℕ) (r : Rep p N), IsRep K r → FinInertia K r →
    GalExt K K₁ → HasProPImage K₁ r → ∃ K₂ : Fld, GalExt K K₂ ∧ GalExt K₁ K₂ ∧ IsPrimePowerDegreeExtension p K₁ K₂ ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → RegularReciprocity.St.UnrAt K₂ P r

def ConstUnrAt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (N n : ℕ) (r : Rep p N) (ρ : Rep p n) (P : Ideal Zb),
    IsRep K r → RegularReciprocity.St.UnrAt K P r → Constituent K r ρ → RegularReciprocity.St.UnrAt K P ρ

def Glue : Prop :=
  OrdinaryPotentialAutomorphy → ReduceA → ReduceB → HypMono → OrdRes → ConstOrd → ConstUnr → ConstProP → ConstFin → ConstRes →
    BelongsIso → RankOne → Compositum → SubExt → SolTower → BaseChange → OddPrimeGaloisRepTheorem

def LocExists : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (π : AutomorphicRepresentation.Rep F n), π.Cuspidal →
    ∀ v : RamanujanSelberg.Pl F, ∃ σ : LocalCorrespondence.Irr (lf v) n, π.Loc v σ.π

def WtUnique : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] (N : ℕ) (r : Rep p N) (k k' : (K →+* Ql p) → Fin N → ℤ),
    IsRep K r → IsOrdinaryRegularWeight K r k → IsOrdinaryRegularWeight K r k' → k = k'

def PPowTrans : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K L M : Fld), GalExt K L → IsPrimePowerDegreeExtension p K L → L ≤ M → GalExt L M → IsPrimePowerDegreeExtension p L M →
    IsPrimePowerDegreeExtension p K M

def PTower (p : ℕ) (K₁ F : Fld) : Prop :=
  ∃ (m : ℕ) (L : ℕ → Fld), L 0 = K₁ ∧ L m = F ∧
    ∀ i < m, GalExt (L i) (L (i + 1)) ∧ ((Gal (L (i + 1))).subgroupOf (Gal (L i))).index = p

def HypIII11 {p : ℕ} [Fact p.Prime] (K : Fld) {N : ℕ} (r : Rep p N) : Prop :=
  HasProPImage K r ∧ (∃ E : Fld, ImQuad E ∧ Splits p E ∧ E ≤ K) ∧ cyc p ≤ K ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → RegularReciprocity.St.UnrAt K P r

def BelongsU {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] {n : ℕ} (ρ : Rep p n) : Prop :=
  ∃ k : (K →+* Ql p) → Fin n → ℤ, IsOrdinaryRegularWeight K ρ k ∧
    ∃ π : AutomorphicRepresentation.Rep K n, π.Cuspidal ∧ HasWtι ι π k ∧ MatchUnr ι K ρ π

def CoreIII11 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (N : ℕ) (r : Rep p N)
    (k : (K →+* Ql p) → Fin N → ℤ), 2 ≤ N → IsRep K r → IsOrdinaryRegularWeight K r k → IrrOpen K r → HypIII11 K r →
    ∃ (F : Fld) (_ : NumberField F) (h : K ≤ F), PTower p K F ∧
      ∃ π : AutomorphicRepresentation.Rep F N, π.Cuspidal ∧ HasWtι ι π (resWt h k) ∧ MatchUnr ι F r π

def TowerClosure : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K K₁ F : Fld), GalExt K K₁ → PTower p K₁ F → FiniteDimensional ℚ K₁ →
    ∃ M : Fld, GalExt K M ∧ GalExt K₁ M ∧ IsPrimePowerDegreeExtension p K₁ M ∧ F ≤ M

def BaseChangeU : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (ι : Ql p ≃+* ℂ) (L M : Fld) [NumberField L] [NumberField M] (n : ℕ)
    (ρ : Rep p n), GalExt L M → IsPrimePowerDegreeExtension p L M → IsRep L ρ →
      (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → RegularReciprocity.St.UnrAt L P ρ) → IrrOpen L ρ → BelongsU ι L ρ →
      BelongsU ι M ρ

def BelongsUIso : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (n : ℕ) (ρ ρ' : Rep p n),
    IsRep K ρ → IsRep K ρ' → RegularReciprocity.St.Iso K ρ ρ' → BelongsU ι K ρ → BelongsU ι K ρ'

def Glue3 : Prop :=
  CoreIII11 → ReduceA → UnrOffP → ReduceB → HypMono → OrdRes → ConstOrd → ConstUnr → ConstUnrAt → ConstProP →
    ConstFin → ConstRes → BelongsUIso → RankOne → UnramifiedMatchOfWeilDeligne → TowerClosure → Compositum → SubExt → SolTower →
      BaseChangeU → FiniteInertiaTheorem

def WeilDeligneMatchAt {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] {n : ℕ} (ρ : Rep p n)
    (π : AutomorphicRepresentation.Rep K n) (v : RamanujanSelberg.Pl K) : Prop :=
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rc : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rc → (∃ σ : LocalCorrespondence.Irr (lf v) n, π.Loc v σ.π) ∧
    ∀ σ : LocalCorrespondence.Irr (lf v) n, π.Loc v σ.π →
      ∀ i : Qb →+* (lf v).Kb, RegularReciprocity.St.Over v i → RegularReciprocity.St.IsWeilDeligneAwayFromP ι ρ i (rc _ _ σ) ((1 - (n : ℂ)) / 2)

def ProPImageHypothesis {p : ℕ} [Fact p.Prime] (K : Fld) {N : ℕ} (r : Rep p N) : Prop :=
  ProPImageFieldHypothesis K r ∧ RegularReciprocity.St.IsUnramifiedAlmostEverywhere K r ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal K, IsNilpotent ((r g).val - 1)

def CyclicTowerAutomorphy : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (N : ℕ) (r : Rep p N)
    (k : (K →+* Ql p) → Fin N → ℤ), 2 ≤ N → IsRep K r → IsOrdinaryRegularWeight K r k → IrrOpen K r → ProPImageHypothesis K r →
    ∃ (F : Fld) (_ : NumberField F) (h : K ≤ F), PTower p K F ∧
      ∃ π : AutomorphicRepresentation.Rep F N, π.Cuspidal ∧ HasWtι ι π (resWt h k) ∧
        ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl F), P.IsMaximal → (p : Zb) ∉ P → v.asIdeal = P.under (𝓞 F) →
          (RegularReciprocity.St.UnrAt F P r → ∃ a : Multiset ℂ, π.HasSatakeParameters v a ∧ RegularReciprocity.St.MatchAt ι 0 r P v a) ∧
          (¬ RegularReciprocity.St.UnrAt F P r → WeilDeligneMatchAt ι F r π v)

def WeilDeligneMatchOfUnramified : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (n : ℕ) (ρ : Rep p n) (π : AutomorphicRepresentation.Rep K n)
    (P : Ideal Zb) (v : RamanujanSelberg.Pl K) (a : Multiset ℂ), IsRep K ρ → π.Cuspidal → P.IsMaximal → (p : Zb) ∉ P →
    v.asIdeal = P.under (𝓞 K) → RegularReciprocity.St.UnrAt K P ρ → π.HasSatakeParameters v a → RegularReciprocity.St.MatchAt ι 0 ρ P v a → WeilDeligneMatchAt ι K ρ π v

def UnipOffP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (K K₁ : Fld) (N : ℕ) (r : Rep p N), IsRep K r → GalExt K K₁ → HasProPImage K₁ r →
    ∃ K₂ : Fld, GalExt K K₂ ∧ GalExt K₁ K₂ ∧ IsPrimePowerDegreeExtension p K₁ K₂ ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal K₂, IsNilpotent ((r g).val - 1)

def GlueIV : Prop :=
  CyclicTowerAutomorphy → ReduceA → UnipOffP → HypMono → OrdRes → WtUnique → WeilDeligneMatchOfUnramified → TowerClosure → SubExt → PPowTrans →
    BaseChange → OrdinaryPotentialAutomorphy

end ArtinAllFieldsProofs.Top
