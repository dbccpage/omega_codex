import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.CyclicExtension
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.SelmerAssembly
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Defs
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.ReciprocityTheoremAssembly
set_option genInjectivity false
set_option genSizeOf false
variable {p : ℕ} [Fact p.Prime] {D₀ D D' : Setting p} {k : PadicCoefficientRing₂ p} {m m' : ℕ}
def IsDelta {A G Υ : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] [CommGroup Υ] (φ : G →* Υ) (θ : Iwasawa A G)
    (Θ : MonoidAlgebra (Iwasawa A G) Υ) : Prop := ∀ (υ : Υ) (U : OpenSubgroup G), (∀ g ∈ U, φ g = 1) → ∀ g : G,
  (Iwasawa.proj U (Θ.coeff υ)).coeff (g : G ⧸ U.toSubgroup) =
    if φ g = υ then (Iwasawa.proj U θ).coeff (g : G ⧸ U.toSubgroup) else 0
def OnCl {f : ℕ} (C : Cyc D.F f) (S : Set (Place p)) (φ : Cl D.K.toSubgroup S →* Multiplicative (ZMod f)) : Prop :=
  ∀ g : D.GK, φ (toCl _ S g) = C.π ⟨g, D.K_le_F g.2⟩
def classGroupQuotientMap (K : LimitField p) (S : Set (Place p)) : Cl K.toSubgroup S →ₜ* ClassModTorsion K S := ⟨QuotientGroup.mk' _, continuous_quot_mk⟩
def Z6 {X' : Fam D' k m'} {B : Fam D k m} {s : WeightAlgebra k m' →ₐ[k.O] WeightAlgebra k m} (β : HeckeBaseChangeHom₃ X' B s)
    (θ' : System D'.K.toSubgroup X'.TW) (θ : System D.K.toSubgroup B.TW) : Prop :=
  ∀ (n : ℕ) (C : Cyc D.F (p ^ n)), C.Cuts D'.F → ∀ (hK : D'.K.toSubgroup ≤ D.K) S, D.IsModulus S → B.lev ⊆ S → X'.lev ⊆ S →
    (∀ w ∉ S, C.Unr w) → ∀ φ Θ, OnCl C S φ → IsDelta φ (θ.meas S) Θ →
    Associated (Iwasawa.push B.TW ((classGroupQuotientMap D.K S).comp (Cl.map hK subset_rfl)) (Iwasawa.mapCoeff _ β.bW (θ'.meas S)))
      (Iwasawa.push B.TW (classGroupQuotientMap D.K S) (Algebra.norm (Iwasawa B.TW (Cl D.K.toSubgroup S)) Θ))
def Z7 (B : Fam D k m) (θ : System D.K.toSubgroup B.TW) {f : ℕ} (C : Cyc D.F f) (η : Multiplicative (ZMod f) →* k.Oˣ) (z : Place p) (H : B.T[X]) : Prop :=
  ∀ S, D.IsModulus S → B.lev ⊆ S → z ∈ S → (∀ w ∉ S, C.Unr w) → ∀ φ Θ, OnCl C S φ → IsDelta φ (θ.meas S) Θ →
    ∀ g : D.GK, z.IsFrob D.K g →
      aeval (Iwasawa.of B.TW (galoisToClassQuotient D.K S g)) (H.map (algebraMap B.T B.TW)) ∣ Iwasawa.push B.TW (classGroupQuotientMap D.K S)
        (valAt ((Units.map ((algebraMap B.TW _).comp ((algebraMap B.T B.TW).comp B.coefficientToHeckeAlgebra)).toMonoidHom).comp η) Θ)

def IsSys (X : Fam D k m) (θ : System D.K.toSubgroup X.TW) : Prop :=
  (∀ w, θ.H w = (X.H w).map (algebraMap X.T X.TW)) ∧ ∀ S, D.IsModulus S → X.lev ⊆ S → θ.NormRel S
def FamilyMeasureProperty (X : Fam D k m) (ρ : Det D.GK (ZMod p) X.T) (θ : System D.K.toSubgroup X.TW) : Prop :=
  ∀ S, D.IsGoodModulus S → ∀ (A R : Type) [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R]
    (j : Iwasawa X.TW (Cl D.K.toSubgroup S) →+* A), IsLocalHom j → ∀ r : MatRep D.GK (ZMod p) R, r.IsRep A S →
    (∀ g : D.GK, (g : 𝔾 p) ∈ D.N → r g = 1) →
    (∀ g, (r g).charpolyRev = (((ρ.poly g).map (algebraMap X.T _)).comp
      (C (Iwasawa.of X.TW (toCl _ S g)) * Polynomial.X)).map ((algebraMap A R).comp j)) →
    r.selmerDetIdeal A S (S \ D.E.P) = Ideal.span {algebraMap A R (j (θ.meas S))}
structure Meas (𝓦 : FamilySystem p) where
  θ : ∀ i k j, System (𝓦.D i).K.toSubgroup (𝓦.X i k j).TW
  sys : ∀ i k j, IsSys (𝓦.X i k j) (θ i k j)
  mc : ∀ i k, FamilyMeasureProperty (𝓦.Y i k) (𝓦.ρ i k) (θ i k _)
  z6 : ∀ {i' i} (h : 𝓦.le i' i) k j β, 𝓦.isBC h k j β → Z6 β (θ i' k _) (θ i k j)
  z7 : ∀ i k j n (C : Cyc (𝓦.D i).F (p ^ n)) (η : Multiplicative (ZMod (p ^ n)) →* (𝓦.cf k).Oˣ) z H, Tame z →
    𝓦.eul i k j z (η.comp (C.π.comp (Subgroup.inclusion (𝓦.D i).K_le_F))) H → Z7 (𝓦.X i k j) (θ i k j) C η z H

def DeltaEx : Prop := ∀ (A G Υ : Type) [CommRing A] [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CommGroup Υ]
  [Fintype Υ] (φ : G →* Υ), IsOpen (φ.ker : Set G) →
  ∃ Δ : Iwasawa A G →ₐ[A] MonoidAlgebra (Iwasawa A G) Υ, (∀ θ Θ, IsDelta φ θ Θ ↔ Θ = Δ θ) ∧
    (∀ g, Δ (Iwasawa.of A g) = MonoidAlgebra.single (φ g) (Iwasawa.of A g)) ∧ ∀ θ, groupRingAugmentation₄ (Δ θ) = θ

section loc
variable {X' : Fam D' k m'} {ρ' : Det D'.GK (ZMod p) X'.T} {a' : AxOn D₀ X' ρ'} {B : Fam D k m}
  {s : WeightAlgebra k m' →ₐ[k.O] WeightAlgebra k m} {n : ℕ} {C : Cyc D.F (p ^ n)} (δ : Desc a' B s n C)
structure Choice (ι₀ ι₁ : Type) [Fintype ι₀] where
  Q : ι₀ → Marked p
  v : ι₁ → Place p
  ψ : ι₁ → 𝔾 p
  z : AuxiliaryPlaceHypotheses D₀ D Q v ψ
  reps : IsReps D.K C.Z (Sum.elim (fun i => (Q i).w) v)
  tot : ∀ i, C.TotRam (Q i).w
  φ' : ι₀ → D'.GK
  hφ : ∀ i, (φ' i : 𝔾 p) = (Q i).φ ∧ (Q i).w.IsFrob D'.K (Q i).φ
  α : ι₀ → ZMod p → Hat a'.P
  β : ι₀ → ZMod p → Hat a'.P
  roots : ∀ i, Roots a' (Q i).w (φ' i) (α i) (β i)
  j : ι₀ → ZMod p
  _δ : δ = δ := rfl
variable {δ} {ι₀ ι₁ : Type} [Fintype ι₀] (c : Choice δ ι₀ ι₁) (M : Modulus D₀ D c.Q c.ψ)
abbrev ModulusTorus : Type := Multiplicative (ι₁ ⊕ Fin M.n → ℤ_[p])
structure Loc where
  𝔮 : Ideal B.TW
  ovr : 𝔮.comap (algebraMap B.T B.TW) = δ.𝔭
  𝔔 : Ideal (Iwasawa B.TW (ModulusTorus c M))
  [prime : 𝔔.IsPrime]
  gen : 𝔔 = 𝔮.map (algebraMap _ _)
  [loc : IsLocalRing (Hat 𝔔)]
  g : Hat δ.𝔭 →+* Hat 𝔔
  hg : IsHatMap ((algebraMap B.TW _).comp (algebraMap B.T B.TW)) δ.𝔭 𝔔 g
  u : ModulusTorus c M →ₜ* ClassModTorsion D.K M.S
  hu : ∀ x, M.e (u x) = .ofAdd (Sum.elim 0 x.toAdd)
  G : Iwasawa B.TW (ClassModTorsion D.K M.S) →+* MvPowerSeries ι₀ (Hat 𝔔)
  GT : ∀ x, G (Iwasawa.push _ u x) = MvPowerSeries.C (toHat 𝔔 x)
  Gφ : ∀ z, G (Iwasawa.of _ (galoisToClassQuotient D.K M.S (Lines.inK D.K (c.Q z).φ))) * MvPowerSeries.C (g (δ.F (c.β z (c.j z)))) =
    1 - MvPowerSeries.X z
  q : ι₀ → Hat 𝔔
  hq : ∀ z, q z * g (δ.F (c.β z (c.j z))) = g (δ.F (c.α z (c.j z)))
attribute [instance] Loc.prime Loc.loc
namespace Loc
variable {c M} (Λ : Loc c M)
abbrev 𝒪 : Type := Hat Λ.𝔔
abbrev 𝔸 : Type := MvPowerSeries ι₀ Λ.𝒪
def 𝒜 (_Λ : Loc c M) : Type := Iwasawa B.TW (Cl D.K.toSubgroup (M.S ∪ C.Z))
instance : CommRing Λ.𝒜 := inferInstanceAs (CommRing (Iwasawa B.TW (Cl D.K.toSubgroup (M.S ∪ C.Z))))
def ev : Iwasawa B.TW (Cl D.K.toSubgroup (M.S ∪ C.Z)) →+* Λ.𝔸 :=
  Λ.G.comp (Iwasawa.push B.TW ((classGroupQuotientMap D.K M.S).comp (Cl.map le_rfl Set.subset_union_left))).toRingHom
instance : Algebra Λ.𝒜 Λ.𝔸 := RingHom.toAlgebra (R := Λ.𝒜) Λ.ev
def pt : Λ.𝔸 →+* ResidueField Λ.𝒪 := (residue Λ.𝒪).comp MvPowerSeries.constantCoeff
instance algPt : Algebra Λ.𝒜 (ResidueField Λ.𝒪) := RingHom.toAlgebra (R := Λ.𝒜) (Λ.pt.comp Λ.ev)
def χ : D.GK →* Λ.𝔸ˣ := (Units.map Λ.G.toMonoidHom).comp ((Iwasawa.univChar B.TW _).comp (galoisToClassQuotient D.K M.S))
def W : MatRep D.GK (ZMod p) Λ.𝔸 := (δ.r.map (MvPowerSeries.C.comp Λ.g)).twist Λ.χ
abbrev Υ (_Λ : Loc c M) : Type := Multiplicative (ZMod (p ^ n))
def πK (_Λ : Loc c M) : D.GK →* Multiplicative (ZMod (p ^ n)) := C.π.comp (Subgroup.inclusion D.K_le_F)
def WΥ : MatRep D.GK (ZMod p) (MonoidAlgebra Λ.𝔸 Λ.Υ) :=
  (Λ.W.map (algebraMap _ _)).twist ((MonoidAlgebra.of Λ.𝔸 Λ.Υ).toHomUnits.comp Λ.πK)
def ΞΥ : MonoidAlgebra Λ.𝔸 Λ.Υ := Λ.WΥ.SelmerDeterminant Λ.𝒜 D.E (M.S ∪ C.Z)
def IsΘΥ (θ : System D.K.toSubgroup B.TW) (x : MonoidAlgebra Λ.𝔸 Λ.Υ) : Prop := ∃ φ Θ, OnCl C (M.S ∪ C.Z) φ ∧ IsDelta φ (θ.meas (M.S ∪ C.Z)) Θ ∧
  x = MonoidAlgebra.mapRingHom _ Λ.ev Θ
structure Closed : Prop where
  dom : IsCompleteNoetherianLocal₆ Λ.𝒪 ∧ (p : Λ.𝒪) ∈ nonunits Λ.𝒪 ∧ Λ.g.FaithfullyFlat
  rep : Λ.W.IsRep Λ.𝒜 (M.S ∪ C.Z)
  repPt : (Λ.W.map Λ.pt).IsRep Λ.𝒜 M.S
  reg : Reg Λ.𝒜 (Λ.W.map Λ.pt) D.E M.S
  xi : (Λ.W.map Λ.pt).SelmerDeterminant Λ.𝒜 D.E M.S ≠ 0
  kill : ∀ ℓ, HasLines (Λ.W.map Λ.pt) c.Q ℓ 0 0 → NoKill Λ.𝒜 (Λ.W.map Λ.pt) D.E M.S c.Q ℓ
  far : ∀ i, ∀ w ∈ (c.v i).prime D.K, ∀ (L : LimitField p) (g : D.GK), L ≤ D.K → w.IsFrob L g → IsUnit (1 - Λ.W g).det
  farH : ∀ i, ∀ w ∈ (c.v i).prime D.K, ∀ g : D'.GK, w.IsFrob D'.K g →
    IsUnit ((X'.H w).eval₂ ((MvPowerSeries.C.comp Λ.g).comp ((toHat δ.𝔭).comp δ.β.b)) (Λ.χ ⟨g, δ.hK g.2⟩ : Λ.𝔸))
end Loc
end loc
def ForallDescentChoices (P : ∀ (p : ℕ) [Fact p.Prime] (D₀ D D' : Setting p) (k : PadicCoefficientRing₂ p) (m m' : ℕ) (X' : Fam D' k m') ρ' (a' : AxOn D₀ X' ρ')
    (B : Fam D k m) s n C (δ : Desc a' B s n C) (ι₀ ι₁ : Type) [Fintype ι₀] [Fintype ι₁] (c : Choice δ ι₀ ι₁),
    Modulus D₀ D c.Q c.ψ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] D₀ D D' k m m' X' ρ' a' B s n C δ ι₀ ι₁ [Fintype ι₀] [Fintype ι₁] c M,
    X'.lev = ∅ → DeterminantProperties X' ρ' → M.SelmerLineProperties c.j → P p D₀ D D' k m m' X' ρ' a' B s n C δ ι₀ ι₁ c M
def LocalRingDataExists : Prop := Alg → R13_1alg → ForallDescentChoices fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c M => Nonempty (Loc c M)
def LocalRingDataClosed : Prop := Alg → SelmerAssemblyInputs → CompletedRepresentationExists → ForallDescentChoices fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c M => ∀ Λ : Loc c M, Λ.Closed
def MeasureDescent : Prop := Alg → SelmerAssemblyInputs → GroupRingNormProperties → DeltaEx → ForallDescentChoices fun _ _ _ _ _ _ _ _ X' ρ' _ _ _ _ _ δ _ _ _ _ c M =>
  ∀ θ' θ, IsSys X' θ' → FamilyMeasureProperty X' ρ' θ' → Z6 δ.β θ' θ → ∀ Λ : Loc c M,
  Λ.Closed → (∃ Θ, Λ.IsΘΥ θ Θ) ∧ ∀ Θ, Λ.IsΘΥ θ Θ →
    Associated (Algebra.norm Λ.𝔸 Θ * ∏ z, MvPowerSeries.X z) (Algebra.norm Λ.𝔸 Λ.ΞΥ * ∏ z, hz z (Λ.q z)) ∧
    Associated (bar Θ) (∏ z, MvPowerSeries.X z) ∧ Associated (bar Λ.ΞΥ) (∏ z, MvPowerSeries.X z)
def MeasureSectionConclusions : Prop := Alg ∧ SelmerAssemblyInputs ∧ CompletedRepresentationExists ∧ SplitFrobeniusRootsExist ∧ AxisBaseChange ∧ SelmerClassCharacterization ∧ MultilinearFormRegularSequence ∧ SelmerTwistProposition ∧ R13_1alg ∧ LocalRingDataExists ∧ LocalRingDataClosed ∧ GroupRingNormProperties ∧ DeltaEx ∧ MeasureDescent
def CongruenceFromMeasures : Prop := MeasureSectionConclusions → CongruenceAlgebraLemma → GrunwaldWangSplitAboveP → ∀ (p : ℕ) [Fact p.Prime] (𝓦 : FamilySystem p), 𝓦.Laws → Meas 𝓦 → 𝓦.Cong
def DescentFromMeasures : Prop := MeasureSectionConclusions → DescentAlgebraLemma → ForallCyclicExtensionSettings fun _ _ 𝓦 𝔰 => Meas 𝓦 → 𝔰.Step1 → 𝔰.Down
end ArtinGalois.ReciprocityTheoremAssembly
