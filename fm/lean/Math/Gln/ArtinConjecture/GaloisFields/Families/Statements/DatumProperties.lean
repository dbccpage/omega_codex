import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.CompletedGroupRings
import Gln.ArtinConjecture.GaloisFields.Families.Statements.Defs
import Gln.ArtinConjecture.GaloisFields.Statements.Families.DataSlopesBreaks
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep IsRep localGaloisSubgroup pullbackToLocalGalois IsCrystallineRep HasHodgeTateWeightMultiset cyc)
open ArtinGalois.Data (LieOverSamePlace Over TotReal Cosets IsAbelianProPQuotient₂ IndRep stepWeights)
variable {B : Base}

abbrev NatHyperfilter₂ : Filter ℕ := Filter.hyperfilter ℕ
def Lies {A : Fld} (P : Ideal Zb) (w : RamanujanSelberg.Pl A) : Prop := P.IsMaximal ∧ P.under (𝓞 A) = w.asIdeal

structure F0 (D : Datum B) where
  usesPlaceSet : D.usesPlaceSet = true
  gal : ∀ g ∈ Gal D.F, ∀ x ∈ D.K, g x ∈ D.K
  cop : Nat.Coprime ((Gal D.K).relIndex (Gal D.F)) B.p
  ω : AbsGaloisRat → ℤ
  ωpm : ∀ g, ω g = 1 ∨ ω g = -1
  ωmul : ∀ a ∈ Gal D.F, ∀ b ∈ Gal D.F, ω (a * b) = ω a * ω b
  cc : AbsGaloisRat → ZMod B.p
  cocyc : ∀ a ∈ Gal D.F, ∀ b ∈ Gal D.F, cc (a * b) = cc a + (ω a : ZMod B.p) * cc b
  M : Fld
  Mt : Fld
  finiteDimensional_Mt : FiniteDimensional ℚ Mt
  hM : ∀ g, g ∈ Gal M ↔ g ∈ Gal D.F ∧ cc g = 0
  hMt : ∀ g, g ∈ Gal Mt ↔ g ∈ Gal D.F ∧ cc g = 0 ∧ ω g = 1
  onto : ∀ (a : ZMod B.p) (e : ℤ), (e = 1 ∨ e = -1) → ∃ g ∈ Gal D.K, cc g = a ∧ ω g = e
  real : TotReal Mt
  unr : ∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal D.F ≤ Gal (D.K ⊔ Mt)
  spl : ∀ P, Over B.p P → DecompositionGroupAt P ⊓ Gal D.F ≤ Gal (D.K ⊔ Mt)
  hE : B.E ≤ D.kk
  vp : ∀ P P0, Lies P D.vv → DworkFamily.St.Ind B.jp P0 → LieOverSamePlace B.E P P0
  t : Fin B.p → AbsGaloisRat
  cos : Cosets D.K (D.K ⊔ M) t
  ψ : Rep B.p 1
  rep : IsRep (D.kF ⊔ M) ψ
  prop : ∀ g ∈ Gal (D.kF ⊔ M), ‖(ψ g).val 0 0 - 1‖ < 1
  unrψ : ∀ P : Ideal Zb, P.IsMaximal → (B.p : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal (D.kF ⊔ M), ψ g = 1
  anti : ∀ c, RegularReciprocity.St.IsComplexConjugationElement c → ∀ g ∈ Gal (D.kF ⊔ M), ψ (c * g * c) = (ψ g)⁻¹
  crys : ∀ P, Over B.p P → ∀ j, DworkFamily.St.Ind j P → IsCrystallineRep (localGaloisSubgroup j (D.kF ⊔ M) P) (pullbackToLocalGalois j ψ)
  w : (Qb →+* Ql B.p) → ℤ
  ht : ∀ P, Over B.p P → ∀ j, DworkFamily.St.Ind j P → (∀ x ∈ B.E, j x = B.jp x) → ∀ γ : DworkFamily.St.Γ B.p,
    HasHodgeTateWeightMultiset (localGaloisSubgroup j (D.kF ⊔ M) P) (pullbackToLocalGalois j ψ) γ {-(w ((γ : Ql B.p →+* Ql B.p).comp j))}
  dist : ∀ τ : Qb →+* Ql B.p, (∀ x ∈ B.E, τ x = B.jp x) →
    (Finset.univ.val.map fun a => w (τ.comp (t a : Qb →+* Qb))) = stepWeights B.b B.κ
  Gv : Fld
  hGv : D.kk ≤ Gv ∧ Gv ≤ D.kF ⊔ M
  Pv : Ideal Zb
  hPv : Lies Pv D.vv
  small : ∀ P, Lies P D.vv → ∃ P', P'.IsMaximal ∧ LieOverSamePlace D.kF P P' ∧ LieOverSamePlace Gv P' Pv ∧
    ∀ P'', P''.IsMaximal → LieOverSamePlace D.kF P P'' → LieOverSamePlace Gv P'' Pv → LieOverSamePlace (D.kF ⊔ M) P' P''
  least : ∀ σ P, DworkFamily.St.Ind σ P → LieOverSamePlace Gv P Pv → w σ = -(B.b * B.κ : ℤ)
  ωR : ∀ᶠ n in NatHyperfilter₂, ∀ i P f, Lies P (D.q i n) → IsFrob D.F P f → ω f = -1
  c0 : AbsGaloisRat
  hc0 : RegularReciprocity.St.IsComplexConjugationElement c0
  dW : ℕ
  a : AbsGaloisRat → Fin dW → ℤ_[B.p]
  isW : IsAbelianProPQuotient₂ (D.kF ⊔ M) Gv c0 Pv dW a

namespace F0
variable {D : Datum B} (A : F0 D)
def TildeCompositumField : Fld := D.K ⊔ A.Mt
def IsDisjointTotallyRealField (Ω : Fld) : Prop := D.F ≤ Ω ∧ Ω ⊓ A.TildeCompositumField = D.F ∧ TotReal Ω ∧ (∀ g ∈ Gal D.F, ∀ x ∈ Ω, g x ∈ Ω) ∧
  ∀ n, cyc (B.p ^ n) ≤ D.K ⊔ Ω
abbrev Wax : Type := Multiplicative (Fin A.dW → ℤ_[B.p])
def xi (g : AbsGaloisRat) : A.Wax := Multiplicative.ofAdd (A.a g)
def ValIn (c : Coef B) : Prop := ∀ g ∈ Gal (D.kF ⊔ A.M), (A.ψ g).val 0 0 ∈ Oof B c.Ep
abbrev AxisIwasawaAlgebra (c : Coef B) : Type := ArtinSoluble.Iwasawa c.O A.Wax
def psiIntegral (c : Coef B) (g : AbsGaloisRat) : c.O := if h : (A.ψ g).val 0 0 ∈ Oof B c.Ep then ⟨_, h⟩ else 0
def InducedAxisMatrix (c : Coef B) (g : AbsGaloisRat) : Matrix (Fin B.p) (Fin B.p) (A.AxisIwasawaAlgebra c) := fun x y =>
  if (A.t x)⁻¹ * g * A.t y ∈ Gal (D.kF ⊔ A.M) then
    algebraMap c.O (A.AxisIwasawaAlgebra c) (A.psiIntegral c ((A.t x)⁻¹ * g * A.t y)) * ArtinSoluble.Iwasawa.of c.O (A.xi ((A.t x)⁻¹ * g * A.t y)) else 0
def IsInducedFrobeniusPolynomial (c : Coef B) (w : ℕ → RamanujanSelberg.Pl D.K) (Q : (A.AxisIwasawaAlgebra c)[X]) : Prop :=
  ∀ (P : ℕ → Ideal Zb) (f : ℕ → AbsGaloisRat), (∀ n, Lies (P n) (w n) ∧ IsFrob D.K (P n) (f n)) →
    ∀ i, IsIwasawaUltralimit B.p (fun n => (A.InducedAxisMatrix c (f n)⁻¹).charpolyRev.coeff i) (Q.coeff i)
def psiEta (η : A.Wax →* (Ql B.p)ˣ) : Rep B.p 1 := fun g =>
  A.ψ g * Units.map (Matrix.scalar (Fin 1)).toMonoidHom (η (A.xi g))
def IsPi (η : A.Wax →* (Ql B.p)ˣ) (φ : RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  ∃ h : RamanujanSelberg.IsCuspForm φ, ArtinGalois.Aut.Belongs B.iC ⟨D.N, B.fp.out.pos, φ, h⟩ (IndRep A.t (D.kF ⊔ A.M) (A.psiEta η)) ∧
    HasWt (basic D) φ ∧ ∀ w : RamanujanSelberg.Pl D.K, (B.p : 𝓞 D.K) ∉ w.asIdeal → ArtinGalois.Aut.Unr w φ
def IsWeightToAxisArtinMap (j : WeightGroup D →* A.Wax) : Prop := Continuous j ∧
  ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (v : D.P) (i : Qb →+* (LocalCorrespondence.lf v.1).Kb) (σ : Qb →+* Ql B.p) (P : Ideal Zb),
    RegularReciprocity.St.Over v.1 i → RegularReciprocity.St.InduceSamePrime i σ P → LieOverSamePlace A.Gv P A.Pv →
    ∀ (x : (v.1.adicCompletionIntegers D.F)ˣ) (u : (LocalCorrespondence.lf v.1).W) (g : AbsGaloisRat), RegularReciprocity.St.IsWeilGroupImage i u g →
      ((ar (LocalCorrespondence.lf v.1) u : (LocalCorrespondence.lf v.1).Kˣ) : (LocalCorrespondence.lf v.1).K) = (x : v.1.adicCompletionIntegers D.F) →
      j (QuotientGroup.mk (atv v x)) = A.xi g
def xj (j : Fin B.p) (g : AbsGaloisRat) : Fin A.dW → ℤ_[B.p] := A.a ((A.t j)⁻¹ * g * A.t j)
end F0

def AxisWeightMapUnique : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D),
  (∃! j, A.IsWeightToAxisArtinMap j) ∧ ∀ j, A.IsWeightToAxisArtinMap j → Function.Injective j ∧ j.range.FiniteIndex

def AxisGaloisImageOpen : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) (Ω : Fld), A.IsDisjointTotallyRealField Ω →
  IsOpen ((fun g j => A.xj j g) '' (Gal (A.TildeCompositumField ⊔ Ω) : Set AbsGaloisRat)) ∧
  ∀ (c : Coef B) (n : Fin B.p → ℤ), n ≠ 0 → ∀ Q : Ideal (A.AxisIwasawaAlgebra c), Q.IsPrime → (B.p : A.AxisIwasawaAlgebra c) ∈ Q → ¬ Q.IsMaximal →
    (∀ m : ℕ, 0 < m → ∃ g ∈ Gal (A.TildeCompositumField ⊔ Ω),
      (ArtinSoluble.Iwasawa.of c.O (Multiplicative.ofAdd (∑ j, n j • A.xj j g) : A.Wax) : A.AxisIwasawaAlgebra c) ^ m - 1 ∉ Q) ∧
    ∀ m : ℕ, 0 < m → ∃ g ∈ Gal A.TildeCompositumField, (∀ k, g ∈ Gal (cyc (B.p ^ k))) ∧
      (ArtinSoluble.Iwasawa.of c.O (Multiplicative.ofAdd (∑ j, n j • A.xj j g) : A.Wax) : A.AxisIwasawaAlgebra c) ^ m - 1 ∉ Q

def AxisCharacterTheorem : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ), D.LevelSupportedAwayFromP → D.Neat →
  (∀ v, v ∈ D.S0 ↔ (B.p : 𝓞 D.F) ∈ v.asIdeal) → IsOfFinOrder η →
  ∃ φ, A.IsPi η φ ∧ IsInv φ

section join
open ArtinGalois.Data
variable {d1 : I1} {d2 : I2 d1} {d3 : I3 B.p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5} {d7 : I7 d6} {d8 : I8 d7}
  {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9}
def BaseOf (B : Base) {d1 : I1} {d2 : I2 d1} {d3 : I3 B.p d1 d2} (d4 : I4 d3) : Prop :=
  B.b = d3.b ∧ B.κ = d4.κ ∧ B.iC = d3.ι ∧ B.jp = d3.j ∧ B.E = d2.E
def DatumOf (d11 : ReflectionTowerDatum d10) (D : Datum B) : Prop :=
  Ground d9.F d10.Ω D.F ∧ D.K = Kf d7 D.F ∧ D.kk = d7.kk ∧ Lies d7.fv D.vv ∧ D.usesPlaceSet = true ∧
  (∀ v, v ∈ D.S0 ↔ (B.p : 𝓞 D.F) ∈ v.asIdeal) ∧ D.LevelSupportedAwayFromP ∧ D.Neat ∧
  ∃ g : Fin D.r → AbsGaloisRat, (∀ i, g i ∈ d11.gs) ∧ ∀ᶠ n in NatHyperfilter₂, (∀ i P, Lies P (D.q i n) → ∃ σ ∈ Gal d9.F, P = σ • d11.q (g i) n) ∧
    ∀ g' ∈ d11.gs, ∀ σ ∈ Gal d9.F, ∃ i, g i = g' ∧ Lies (σ • d11.q g' n) (D.q i n)
def ArisesFromData (D : Datum B) (d8 : I8 d7) (A : F0 D) : Prop :=
  A.ψ = d8.ψ ∧ A.ω = d2.ω ∧ A.cc = d6.c ∧ A.M = D.F ⊔ d6.M ∧ A.Mt = D.F ⊔ d6.Mt ∧ A.Gv = d7.frakKCompositumM ∧ A.Pv = d8.Pv
end join
def F0_join : Prop := ∀ (B : Base) (d1 : Data.I1) (d2 : Data.I2 d1) (d3 : Data.I3 B.p d1 d2) (d4 : Data.I4 d3)
  (d5 : Data.I5 d4) (d6 : Data.I6 d5) (d7 : Data.I7 d6) (d8 : Data.I8 d7) (d9 : Data.I9 d8) (d10 : Data.AuxiliaryFieldDatum d9)
  (d11 : Data.ReflectionTowerDatum d10), BaseOf B d4 →
  (∀ F', Data.Ground d9.F d10.Ω F' → ∃ D : Datum B, D.F = F' ∧ DatumOf d11 D) ∧
  ∀ D : Datum B, DatumOf d11 D → ∃ A : F0 D, ArisesFromData D d8 A ∧ A.IsDisjointTotallyRealField d10.Ω
end ArtinGalois.Fam
