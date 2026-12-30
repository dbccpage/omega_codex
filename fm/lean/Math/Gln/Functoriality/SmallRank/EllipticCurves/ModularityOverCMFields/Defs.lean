import Gln.Functoriality.SmallRank.Statements.CMFields.EllipticCurveModularity
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.IntermediateStatements
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Lrg kp Spl c1)
open TotallyRealModularity (hp2 pl)
noncomputable section
namespace ModularityOverCMFields
def IsAdmissibleCMField (F : Fld) : Prop := PolarisedDeformation.Fd F ∧ (∀ P : Ideal Zb, P.IsMaximal → (6 : Zb) ∈ P → Spl F P) ∧
  4 ≤ Module.finrank ℚ (kp F)
def InducesComplexConjugation (F : Fld) (s : G) : Prop := s ∈ Gal (kp F) ∧ s ∉ Gal F
section
variable {K : Fld} [NumberField K]
def W0 (π : Cusp K (Fin 2)) : Prop := π.Unitary ∧ (∀ w, π.parC w = {(1, 0), (-1, 0)}) ∧ π.IsCC (Hecke.one K)
def Lev (U : Set (Ideal Zb)) (π : Cusp K (Fin 2)) : Prop :=
  W0 π ∧ (∀ P : Ideal Zb, P.IsMaximal → P ∉ U → Sph π P) ∧ ∀ P ∈ U, HasIwahoriFixedVector π P
def UEig (π : Cusp K (Fin 2)) (P : Ideal Zb) (hP : P.IsMaximal) (c : ℂ) : Prop := ∃ ϖ y, TameTaylorWilesSystems.Unif ϖ ∧ y ≠ 0 ∧
  y ∈ TameTaylorWilesSystems.Iso (π.loc (pt K P hP).v).π (TameTaylorWilesSystems.IwahoriSubgroup₃ (pt K P hP).v 2) 1 ∧
  TameTaylorWilesSystems.hkR (π.loc (pt K P hP).v).π (TameTaylorWilesSystems.IwahoriSubgroup₃ (pt K P hP).v 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ (pt K P hP).v 2) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1)) y = c • y
end
structure IsAuxiliaryLevelPlaceSet (l : ℕ) (F : Fld) (U : Set (Ideal Zb)) : Prop where
  max : ∀ P ∈ U, P.IsMaximal
  ne : ∀ P ∈ U, (l : Zb) ∉ P
  fin : ∃ B : Finset ℕ, ∀ P ∈ U, ¬ Off B P
  inv : ∀ P ∈ U, ∀ g ∈ Gal (kp F), g • P ∈ U
  spl : ∀ P ∈ U, Spl F P
  q : ∀ P ∈ U, loc F P ≤ Gal (cyc (l ^ 2))
  aux : ∃ n : ℕ, n.Prime ∧ 50 < n ∧ n ≠ l ∧ ∀ P ∈ U, (n : Zb) ∉ P ∧ loc F P ≤ Gal (cyc n)
variable {l : ℕ} [Fact l.Prime]
def eb (l : ℕ) [Fact l.Prime] (g : G) : kl l := residue (Ol l) (EllipticTateModule.zO l (EllipticTateModule.ez l g))
def zk (l : ℕ) [Fact l.Prime] (a : ZMod l) : kl l := (a.val : kl l)
def ImA (F : Fld) (ρb : Rep 2 (kl l)) : Prop := ∃ X : GL (Fin 2) (kl l),
  (∀ g ∈ Gal F ⊓ Gal (cyc l), ∃ s : Matrix (Fin 2) (Fin 2) (ZMod l),
    (X * ρb g * X⁻¹).val = s.map (zk l)) ∧
  ∀ s : Matrix (Fin 2) (Fin 2) (ZMod l), s.det = 1 → ∃ g ∈ Gal F ⊓ Gal (cyc l),
    (X * ρb g * X⁻¹).val = s.map (zk l)
def ImB (F : Fld) (ρb : Rep 2 (kl l)) : Prop := ∃ (M : Fld) (θ : G → (kl l)ˣ), EllipticTateModule.IsQuadraticExtensionFld F M ∧
  (∀ s ∈ Gal (kp F), ∀ g ∈ Gal M, s * g * s⁻¹ ∈ Gal M) ∧ EllipticTateModule.Mon F M θ ρb ∧
  (∃ s ∈ Gal F ⊓ Gal (cyc l), s ∉ Gal M) ∧ ∃ g ∈ Gal M ⊓ Gal (cyc l), l ≤ orderOf (θ g) + 1
def Gen (F : Fld) (ρb : Rep 2 (kl l)) : Prop := ∃ σ : G, (∀ x : G, x * σ * x⁻¹ ∈ Gal F) ∧ eb l σ ^ 12 ≠ 1 ∧
  ∀ (x s : G) (α β α' β' : kl l), InducesComplexConjugation F s → (ρb (x * σ * x⁻¹)).val.charpoly = (X - C α) * (X - C β) →
    (ρb (s * (x * σ * x⁻¹) * s⁻¹)).val.charpoly = (X - C α') * (X - C β') →
    α ≠ eb l σ * β ∧ α * α' ≠ eb l σ ^ 2 * (β * β') ∧ α * α' ≠ eb l σ ^ 4 * (β * β')
structure Tg₀ (F : Fld) (U : Set (Ideal Zb)) (R : Rep 2 (Ol l)) : Prop where
  rep : IsRep (Gal F) R
  det : ∀ g ∈ Gal F, eps l g * (gen R g).val.det = 1
  unr : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → Unram F P R
  box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box 2 1 F P R
  img : ImA F (red R) ∨ ImB F (red R)
  gen : Gen F (red R)
structure IsLiftingTarget (F : Fld) (U : Set (Ideal Zb)) (R : Rep 2 (Ol l)) : Prop extends Tg₀ F U R where
  triv : ∀ P ∈ U, ∀ g ∈ loc F P, red R g = 1
  uni : ∀ P ∈ U, ∀ g ∈ Ine P ⊓ Gal F, ((R g).val - 1) ^ 2 = 0
def Cmp (l : ℕ) (F : Fld) (B : Finset ℕ) (U : Set (Ideal Zb)) (P : Ideal Zb) : Prop :=
  Off B P ∧ P ∉ U ∧ (l : Zb) ∉ P ∧ Spl F P
def HeckeCongruentResidual {F : Fld} [NumberField F] (ι : Ql l ≃+* ℂ) (B : Finset ℕ) (U : Set (Ideal Zb)) (π : Cusp F (Fin 2))
    (ρb : Rep 2 (kl l)) : Prop := ∀ P hP, Cmp l F B U P → ∀ φ, IsFrob F P φ → ∃ H : (Ol l)[X],
  (H.map (algebraMap (Ol l) (Ql l))).map ι.toRingHom = hp2 π P hP ∧ H.map (residue (Ol l)) = (ρb φ⁻¹).val.charpoly
def Lift : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (B : Finset ℕ)
  (U : Set (Ideal Zb)) (π' : Cusp F (Fin 2)) (R : Rep 2 (Ol l)), IsAdmissibleCMField F → Lrg C l F → IsAuxiliaryLevelPlaceSet l F U → IsLiftingTarget F U R → Lev U π' →
  HeckeCongruentResidual ι B U π' (red R) → ∃ π : Cusp F (Fin 2), Lev U π ∧ ∀ P hP, Cmp l F B U P → UnramifiedWithFrobeniusCharpoly ι F P R (hp2 π P hP)
def LGp : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (B : Finset ℕ)
  (U : Set (Ideal Zb)) (π : Cusp F (Fin 2)) (R : Rep 2 (Ol l)), IsAdmissibleCMField F → Lrg C l F → IsAuxiliaryLevelPlaceSet l F U → Tg₀ F U R → Lev U π →
  HeckeCongruentResidual ι B U π (red R) → ∀ P ∈ U, ∀ (hP : P.IsMaximal) (c : ℂ), UEig π P hP c → ∃ c₀ : Ol l, ι (c₀ : Ql l) = c ∧
    ∀ φ, IsFrob F P φ → (red R φ⁻¹).val.charpoly.IsRoot (residue (Ol l) c₀)
end ModularityOverCMFields
