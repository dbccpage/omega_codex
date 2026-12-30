import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.TypeEquationsFromCongruences
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.SemilinearJointEigenvector
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesQuotients
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.ResidualData
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.Occurrence
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.FixedVectors
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KroneckerProduct
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.E
open _root_.TameTaylorWilesSystems hiding Aut
variable {l : ℕ} [Fact l.Prime] {a : ℕ}
structure UD0 {K : Fld} [NumberField K] (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) (ι : Ql l ≃+* ℂ) (wt : (K →+* ℂ) → Fin a → ℤ) :
    Type 1 where
  d : ℕ
  pos : 0 < d
  ξ : 𝒢.Γ →* Matrix (Fin d) (Fin d) (Ql l)
  zero : wt = 0 → d = 1 ∧ ξ = 1
  ξ1 : ∀ w, Gd (PolarisedDeformation.kp K) ∅ w → (l : 𝓞 K) ∉ w.asIdeal → ∀ h, ξ (𝒢.D.i w h) = 1
  int : ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧ ∀ u ∈ 𝒢.U, ∀ i j, ξ u i j ∈ OE E
  deep : ∃ m, ∀ u ∈ 𝒢.U, (∀ w : Pl K, (l : 𝓞 K) ∈ w.asIdeal →
    ∃ w', ¬ Apart (PolarisedDeformation.kp K) w w' ∧ 𝒢.D.p w' u ∈ PrincipalCongruenceSubgroup₅ w' a m) → ∀ i j, ‖(ξ u - 1) i j‖ < 1
  X : Type
  V : X → Submodule (Ql l) (𝒢.Γ → Fin 𝒢.n × Fin d → Ql l)
  stab : ∀ x w, Gd (PolarisedDeformation.kp K) ∅ w → ∀ h, ∀ f ∈ V x, 𝒢.D.act ξ w h f ∈ V x
  span : ∀ Q J η, IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η →
    𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ ξ) Q J η ≤ ⨆ x, V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ ξ) Q J η
  r : X → Rep a (Ol l)
  cont : ∀ x, IsRep (Gal K) (r x)
  ss : ∀ x, AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen (r x))
  pol : ∀ x, PolarisedDeformation.Pol (PolarisedDeformation.kp K) K (eps l) (gen (r x))
  inert : ∀ x (P : Ideal Zb), P.IsMaximal → ¬ PolarisedDeformation.Spl K P → Unram K P (r x)
  sph : ∀ x w P, Gd (PolarisedDeformation.kp K) ∅ w → Ov w P → (l : Zb) ∉ P → V x ⊓ Iso (𝒢.D.tr w _ _) (Kx w a) 1 ≠ ⊥ →
    Unram K P (r x) ∧ ∀ ϖ φ, Unif ϖ → IsFrob K P φ → ∀ f ∈ V x ⊓ Iso (𝒢.D.tr w _ _) (Kx w a) 1,
      hkR (𝒢.D.tr w _ _) (Kx w a) (Kx w a) 1 (diagonalPowerOnSet ϖ (firstS a 1)) f = (gen (r x) φ⁻¹).val.trace • f
  gd : X → Prop
  π : X → Cusp K (Fin a)
  up : ∀ x, Irr (Gal K) (gen (r x)) → gd x
  mem : ∀ x, gd x → IsConjSelfDualSphericalInert wt (π x)
  att : ∀ x, gd x → IsAttachedHalfExponent (π x) ι (hf a) (r x)
  desc : ∀ σ, IsConjSelfDualSphericalInert wt σ → ∃ x, gd x ∧ π x = σ
  loc : ∀ x w, gd x → Gd (PolarisedDeformation.kp K) ∅ w → V x ≤ Submodule.span (Ql l)
    {f | ∃ φ : ((π x).loc w).Y →ₛₗ[ι.symm.toRingHom] (𝒢.Γ → Fin 𝒢.n × Fin d → Ql l), (∀ y, φ y ∈ V x) ∧
      (∀ h y, φ (((π x).loc w).π h y) = 𝒢.D.act ξ w h (φ y)) ∧ ∃ y, f = φ y}
  glob : ∀ x Q J η, gd x → IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η →
    (∀ w ∈ Q, Iso ((π x).loc w).π (J w) (fun g => ι (η w g)) ≠ ⊥) →
    (∀ w, Gd (PolarisedDeformation.kp K) ∅ w → (∀ w' ∈ Q, Apart (PolarisedDeformation.kp K) w w') → ((π x).loc w).Sph) →
    V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ ξ) Q J η ≠ ⊥

def UnitaryFormsExistEveryRank : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ), 1 < a →
  IsDefiniteUnitaryBaseField l a K → ∃ 𝒢 : DefiniteUnitaryGroupDatum l a K ∅, 𝒢.n = 1 ∧ (∀ g, 𝒢.ρ g = 1) ∧ ∀ wt, IsDominantConjSelfDualWeight wt → Nonempty (UD0 𝒢 ι wt)
namespace T
def AutOf0 : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (T : Finset (Ideal Zb)) (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) (𝒟 : UD0 𝒢 ι 0)
  (Q : Finset (Pl K)) (J : ∀ w : Pl K, Subgroup (Gv w a)) (E : Cf l), 1 < a → PolarisedDeformation.Fd K →
  (∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P → (l : Zb) ∉ P ∧ ∀ w ∈ Q, ¬ Ov w P) →
  (∀ P ∈ T, P.IsMaximal) → FiniteDimensional ℚ_[l] E → (∀ g i j, 𝒢.ρ g i j ∈ OE E) →
  Small (OE E) 𝒢.Δ (𝒢.D.levelAtPlaces Q J) → (∀ w ∈ Q, Gd (PolarisedDeformation.kp K) ∅ w) →
  ∃ D' : Fac (PolarisedDeformation.kp K) K T a 𝒢.Γ (𝒢.D.levelAtPlaces Q J), D'.i = 𝒢.D.i ∧ D'.p = 𝒢.D.p ∧
    ∀ η : ∀ w : Pl K, Gv w a → OE E, IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun w g => (η w g : Ql l)) →
    ∃ (τ : 𝒢.Γ → Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (OE E)) (𝒜 : AutomorphyLifting.LR.Aut D' 𝒢.Δ E τ)
      (e : 𝒜.X ≃ 𝒟.X), (∀ g i j, (τ g i j : Ql l) =
        (∏ w ∈ Q, (η w (𝒢.D.p w g⁻¹) : Ql l)) * 𝒢.τ 𝒟.ξ g i j) ∧
      ∀ x, 𝒜.V x = 𝒟.V (e x) ∧ 𝒜.r x = 𝒟.r (e x)
def CongB0 : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (𝒢 : DefiniteUnitaryGroupDatum l a K ∅)
  (wt wt' : (K →+* ℂ) → Fin a → ℤ) (𝒟 : UD0 𝒢 ι wt) (𝒟' : UD0 𝒢 ι wt') (Q : Finset (Pl K))
  (J : ∀ w : Pl K, Subgroup (Gv w a)) (η η' : ∀ w : Pl K, Gv w a → Ql l), PolarisedDeformation.Fd K → 𝒢.n = 1 → (∀ g, 𝒢.ρ g = 1) →
  IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η → IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η' → Small (Ol l) 𝒢.Δ (𝒢.D.levelAtPlaces Q J) →
  (∀ w ∈ Q, ∀ g ∈ J w, ‖η w g - 1‖ < 1 ∧ ‖η' w g - 1‖ < 1) →
  (∀ u ∈ 𝒢.D.levelAtPlaces Q J, (∀ i j, ‖(𝒟.ξ u - 1) i j‖ < 1) ∧ ∀ i j, ‖(𝒟'.ξ u - 1) i j‖ < 1) →
  ∀ x, 𝒟.V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η ≠ ⊥ →
    ∃ x', 𝒟'.V x' ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟'.ξ) Q J η' ≠ ⊥ ∧ HasSameResidualTraces K (red (𝒟.r x)) (𝒟'.r x')
def Out0 : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (𝒢 : DefiniteUnitaryGroupDatum l a K ∅)
  (wt : (K →+* ℂ) → Fin a → ℤ) (𝒟 : UD0 𝒢 ι wt) (Q : Finset (Pl K)) (J : ∀ w : Pl K, Subgroup (Gv w a))
  (η : ∀ w : Pl K, Gv w a → Ql l) (x : 𝒟.X) (w : Pl K), 𝒟.gd x → IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η →
  𝒟.V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η ≠ ⊥ →
  (∀ P, Gd (PolarisedDeformation.kp K) ∅ w → (∀ w' ∈ Q, Apart (PolarisedDeformation.kp K) w w') → Ov w P → PolarisedDeformation.Sph (𝒟.π x) P) ∧
  (w ∈ Q → IsCompact (J w : Set (Gv w a)) → ∃ z ≠ 0, ∀ h ∈ J w, ((𝒟.π x).loc w).π h z = ι (η w h) • z)
end T

def T.TaylorWilesSystemExistsEveryRank : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) [NumberField L]
  (T : Finset (Ideal Zb)) (ρb : Rep a (kl l)) (Γ : Type) [Group Γ] (U Δ : Subgroup Γ)
  (D : Fac F L T a Γ U) (ι : Type) [Fintype ι] [DecidableEq ι] (κ : Type) [Finite κ]
  (τ : κ → Γ → Matrix ι ι (OE E)) (𝒜 : ∀ k, AutomorphyLifting.LR.Aut D Δ E (τ k)) (S : κ → Ideal Zb → Rep a (Ol l) → Prop),
  Res F L T E ρb → (∀ g ∈ Gal L, ∀ α, (ρb g).val.charpoly.IsRoot α → α ∈ (rs E).range) →
  2 ^ a < Nat.card (rs E).range →
  (∀ k k', ∀ u ∈ U, ∀ i j, τ k u i j - τ k' u i j ∈ maximalIdeal (OE E)) →
  (∀ k x Q b χ, Adm F T Q b χ → (𝒜 k).OccursAtLevel Q b χ x → ∀ σ ∈ Lifts (Gal L) ρb,
    AutomorphyLiftingStatement.Iso (Gal L) (gen σ) (gen ((𝒜 k).r x)) → ∀ P ∈ T, S k P σ) →
  (∃ k x, (𝒜 k).OccursAtLevel ∅ 0 1 x ∧ HasSameResidualTraces L ρb ((𝒜 k).r x)) →
  ∃ (d : ℕ) (M₀ : κ → PolarisedDeformation.HeckeModule E (Gal L) a (Fin d → OE E)), PolarisedDeformation.Sys F L T ρb S M₀ ∧
    ∀ k, (∀ z, ∃ x, (𝒜 k).OccursAtLevel ∅ 0 1 x ∧ AutomorphyLiftingStatement.Iso (Gal L) (gen ((M₀ k).r z)) (gen ((𝒜 k).r x))) ∧
      ∀ x, (𝒜 k).OccursAtLevel ∅ 0 1 x → HasSameResidualTraces L ρb ((𝒜 k).r x) →
        ∃ z, AutomorphyLiftingStatement.Iso (Gal L) (gen ((M₀ k).r z)) (gen ((𝒜 k).r x))
section
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
def SystemSmallAuxiliaryLevel : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι (π' : Cusp K (Fin a)) R'
  (P₃ : Ideal Zb) (T : Finset (Ideal Zb)), Known K ι π' R' → P₃.IsMaximal → Spl K P₃ → (l : Zb) ∉ P₃ →
  Cov l K T {P | Same (kp K) P₃ P} → ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧ ∀ E, E₀ ≤ E →
    Res (kp K) K T E (red R') → ∃ (d : ℕ) (M₀ : Unit → HeckeModule E (Gal K) a (Fin d → OE E)),
      Sys (kp K) K T (red R') (fun _ P σ => (l : Zb) ∈ P → TameTaylorWilesSystems.Box a (a - 1) K P σ) M₀ ∧
      (∃ x, AutomorphyLiftingStatement.Iso (Gal K) (gen R') (gen ((M₀ ()).r x))) ∧
      ∀ x, ∃ π : Cusp K (Fin a), Out ι π ((M₀ ()).r x) {P | Same (kp K) P₃ P}
def SystemLargePrime : Prop := ∀ a : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι
  (π' : Cusp K (Fin a)) R' (Y : TameTypeData l a) (T : Finset (Ideal Zb)), Known K ι π' R' →
  Lrg C l K → Y.Ok K ∅ (red R') → Y.T ⊆ T → Cov l K T (Y.U K) →
  ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧ ∀ E, E₀ ≤ E → Res (kp K) K T E (red R') →
    ∃ (d : ℕ) (M₀ : Bool → HeckeModule E (Gal K) a (Fin d → OE E)), Sys (kp K) K T (red R') (Y.S K) M₀ ∧
      ∀ b x, ∃ π : Cusp K (Fin a), Out ι π ((M₀ b).r x) (Y.U K) ∧ Y.Lev ι b π
def CuspFormLocalPropertyEveryRank : Prop := ∀ n : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι
  (π : Cusp K (Fin n)) (R : Rep n (Ol l)) (P : Ideal Zb) (s : ℕ) (b : Fin s → ℕ) (τ : G), Rg π → π.Wt 0 →
  IsAttachedHalfExponent π ι (hf n) R → IsDefiniteUnitaryBaseField l n K → Lrg C l K → Irr (Gal K) (red R) →
  (∀ P' : Ideal Zb, (l : Zb) ∈ P' → P'.IsMaximal → Sph π P') → (l : Zb) ∉ P → Spl K P → loc K P ≤ Gal (cyc l) →
  (∀ g ∈ loc K P, red R g = 1) → TameTaylorWilesSystems.GeneratesProLInertia l K P τ → HasParahoricFixedVector π P b → TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen R τ).val
def CongruenceWeightZero : Prop := ∀ n : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (π : Cusp K (Fin n)) (r : Rep n (Ol l)) (U : Set (Ideal Zb)), Rg π → π.Wt 0 → IsDefiniteUnitaryBaseField l n K → Lrg C l K →
  IsAttachedHalfExponent π ι (hf n) r → Irr (Gal K) (red r) → IsSplitPlaceSetAwayFromEll l K U → (∀ P ∈ U, HasIwahoriFixedVector π P ∧ loc K P ≤ Gal (cyc l)) →
  (∀ P : Ideal Zb, P.IsMaximal → P ∉ U → Sph π P) →
  ∃ (π₁ : Cusp K (Fin n)) (r₁ : Rep n (Ol l)), W0 π₁ ∧ IsAttachedHalfExponent π₁ ι (hf n) r₁ ∧ AutomorphyLiftingStatement.Iso (Gal K) (red r₁) (red r) ∧
    (∀ P ∈ U, ∃ X, IsUnlinkedPrincipalSeries π₁ P X) ∧ ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → Sph π₁ P
def JacobiSumWeightsMetabelianRigidity : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (π : Cusp K (Fin n)) (r : Rep n (Ol l)) (U : Set (Ideal Zb)) (wt : (K →+* ℂ) → Fin n → ℤ), Rg π → IsDefiniteUnitaryBaseField l n K →
  IsDominantConjSelfDualWeight wt → IsAttachedHalfExponent π ι (hf n) r →
  Irr (Gal K) (red r) → IsSplitPlaceSetAwayFromEll l K U → (∀ P ∈ U, HasIwahoriFixedVector π P ∧ loc K P ≤ Gal (cyc (l ^ n))) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → n ≤ GaloisComparison.qq K P) →
  (∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → Sph π P) →
  ∃ (π₃ : Cusp K (Fin n)) (r₃ : Rep n (Ol l)), IsUnitaryConjSelfDual π₃ ∧ π₃.Wt wt ∧ IsAttachedHalfExponent π₃ ι (hf n) r₃ ∧
    AutomorphyLiftingStatement.Iso (Gal K) (red r₃) (red r) ∧ ∀ P : Ideal Zb, P.IsMaximal →
      ((P ∈ U ∨ (l : Zb) ∈ P) → ∃ X, IsUnlinkedPrincipalSeries π₃ P X) ∧ (P ∉ U → (l : Zb) ∉ P → Sph π₃ P)
end
end AutomorphyLifting.E
end
end
section

open scoped NumberField Classical Matrix Pointwise
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.UnitaryFormTowers
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace AutomorphyLifting.E
namespace UnitaryLevelSystemAllRanks
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

variable {a : ℕ}

theorem occ_of_inf_parahoric_ne_bot_everyRank {ι : Ql l ≃+* ℂ} (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) (𝒟 : UD0 𝒢 ι 0)
    {T : Finset (Ideal Zb)} (Q : Finset (Pl K)) (J : ∀ w : Pl K, Subgroup (Gv w a)) {w : Pl K} (hw : w ∉ Q)
    (b : Fin a → ℕ) (D' : Fac (PolarisedDeformation.kp K) K T a 𝒢.Γ (𝒢.D.levelAtPlaces Q J)) (hDp : D'.p = 𝒢.D.p) {E : Cf l}
    {τ : 𝒢.Γ → Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (OE E)} (𝒜 : AutomorphyLifting.LR.Aut D' 𝒢.Δ E τ)
    (e : 𝒜.X ≃ 𝒟.X) (hτ : ∀ g i j, (τ g i j : Ql l) = 𝒢.τ 𝒟.ξ g i j) (hV : ∀ x, 𝒜.V x = 𝒟.V (e x))
    (x : 𝒜.X) (hg : 𝒟.V (e x) ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) (insert w Q) (Function.update J w (Par w b)) 1 ≠ ⊥) :
    𝒜.OccursAtLevel {w} (fun _ => b) 1 x := by
  unfold AutomorphyLifting.LR.Aut.OccursAtLevel
  rw [hV]
  convert hg using 2
  unfold Fac.S Fac.CharacterIsotypicForms
  rw [levelAtPlaces_insert 𝒢.D Q J hw]
  have hl : D'.lev {w} (fun _ => b) = 𝒢.D.levelAtPlaces Q J ⊓ (Par w b).comap (𝒢.D.p w) := by
    simp [Fac.lev, hDp]
  rw [hl]
  congr 1
  funext g
  simp only [Finset.prod_singleton, Pi.one_apply, Finset.prod_const_one, one_smul]
  have : chB w b (1 : Fin a → Fv w → Ql l) (D'.p w g⁻¹) = 1 := by simp [chB]
  rw [this, one_smul]
  ext i j
  simp [hτ]

theorem step1 (hU : UnitaryFormsExistEveryRank) (hA : T.AutOf0) (hI : AutomorphyLifting.LR.T.InterpolationModPower) (hAt : At) (hLo : PolarisedDeformation.K.Lo)
    (hGl : BaseChangeAndInduction.Glob) {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)}
    {R : Rep n (Ol l)} {P : Ideal Zb} (hP : P.IsMaximal) (β : SymplecticTransfer.Blocks n) (k : ℕ)
    (hRg : Rg π) (hW : π.Wt 0) (hAtt : IsAttachedHalfExponent π ι (hf n) R) (hln : n < l) (hB : IsDefiniteUnitaryBaseField l n K)
    (hIrr : Irr (Gal K) (red R)) (hlP : (l : Zb) ∉ P) (hsP : PolarisedDeformation.Spl K P)
    (hfix : AutomorphicRepresentationsGL.Fixes (π.loc (PolarisedDeformation.pt K P hP).v) (AutomorphicTensorProduct.Par _ β))
    (hq : Ideal.absNorm (PolarisedDeformation.pt K P hP).v.asIdeal ≡ 1 [MOD l ^ k]) :
    ∀ g ∈ Ine P ⊓ Gal K, tyI (fun j : Fin n => (Finset.univ.filter fun i => (β.blk i : ℕ) = j).card)
      (fun _ => (1 : Ol l)) (R g).val ≤ Ideal.span {(l : Ol l) ^ (k - 1)} := by
  have hn0 : 0 < n := lt_trans zero_lt_one hRg.one
  have hunit : π.Unitary := hRg.conjSelfDual₂.1
  have hfd : FiniteDimensional ℚ K := inferInstance
  obtain ⟨B, hB'⟩ := (hLo n K π P hn0 hRg.fd hunit).2.2.1
  obtain ⟨S⟩ := UnitaryLevelSystem.setup0_ex (l := l) hP hlP hsP B
  obtain ⟨wP, hwP⟩ : ∃ w : Pl K, (PolarisedDeformation.pt K P hP).v = w := ⟨_, rfl⟩
  have hapP : ∀ w ∈ S.Q, Apart (PolarisedDeformation.kp K) w wP := fun w hw => hwP ▸ S.apP w hw
  have hgdP : Gd (PolarisedDeformation.kp K) S.T wP := hwP ▸ S.gdP
  have hgdP0 : Gd (PolarisedDeformation.kp K) ∅ wP := hwP ▸ S.good_basePlace
  have hsph : ∀ w'' : Pl K, Gd (PolarisedDeformation.kp K) ∅ w'' → Apart (PolarisedDeformation.kp K) w'' wP →
      (∀ q ∈ S.Q, Apart (PolarisedDeformation.kp K) w'' q) → ∀ P'', Ov w'' P'' → Off B P'' := hwP ▸ S.sph
  have hfix' : AutomorphicRepresentationsGL.Fixes (π.loc wP) (AutomorphicTensorProduct.Par wP β) := hwP ▸ hfix
  have hovP : Ov wP P := hwP ▸ liesOver_place₂ hP
  have hq' : Ideal.absNorm wP.asIdeal ≡ 1 [MOD l ^ k] := hwP ▸ hq
  obtain ⟨𝒢, -, -, h𝒢⟩ := hU l n K ι hRg.one hB
  obtain ⟨𝒟⟩ := h𝒢 0 isDominantConjSelfDualWeight_zero
  have hm : ∀ w : Pl K, ∃ m, ∀ m', m ≤ m' → ∀ ψ : Gv w n → ℂ, (∀ g, ψ g = 1) →
      Iso (π.loc w).π (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) m') ψ ≠ ⊥ := fun w => iso_deep (hGl K n π w hn0).1
  choose mf hmf using hm
  set M := 1 + S.Q.sup mf
  have hM1 : 1 ≤ M := Nat.le_add_right 1 _
  have hMw : ∀ w ∈ S.Q, mf w ≤ M := fun w hw => (Finset.le_sup hw).trans (Nat.le_add_left _ _)
  set J : ∀ w : Pl K, Subgroup (Gv w n) := fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin n) M
  obtain ⟨E₁, hE₁, hρ₁⟩ := 𝒢.int
  obtain ⟨E, hE₁E, hE, hOver⟩ := exists_over K hfd hAtt.1 E₁ hE₁
  have hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E := fun g i j => by
    have := LocalLiftingRing.mem_coefficientRing_iff.1 (hρ₁ g i j)
    exact LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hE₁E this.1, this.2⟩
  have hsm := small 𝒢 E S.Q S.gd hM1 S.w₀Q S.l₀
  obtain ⟨D', hDi, hDp, hη⟩ := hA l n K ι S.T 𝒢 𝒟 S.Q J E hRg.one hRg.fd S.out S.maxT hE hρE hsm S.gd
  have hAdm : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ S.Q J (fun w g => (((fun _ _ => (1 : OE E)) : ∀ w : Pl K, Gv w n → OE E) w g : Ql l)) := by
    refine ⟨fun w hw => ⟨S.gd w hw, principalCongruenceSubgroupGL_le_Kx M, by simp, fun _ _ _ _ => by simp, M, principalCongruence_le_principalCongruenceGL M, fun _ _ => by simp⟩,
      S.pw⟩
  obtain ⟨τ, 𝒜, e, hτ, hx⟩ := hη (fun _ _ => 1) hAdm
  obtain ⟨x₀, hgd₀, hx₀⟩ := 𝒟.desc π ⟨hRg.conjSelfDual₂, hW, fun P' hP' hs => (hRg.gd P' hP').resolve_left hs⟩
  set x := e.symm x₀
  have hex : e x = x₀ := e.apply_symm_apply x₀
  have hwQ : wP ∉ S.Q := fun h => not_apart_self wP (hapP wP h)
  set blk : Fin n → ℕ := fun i => (β.blk i : ℕ)
  set J' := Function.update J wP (Par wP blk)
  have hAdm' : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ (insert wP S.Q) J' (1 : ∀ w : Pl K, Gv w n → Ql l) := by
    refine ⟨fun w hw => ?_, fun w hw w' hw' hne => ?_⟩
    · rcases Finset.mem_insert.1 hw with e1 | hw
      · subst e1
        refine ⟨hgdP0, ?_, rfl, fun _ _ _ _ => by simp, 1, ?_, fun _ _ => rfl⟩
        · simp only [J', Function.update_self]; exact parahoric_le_integral _
        · simp only [J', Function.update_self]; exact principalCongruence_le_parahoric le_rfl _
      · have hne : w ≠ wP := fun e => hwQ (e ▸ hw)
        refine ⟨S.gd w hw, ?_, rfl, fun _ _ _ _ => by simp, M, ?_, fun _ _ => rfl⟩
        · simp only [J', Function.update_of_ne hne]; exact principalCongruenceSubgroupGL_le_Kx M
        · simp only [J', Function.update_of_ne hne]; exact principalCongruence_le_principalCongruenceGL M
    · rcases Finset.mem_insert.1 hw with e1 | hw <;> rcases Finset.mem_insert.1 hw' with e2 | hw'
      · exact absurd (e1.trans e2.symm) hne
      · rw [e1]; exact apart_symm (hapP w' hw')
      · rw [e2]; exact hapP w hw
      · exact S.pw w hw w' hw' hne
  have hglob := 𝒟.glob x₀ (insert wP S.Q) J' (1 : ∀ w : Pl K, Gv w n → Ql l) hgd₀ hAdm' (fun w hw => ?_) (fun w hgd hap => ?_)
  rotate_left
  · rw [hx₀]
    rcases Finset.mem_insert.1 hw with e1 | hw
    · subst e1
      simp only [J', Function.update_self]
      exact iso_par β hfix' _ fun _ => by simp
    · have hne : w ≠ wP := fun e => hwQ (e ▸ hw)
      simp only [J', Function.update_of_ne hne]
      exact hmf w M (hMw w hw) _ fun _ => by simp
  · rw [hx₀]
    obtain ⟨P'', hP'', e''⟩ := WeilDeligneTheory.exists_over K w
    have hov : Ov w P'' := ⟨hP'', e''⟩
    have hoff := hsph w hgd (hap wP (Finset.mem_insert_self _ _))
      (fun q hq => hap q (Finset.mem_insert_of_mem hq)) P'' hov
    obtain ⟨hP''', hsph⟩ := hB' P'' hP'' hoff
    rwa [(liesOver_iff_place_eq w hP''').1 hov] at hsph
  have hτ' : ∀ g i j, (τ g i j : Ql l) = 𝒢.τ 𝒟.ξ g i j := fun g i j => by rw [hτ]; simp
  have hocc := occ_of_inf_parahoric_ne_bot_everyRank 𝒢 𝒟 S.Q J hwQ blk D' hDp 𝒜 e hτ' (fun y => (hx y).1) x (by rwa [hex])
  have hAx : IsAttachedHalfExponent π ι (hf n) (𝒜.r x) := by
    have h := 𝒟.att x₀ hgd₀
    rw [hx₀] at h
    rw [(hx x).2, hex]; exact h
  have hIso : AutomorphyLiftingStatement.Iso (Gal K) (gen R) (gen (𝒜.r x)) :=
    ((((hAt l n K ι π (hf n) R).2 hn0 hunit hAtt).2.2.2.1 _ hAx).2.1 (TensorProductLifting.irr_gen hIrr))
  have hAdmI : Adm (PolarisedDeformation.kp K) S.T {wP} (fun _ => blk) (1 : ∀ w : Pl K, Fin n → Fv w → Ql l) := by
    refine ⟨fun w hw => ?_, fun w hw w' hw' hne => ?_⟩
    · rw [Finset.mem_singleton] at hw; subst hw
      exact ⟨hgdP, fun i j h => β.mono h, blk_lt β, fun _ => isTameChar_one⟩
    · rw [Finset.mem_singleton] at hw hw'; exact absurd (hw.trans hw'.symm) hne
  intro g hg
  have := hI l n E (PolarisedDeformation.kp K) K S.T (red R) 𝒢.Γ (𝒢.D.levelAtPlaces S.Q J) 𝒢.Δ D' _ τ 𝒜 wP P (fun _ => blk) k 1 x R
    hRg.fd.1 hE (fun P' hP' hout => (S.out P' hP' hout).1) hOver hIrr hAdmI hovP hq'
    (by simpa using hln.le) hocc ⟨hAtt.1, fun _ _ => rfl⟩ hIso g hg
  exact this

end UnitaryLevelSystemAllRanks
end AutomorphyLifting.E
end
section

open scoped Matrix Classical NumberField Kronecker
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedSectionVars false

namespace AutomorphyLifting
namespace E
namespace AutomorphicCongruenceAllRanks
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.S1
noncomputable section

theorem ps_field0 (hF : _root_.TameTaylorWilesSystems.T.FinIdx) (hU : _root_.TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : _root_.TameTaylorWilesSystems.T.Jac)
    (hPs : _root_.TameTaylorWilesSystems.T.Psi) (hL : _root_.TameTaylorWilesSystems.T.PrincipalSeriesOfTraces) (hG : BaseChangeAndInduction.Glob) {l a : ℕ} [Fact l.Prime]
    (ι : Ql l ≃+* ℂ) (K : Fld) [NumberField K]
    (ha1 : 0 < a) (π : AutomorphicRepresentationsGL.Cusp K (Fin a)) (R : Rep a (Ol l))
    (hcont : IsRep (Gal K) R) (hc : AutomorphyLifting.E.LocalGlobalCompatibleEveryRank π ι R)
    (w : Pl K) (P : Ideal Zb) (hw : Ov w P) (hl : (l : Zb) ∉ P) (hs : PolarisedDeformation.Spl K P)
    {M : Type} [AddCommGroup M] [Module (Ql l) M] (τ : Representation (Ql l) (Gv w a) M)
    (W : Submodule (Ql l) M)
    (hW : W ≤ Submodule.span (Ql l) {f | ∃ φ : (π.loc w).Y →ₛₗ[ι.symm.toRingHom] M, (∀ y, φ y ∈ W) ∧
      (∀ h y, φ ((π.loc w).π h y) = τ h (φ y)) ∧ ∃ y, f = φ y})
    (ϖ : (Fv w)ˣ) (b : Fin a → ℕ) (hb : ∀ i, b i < a) (χ : Fin a → Fv w → Ql l) (u : ℕ → Ql l)
    (hϖ : Unif ϖ) (hmono : Monotone b) (hχ : ∀ j, IsTameChar w (χ j))
    (hdist : ∀ i j, b i ≠ b j → ∃ y, Valued.v y = 1 ∧ χ ⟨b i, hb i⟩ y ≠ χ ⟨b j, hb j⟩ y)
    (hpar : W ⊓ Iso τ (Par w b) (chB w b χ) ≠ ⊥) (f : M)
    (hf : f ∈ W ⊓ Iso τ (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) fun i => χ ⟨b i, hb i⟩)) (hf0 : f ≠ 0)
    (hu : ∀ j ≤ a, u j ≠ 0 ∧ hkR τ (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) fun i => χ ⟨b i, hb i⟩)
      (diagonalPowerOnSet ϖ (firstS a j)) f = u j • f) :
    PSg w P R ϖ (fun i => χ ⟨b i, hb i⟩)
      fun i => (Ideal.absNorm w.asIdeal : Ql l) ^ i.val * u (i + 1) / u i := by
  have hP := hw.1
  obtain rfl : (PolarisedDeformation.pt K P hP).v = w := place_eq_of_over hw hP
  set x := PolarisedDeformation.pt K P hP
  obtain ⟨hgood, hgen, hgp, -⟩ := hG K a π x.v ha1
  obtain ⟨y, hy, hy0, hyu⟩ := eig_vec hF hU ι (π.loc x.v) hgood τ W hW (fun i => χ ⟨b i, hb i⟩)
    (fun i => hχ _) ϖ hϖ u hf hf0 (fun j hj => (hu j hj).2)
  obtain ⟨ξ, hξc, hξs, hξu, hξϖ⟩ := hJ x a (π.loc x.v) (fun i t => ι (χ ⟨b i, hb i⟩ t)) ϖ (fun j => ι (u j))
    hgood (fun i => tame_map ι (hχ _)) hϖ y hy hy0
    (fun j hj => ⟨fun e => (hu j hj).1 (ι.injective (e.trans (map_zero ι).symm)), hyu j hj⟩)
  have hunl := hPs x a (π.loc x.v) (AutomorphicTensorProduct.ψv x.v) b hb (fun j t => ι (χ j t)) ξ hgp hgood hgen hmono
    (fun j => tame_map ι (hχ j)) (fun i j hij => by
      obtain ⟨t, ht, hne⟩ := hdist i j hij; exact ⟨t, ht, fun e => hne (ι.injective e)⟩)
    (par_ne hF ι (π.loc x.v) hgood τ W hW b χ hχ hpar) hξc hξs
  obtain ⟨hfin, htr⟩ := ((hc.2 P hP hl).2 hs).2 ξ hξc hξs hunl
  let ξ' : Fin a → (Fv x.v)ˣ →* (Ql l)ˣ := fun i =>
    (Units.map ι.symm.toRingHom.toMonoidHom).comp (ξ i * BaseChangeAndInduction.nu x ((1 - (a : ℂ)) / 2))
  have hξ'v : ∀ i t, ((ξ' i t : (Ql l)ˣ) : Ql l) =
      ι.symm ((ξ i t : ℂ) * (BaseChangeAndInduction.nu x ((1 - (a : ℂ)) / 2) t : ℂ)) := fun i t => by simp [ξ']
  have hps := hL l a K x.v P R ϖ ξ' (fun i => χ ⟨b i, hb i⟩) hw (isRep_mono hcont inf_le_right) hϖ
    (fun i => hχ _) (fun i t ht => by
      have h1 : (BaseChangeAndInduction.nu x ((1 - (a : ℂ)) / 2) t : ℂ) = 1 := by
        rw [show BaseChangeAndInduction.nu x ((1 - (a : ℂ)) / 2) t = 1 from WeilDeligneTheory.E.normQuasicharacter_eq_one_of_valued_eq_one _ ht]; simp
      erw [hξ'v, hξu i t ht, h1, mul_one, RingEquiv.symm_apply_apply])
    hfin (fun g hg t ht => by
      obtain ⟨hW', ht'⟩ := rc_unit hP t ht
      subst ht'
      have h := htr ⟨g, hW'⟩
      apply ι.injective
      rw [h, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      erw [hξ'v, RingEquiv.apply_symm_apply]
      simp only [WeilDeligneTheory.chQ, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos hW']
      simp [MonoidHom.mul_apply]
      rfl)
  convert hps using 1
  funext i
  erw [hξ'v, nu_pi x hϖ]
  have h := hξϖ i
  have e : (Ideal.absNorm x.v.asIdeal : ℂ) ^ (-((1 - (a : ℂ)) / 2)) =
      (Ideal.absNorm x.v.asIdeal : ℂ) ^ (((a : ℂ) - 1) / 2) := by congr 1; ring
  rw [e, h]
  simp [map_div₀]
  rfl

end

theorem autOf0' (hGal : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (hF : _root_.TameTaylorWilesSystems.T.FinIdx) (hU : _root_.TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : _root_.TameTaylorWilesSystems.T.Jac)
    (hPs : _root_.TameTaylorWilesSystems.T.Psi) (hL : _root_.TameTaylorWilesSystems.T.PrincipalSeriesOfTraces) (hG : BaseChangeAndInduction.Glob) : AutomorphyLifting.E.T.AutOf0 := by
  intro l a _ K _ ι T 𝒢 𝒟 Q J E ha1 hFd hT hTmax hE hρE hsmall hQ
  obtain ⟨-, hξ⟩ := 𝒟.zero rfl
  have hHT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q := fun P hP ho =>
    ⟨fun P' h => absurd h (Finset.notMem_empty _), (hT P hP ho).1, (hT P hP ho).2⟩
  have hG0 : ∀ w : Pl K, Gd (PolarisedDeformation.kp K) T w → Gd (PolarisedDeformation.kp K) ∅ w := fun w hw => goodPlace_base_of_goodPlace hHT hw
  let D' := restrictedFactorDatum 𝒢.D (levelAtPlaces_le 𝒢.D Q J) hG0 (localInclusion_mem_levelAtPlaces 𝒢.D J hHT hQ)
  refine ⟨D', rfl, rfl, fun η hη => ?_⟩
  have hcmp : ∀ x, 𝒟.gd x → AutomorphyLifting.E.LocalGlobalCompatibleEveryRank (𝒟.π x) ι (𝒟.r x) := fun x hx =>
    (hGal l a K ι (𝒟.π x) (by omega) hFd (𝒟.mem x hx).conjSelfDual₂ ⟨0, (𝒟.mem x hx).wt⟩).2 (𝒟.r x) (𝒟.att x hx) (𝒟.ss x)
  have hact : ∀ w h, 𝒢.D.act 𝒟.ξ w h = 𝒢.D.tr w (Ql l) (Fin 𝒢.n × Fin 𝒟.d) h :=
    fun w h => act_one 𝒢.D 𝒟.ξ hξ w h
  have hloc : ∀ x (w : Pl K), 𝒟.gd x → Gd (PolarisedDeformation.kp K) ∅ w → 𝒟.V x ≤ Submodule.span (Ql l)
      {f | ∃ φ : ((𝒟.π x).loc w).Y →ₛₗ[ι.symm.toRingHom] (𝒢.Γ → Fin 𝒢.n × Fin 𝒟.d → Ql l),
        (∀ y, φ y ∈ 𝒟.V x) ∧ (∀ h y, φ (((𝒟.π x).loc w).π h y) = 𝒢.D.tr w (Ql l) _ h (φ y)) ∧
        ∃ y, f = φ y} := fun x w hx hw => by
    have := 𝒟.loc x w hx hw
    simpa only [hact] using this
  have hmap : ∀ A B : Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (OE E),
      (A * B).map ((↑) : OE E → Ql l) = A.map (↑) * B.map (↑) := fun A B =>
    Matrix.map_mul (f := (OE E).subtype)
  have c1 : cQ 𝒢 E Q η 1 = 1 := Finset.prod_eq_one fun w hw => by
    simpa using (hη.1 w hw).2.2.1
  have cmul : ∀ g ∈ 𝒢.D.levelAtPlaces Q J, ∀ h ∈ 𝒢.D.levelAtPlaces Q J,
      cQ 𝒢 E Q η (g * h) = cQ 𝒢 E Q η g * cQ 𝒢 E Q η h := fun g hg h hh => by
    simp only [cQ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w hw => ?_
    have hgw := ((mem_levelAtPlaces_iff 𝒢.D Q J).1 hg).2 w hw
    have hhw := ((mem_levelAtPlaces_iff 𝒢.D Q J).1 hh).2 w hw
    have hm := (hη.1 w hw).2.2.2.1 (𝒢.D.p w h⁻¹) (by rw [map_inv]; exact inv_mem hhw) (𝒢.D.p w g⁻¹)
      (by rw [map_inv]; exact inv_mem hgw)
    rw [mul_inv_rev, map_mul]
    exact hm.trans (mul_comm _ _)
  have cinv : ∀ w : Pl K, Gd (PolarisedDeformation.kp K) T w → ∀ g h, cQ 𝒢 E Q η (g * 𝒢.D.i w h) = cQ 𝒢 E Q η g :=
    fun w hw g h => by
      simp only [cQ]
      refine Finset.prod_congr rfl fun w' hw' => ?_
      rw [mul_inv_rev, map_mul, map_inv, 𝒢.D.po w w' (hG0 w hw) (hQ w' hw') (apart_Q hHT hw hw') h, inv_one,
        one_mul]
  have tinv : ∀ w : Pl K, Gd (PolarisedDeformation.kp K) T w → ∀ g h, 𝒢.τ 𝒟.ξ (g * 𝒢.D.i w h) = 𝒢.τ 𝒟.ξ g :=
    fun w hw g h => by simp only [DefiniteUnitaryGroupDatum.τ, 𝒢.inv w (hG0 w hw) g h, hξ, MonoidHom.one_apply]
  let 𝒜 : AutomorphyLifting.LR.Aut D' 𝒢.Δ E (integralCoefficientMatrix 𝒢 E Q η hξ hρE) :=
    { X := 𝒟.X
      V := 𝒟.V
      r := 𝒟.r
      rep := ⟨matrix_map_coe_integers_inj 𝒢 E hξ hρE (by
          rw [integralCoefficientMatrix_map, tau_one, c1, one_smul]; ext i j; simp [Matrix.one_apply]; split_ifs <;> rfl),
        fun g hg h hh => matrix_map_coe_integers_inj 𝒢 E hξ hρE (by
          rw [hmap, integralCoefficientMatrix_map, integralCoefficientMatrix_map, integralCoefficientMatrix_map, cmul g hg h hh,
            tau_mul 𝒢 𝒟.ξ (levelAtPlaces_le 𝒢.D Q J hg) (levelAtPlaces_le 𝒢.D Q J hh), smul_mul_smul_comm])⟩
      inv := fun w hw g h => matrix_map_coe_integers_inj 𝒢 E hξ hρE (by
        rw [integralCoefficientMatrix_map, integralCoefficientMatrix_map]
        show cQ 𝒢 E Q η (g * 𝒢.D.i w h) • 𝒢.τ 𝒟.ξ (g * 𝒢.D.i w h) = _
        rw [cinv w hw, tinv w hw])
      small := hsmall
      stab := fun x w hw h f hf => by
        have := 𝒟.stab x w (hG0 w hw) h f hf
        rwa [hact] at this
      span := fun Q' b χ hAd => by
        rw [S_eq hHT 𝒢.D D' rfl J rfl (fun w g => (η w g : Ql l)) 𝒢.Δ (𝒢.τ 𝒟.ξ) _
          (fun g => integralCoefficientMatrix_map 𝒢 E Q η hξ hρE g) hAd]
        exact 𝒟.span _ _ _ (isAdmissibleOpenLevel_combinedLevel hF hHT hη hAd)
      cont := 𝒟.cont
      pol := 𝒟.pol
      inert := fun x P hP _ hnot => 𝒟.inert x P hP hnot
      sph := fun x w P hw hOv hne => 𝒟.sph x w P (hG0 w hw) hOv (natCast_not_mem_of_goodPlace hHT hw hOv) hne
      ps := fun x w P ϖ b hb χ u hirr hw hOv hϖ hmono hχ hdist hpar f hf hf0 hu => by
        have hx : 𝒟.gd x := 𝒟.up x (TensorProductLifting.irr_gen hirr)
        exact ps_field0 hF hU hJ hPs hL hG ι K (by omega) (𝒟.π x) (𝒟.r x) (𝒟.cont x) (hcmp x hx)
          w P hOv (natCast_not_mem_of_goodPlace hHT hw hOv) (hw P hOv).2 _ (𝒟.V x) (hloc x w hx (hG0 w hw)) ϖ b hb χ u
          hϖ hmono hχ hdist hpar f hf hf0 hu }
  exact ⟨integralCoefficientMatrix 𝒢 E Q η hξ hρE, 𝒜, Equiv.refl _, fun g i j => rfl, fun x => ⟨rfl, rfl⟩⟩

end AutomorphicCongruenceAllRanks
end E
end AutomorphyLifting
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false

namespace AutomorphyLifting.E
namespace LiftingCoefficientField
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open PolarisedDeformation.th3
variable {l : ℕ} [Fact l.Prime] {a : ℕ}

theorem exists_coefficientField_adequate_large_entries {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π' : AutomorphicRepresentationsGL.Cusp K (Fin a)} {R' : Rep a (Ol l)}
    {U : Set (Ideal Zb)} (hk : Known K ι π' R') (hB : Big K (red R')) (hU : IsSplitPlaceSetAwayFromEll l K U)
    {T : Finset (Ideal Zb)} (hT : GreenbergWilesCohomology.Reps (kp K) T) (hC : Cov l K T U)
    (hTm : ∀ P ∈ T, P.IsMaximal ∧ (P ∈ U ∨ (l : Zb) ∈ P)) (hne : T.Nonempty) (E₀ : Cf l)
    (h₀ : FiniteDimensional ℚ_[l] E₀) (Xs : Ideal Zb → GL (Fin a) (kl l)) :
    ∃ E₁ : Cf l, E₀ ≤ E₁ ∧ FiniteDimensional ℚ_[l] E₁ ∧ ∀ E : Cf l, E₁ ≤ E →
      FiniteDimensional ℚ_[l] E → RankTwoModularityLifting.LI.Res (kp K) K T E (red R') ∧ IsAdequateWithEigenvalues K E (red R') ∧
      (∀ P ∈ T, (l : Zb) ∈ P → Large E K P) ∧ ∀ P ∈ T, ∀ i j, (Xs P).val i j ∈ (rs E).range := by
  classical
  have fdK : FiniteDimensional ℚ K := hk.bf.fd.1.fd
  have rep : IsRep (Gal K) R' := hk.att.1
  have hom := rep.1.red
  have sm := th2.sm_red_of_isRep rep
  have img := th2.fin_img fdK hom sm
  let s : Set (kl l) := (⋃ M ∈ red R' '' (Gal K : Set G),
    (Set.range (fun p : Fin a × Fin a => M.val p.1 p.2) ∪ {z | M.val.charpoly.IsRoot z})) ∪
    ⋃ P ∈ (T : Set (Ideal Zb)), Set.range (fun p : Fin a × Fin a => (Xs P).val p.1 p.2)
  have hs : s.Finite := (img.biUnion fun M _ => (Set.finite_range _).union
    (Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic _).ne_zero)).union
    (T.finite_toSet.biUnion fun P _ => Set.finite_range _)
  obtain ⟨E₁, le, fE, lar, sub⟩ := th2.exE E₀ h₀ ((T.filter fun P => (l : Zb) ∈ P).image fun P => (K, P))
    (by intro p hp; obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hp; exact fdK) s hs
  refine ⟨E₁, le, fE, fun E hE fE' => ?_⟩
  have mem : ∀ z ∈ s, z ∈ (rs E).range := fun z h => residue_range_mono_coeff hE (RingHom.mem_range.2 (sub h))
  have ent : ∀ g ∈ Gal K, ∀ i j, (red R' g).val i j ∈ (rs E).range := fun g hg i j =>
    mem _ (Or.inl (Set.mem_iUnion₂.2 ⟨red R' g, ⟨g, hg, rfl⟩, Or.inl ⟨(i, j), rfl⟩⟩))
  have eig : ∀ g ∈ Gal K, ∀ α, (red R' g).val.charpoly.IsRoot α → α ∈ (rs E).range :=
    fun g hg α hα => mem _ (Or.inl (Set.mem_iUnion₂.2 ⟨red R' g, ⟨g, hg, rfl⟩, Or.inr hα⟩))
  refine ⟨⟨hk.bf.fd.1, (by have := hk.one; omega), hk.two, fE', hT, hne, fun P hP hO => ((hC P hP).1 hO).2,
    fun P hP => ?_, ⟨hom, sm, ent⟩, th2.pol_red E hk.pol, fun P hP hO _ g hg => ?_, hk.irr⟩,
    ⟨hB.2.1, eig, hB.2.2⟩, fun P hP hl j hj x hx => hE (lar (K, P) (Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨hP, hl⟩)) j hj x hx), fun P hP i j =>
      mem _ (Or.inr (Set.mem_iUnion₂.2 ⟨P, hP, ⟨(i, j), rfl⟩⟩))⟩
  · rcases (hTm P hP).2 with h | h
    · exact hU.spl P h
    · exact (hk.bf.ell P (hTm P hP).1 h).1
  · have := hk.unr P hP ((hC P hP).1 hO).2 g hg
    simp [red, this]

theorem core2 {E : Cf l} (hPA : RankTwoModularityLifting.LI.GaloisPatchingTheorem₂) (hCI : C.CopIrr) (hCF : C.CopFlat) (hRw : TameTaylorWilesSystems.T.InducedCharacterLiftingRing) (hTD : TameTaylorWilesSystems.T.TameRingSpecialFibreDimension)
    (hChi : TameTaylorWilesSystems.T.Chi) (hIA : TameTaylorWilesSystems.T.ParahoricIharaAvoidance) (hTG : TameTaylorWilesSystems.T.TameGal) (hBR : PerfectRingCohomology.T.BoxCrystallineQuotientExists) (hDL : PerfectRingCohomology.T.DimLe)
    (hDE : PerfectRingCohomology.T.DimEq) (hFLi : FLi l a) {K : Fld} (fK : FiniteDimensional ℚ K) {D : Set (Ideal Zb)}
    {Y : TameTypeData l a} {ρb : Rep a (kl l)} (hY : Y.Ok K D ρb) (hla : a < l) (ha : 0 < a)
    (hdec : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K)
    (hell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K P)
    {T : Finset (Ideal Zb)} (hTr : GreenbergWilesCohomology.Reps (kp K) T) (hYT : Y.T ⊆ T)
    (hTm : ∀ P ∈ T, P.IsMaximal ∧ (P ∈ D ∪ Y.U K ∨ (l : Zb) ∈ P))
    (sh : Ideal Zb → Fld) (Xs : Ideal Zb → GL (Fin a) (kl l)) (ψs : Ideal Zb → Fin a → G → (kl l)ˣ)
    (hsh : ∀ P ∈ D, ShD K P ρb (sh P) (Xs P) (ψs P)) (fE : FiniteDimensional ℚ_[l] E)
    (hRes : RankTwoModularityLifting.LI.Res (kp K) K T E ρb) (hAdq : IsAdequateWithEigenvalues K E ρb) (lar : ∀ P ∈ T, (l : Zb) ∈ P → Large E K P)
    (hX : ∀ P ∈ T, ∀ i j, (Xs P).val i j ∈ (rs E).range) (hc : ∀ P ∈ Y.T, ∀ j, Y.c P j ∈ E)
    {d : ℕ} {M₀ : Bool → HeckeModule E (Gal K) a (Fin d → OE E)} (hSys : Sys (kp K) K T ρb (Y.S K) M₀) :
    (∀ b σ, GPt (kp K) K T ρb (Fin.elim0 : Fin 0 → Ideal Zb) σ → (∀ P ∈ T, Y.S K b P σ) →
      (b = true → ∀ P ∈ Y.T, TameTaylorWilesSystems.Exact (Y.n P) (gen σ (Y.τ P)).val) →
        ∃ z, AutomorphyLiftingStatement.Iso (Gal K) (gen σ) (gen ((M₀ b).r z))) ∧
    ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep a A.R), PolarisedTaylorWilesLift (kp K) K T ρb (TaylorWilesData₂.nil E) A r →
      (∀ P ∈ T, ((l : Zb) ∈ P ∨ P ∈ Y.T) → Lim (loc K P) ρb A r (Y.S K false P)) →
      ∀ g ∈ Gal K, ∀ i, IsIntegral (OE E) ((r g).val.charpoly.coeff i) := by
  have hLD := local_deformation_data_all_places hRw hCI hTG hTD hChi hIA hBR hDL hDE hFLi fK hY hla ha hdec hTr hYT hTm sh Xs ψs
    hsh fE hRes.ovr lar hX hc
  choose Rv ρv Jf Jt Ix It e hLDP hDisj using hLD
  obtain ⟨g, h, R, f, x, φ, ψ, hcop, hgh, hMod, hcong, hpt, hfin⟩ :=
    hPA l a E (kp K) K T ρb Bool (Y.S K) d M₀ Rv ρv (fun b P => if b then Jt P else Jf P) hRes hAdq
      hSys (fun P => (hLDP P).univ) fun b P => by
        cases b
        · simpa using (hLDP P).cutF
        · simpa using (hLDP P).cutT
  have hh : g + ∑ P, e P ≤ h := le_trans (Nat.add_le_add_left (sum_e fK hTr
    (fun P hP hl => hell P (hTm P hP).1 hl) e fun P => (hLDP P).upper_bound₂) g) hgh
  have hJf : loI f Jf ≤ RingHom.ker (ψ false) := by simpa using (hMod false).2
  have hJt : loI f Jt ≤ RingHom.ker (ψ true) := by simpa using (hMod true).2
  refine ⟨fun b σ hG hS hE => ?_, fun A r hGL hLim gg hgg i => ?_⟩
  · obtain ⟨y, hy1, hy2⟩ := hpt σ hG
    exact (hy2 b).1 (coreA fE hCI hCF hLDP hcop hh (fun b => (hMod b).1) hJf hJt
      (fun r i j => hcong true false r i j) hy1 b (fun P => hS P.1 P.2)
      fun hb P hP => hE hb P.1 hP)
  obtain ⟨z, γ, hγ, hCls, hzφ, hrange⟩ := hfin A r hGL
  obtain ⟨r', hr'⟩ := hrange gg hgg i
  rw [← hr']
  by_cases hall : ∀ P, (V (Rv P) (Ix P)).Nonempty
  · refine isIntegral_of_isNilpotent_image fE hCI hCF hLDP hcop hh (hMod false).1 hJf hall z hzφ (fun P j hj => ?_) r'
    rcases hDisj P with hLP | ⟨hbot, -⟩
    · exact nil_at fE hCF (hLDP P).univ (hLDP P).tf (hLDP P).stable_under_conj (hLDP P).ptF
        (hLim P.1 P.2 hLP) (z.comp (f P)) (hγ P) (hCls P) j hj
    · rw [hbot, Ideal.mem_bot] at hj
      rw [hj, map_zero, map_zero]; exact IsNilpotent.zero
  · push Not at hall
    obtain ⟨P, hP⟩ := hall
    rcases hDisj P with hLP | ⟨-, hn⟩
    · have := lim_empty fE (hLDP P).univ (hLDP P).ptF (Set.not_nonempty_iff_eq_empty.2 hP)
        (hLim P.1 P.2 hLP)
      rw [Subsingleton.elim (z.toRingHom r') 0]; exact isIntegral_zero
    · exact (Set.not_nonempty_iff_eq_empty.2 hP hn).elim

end LiftingCoefficientField
end AutomorphyLifting.E
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false

namespace AutomorphyLifting.E
namespace UnitaryLevelSystemAllRanks
open _root_.TameTaylorWilesSystems hiding Aut
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {T : Finset (Ideal Zb)} {ι : Ql l ≃+* ℂ}

theorem inDefiniteUnitaryRange_of_conjSelfDualSphericalInert {wt : (K →+* ℂ) → Fin a → ℤ} {π : Cusp K (Fin a)} (h : IsConjSelfDualSphericalInert wt π) (ha1 : 1 < a)
    (hFd : PolarisedDeformation.Fd K) : Rg π :=
  ⟨ha1, hFd, h.conjSelfDual₂, ⟨wt, h.wt⟩, fun P hP => by
    by_cases hs : PolarisedDeformation.Spl K P
    · exact Or.inl hs
    · exact Or.inr (h.inert P hP hs)⟩

theorem isAttachedHalfExponent_of_iso_of_unitary (hAt : At) {n : ℕ} {π : Cusp K (Fin n)} {e : ℤ} {R R' : Rep n (Ol l)} (h0 : 0 < n)
    (hu : π.Unitary) (h : IsAttachedHalfExponent π ι e R) (hr : IsRep (Gal K) R') (hi : AutomorphyLiftingStatement.Iso (Gal K) (gen R) (gen R')) :
    IsAttachedHalfExponent π ι e R' :=
  ((hAt l n K ι π e R).2 h0 hu h).2.2.2.2.1 R' hr hi

section ad
variable (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) (𝒟 : UD0 𝒢 ι 0) (Q : Finset (Pl K)) (J : ∀ w : Pl K, Subgroup (Gv w a))
  {E : Cf l} (D' : Fac (PolarisedDeformation.kp K) K T a 𝒢.Γ (𝒢.D.levelAtPlaces Q J))

structure AutomorphicModuleDataEveryRank (η : ∀ w : Pl K, Gv w a → OE E) : Type 1 where
  τ : 𝒢.Γ → Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (OE E)
  𝒜 : AutomorphyLifting.LR.Aut D' 𝒢.Δ E τ
  e : 𝒜.X ≃ 𝒟.X
  hτ : ∀ g i j, (τ g i j : Ql l) = (∏ w ∈ Q, (η w (𝒢.D.p w g⁻¹) : Ql l)) * 𝒢.τ 𝒟.ξ g i j
  hV : ∀ x, 𝒜.V x = 𝒟.V (e x)
  hr : ∀ x, 𝒜.r x = 𝒟.r (e x)

variable {𝒢 𝒟 Q J D'} {η : ∀ w : Pl K, Gv w a → OE E}

theorem τ_map (A : AutomorphicModuleDataEveryRank 𝒢 𝒟 Q J D' η) (g : 𝒢.Γ) : (A.τ g).map ((↑) : OE E → Ql l) =
    (∏ w ∈ Q, (η w (𝒢.D.p w g⁻¹) : Ql l)) • 𝒢.τ 𝒟.ξ g := by
  ext i j
  simp [A.hτ]

theorem occ_iff_inf_SJ_ne_bot (hT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q) (hp : D'.p = 𝒢.D.p) (A : AutomorphicModuleDataEveryRank 𝒢 𝒟 Q J D' η)
    {Q' : Finset (Pl K)} {b : Pl K → Fin a → ℕ} {χ : ∀ w : Pl K, Fin a → Fv w → Ql l}
    (hB : Adm (PolarisedDeformation.kp K) T Q' b χ) (x : A.𝒜.X) : A.𝒜.OccursAtLevel Q' b χ x ↔
      𝒟.V (A.e x) ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) (Q ∪ Q') (S1.CombinedLevel Q J b)
        (S1.ec Q (fun w g => (η w g : Ql l)) b χ) ≠ ⊥ := by
  unfold AutomorphyLifting.LR.Aut.OccursAtLevel
  rw [A.hV, S1.S_eq hT 𝒢.D D' hp J rfl (fun w g => (η w g : Ql l)) 𝒢.Δ (𝒢.τ 𝒟.ξ) _ (τ_map A) hB]

theorem occ_empty_iff_inf_SJ_ne_bot (hp : D'.p = 𝒢.D.p) (A : AutomorphicModuleDataEveryRank 𝒢 𝒟 Q J D' η) (x : A.𝒜.X) : A.𝒜.OccursAtLevel ∅ 0 1 x ↔
    𝒟.V (A.e x) ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J (fun w g => (η w g : Ql l)) ≠ ⊥ := by
  unfold AutomorphyLifting.LR.Aut.OccursAtLevel
  rw [A.hV]
  have : D'.S 𝒢.Δ (fun g => (A.τ g).map ((↑) : OE E → Ql l)) ∅ 0 1 =
      𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J (fun w g => (η w g : Ql l)) := by
    unfold Fac.S Fac.CharacterIsotypicForms
    have hl : D'.lev ∅ (0 : Pl K → Fin a → ℕ) = 𝒢.D.levelAtPlaces Q J := by simp [Fac.lev]
    rw [hl]
    congr 1
    funext g
    simp only [Finset.prod_empty, one_smul]
    exact τ_map A g
  rw [this]

theorem good_of_iso_of_irreducible_reduction (A : AutomorphicModuleDataEveryRank 𝒢 𝒟 Q J D' η) {x : A.𝒜.X} {σ : Rep a (Ol l)} (hI : Irr (Gal K) (red σ))
    (hi : AutomorphyLiftingStatement.Iso (Gal K) (gen σ) (gen (A.𝒜.r x))) : 𝒟.gd (A.e x) :=
  𝒟.up _ (by rw [← A.hr]; exact AutomorphicRepresentationsGL.irr_iso hi (TensorProductLifting.irr_gen hI))

theorem spherical_of_occ_of_apart (hF : _root_.TameTaylorWilesSystems.T.FinIdx) (hO : AutomorphyLifting.E.T.Out0) (hT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q)
    (hp : D'.p = 𝒢.D.p) (hQ : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun w g => (η w g : Ql l)))
    (A : AutomorphicModuleDataEveryRank 𝒢 𝒟 Q J D' η) {Q' : Finset (Pl K)} {b : Pl K → Fin a → ℕ}
    {χ : ∀ w : Pl K, Fin a → Fv w → Ql l} (hB : Adm (PolarisedDeformation.kp K) T Q' b χ) {x : A.𝒜.X}
    (hg : 𝒟.gd (A.e x)) (hx : A.𝒜.OccursAtLevel Q' b χ x) {P : Ideal Zb} (hP : P.IsMaximal)
    (hap : ∀ w ∈ Q ∪ Q', ∀ P', Ov w P' → ¬ Same (PolarisedDeformation.kp K) P P') : PolarisedDeformation.Sph (𝒟.π (A.e x)) P := by
  by_cases hs : PolarisedDeformation.Spl K P
  · obtain ⟨w, hw⟩ : ∃ w : Pl K, (PolarisedDeformation.pt K P hP).v = w := ⟨_, rfl⟩
    have hov : Ov w P := hw ▸ UnitaryFormTowers.liesOver_place₂ hP
    have same : ∀ P'', Ov w P'' → Same K P P'' := fun P'' h => UnitaryFormTowers.same_place_of_liesOver hov h
    have hgd : Gd (PolarisedDeformation.kp K) ∅ w := fun P'' h => by
      obtain ⟨g, hg, rfl⟩ := same P'' h
      exact ⟨fun P' hP' => absurd hP' (Finset.notMem_empty _), UnitaryFormTowers.spl_conj hs hg⟩
    have hap' : ∀ w' ∈ Q ∪ Q', Apart (PolarisedDeformation.kp K) w w' := fun w' hw' P1 P2 h1 h2 s =>
      hap w' hw' P2 h2 (UnitaryFormTowers.same_trans (UnitaryFormTowers.same_mono (UnitaryFormTowers.subfield_le_self K) (same P1 h1)) s)
    exact (hO l a K ι 𝒢 0 𝒟 (Q ∪ Q') (S1.CombinedLevel Q J b) (S1.ec Q (fun w g => (η w g : Ql l)) b χ) (A.e x) w hg
      (S1.isAdmissibleOpenLevel_combinedLevel hF hT hQ hB) ((occ_iff_inf_SJ_ne_bot hT hp A hB x).1 hx)).1 P hgd hap' hov
  · exact (𝒟.mem _ hg).inert P hP hs

theorem out_mk (hF : _root_.TameTaylorWilesSystems.T.FinIdx) (hO : AutomorphyLifting.E.T.Out0) (hAt : At) (ha : 0 < a) (hT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q)
    (hp : D'.p = 𝒢.D.p) (hQ : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun w g => (η w g : Ql l)))
    (A : AutomorphicModuleDataEveryRank 𝒢 𝒟 Q J D' η) {x : A.𝒜.X} (hg : 𝒟.gd (A.e x)) (hx : A.𝒜.OccursAtLevel ∅ 0 1 x) {r : Rep a (Ol l)}
    (hrep : IsRep (Gal K) r) (hi : AutomorphyLiftingStatement.Iso (Gal K) (gen r) (gen (A.𝒜.r x)))
    {U : Set (Ideal Zb)} (hs : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → ∀ w ∈ Q, ∀ P', Ov w P' → ¬ Same (PolarisedDeformation.kp K) P P') :
    Out ι (𝒟.π (A.e x)) r U := by
  have hm' := 𝒟.mem _ hg
  have h2 : AutomorphyLiftingStatement.Iso (Gal K) (gen (𝒟.r (A.e x))) (gen r) := HeckeEigensystems.iso_symm (A.hr x ▸ hi)
  refine ⟨⟨hm'.conjSelfDual₂, hm'.wt⟩, isAttachedHalfExponent_of_iso_of_unitary hAt ha hm'.conjSelfDual₂.1 (𝒟.att _ hg) hrep h2, fun P hP h => ?_⟩
  exact spherical_of_occ_of_apart hF hO hT hp hQ A HeckeEigensystems.adm_nil hg hx hP fun w hw => hs P hP h w (by simpa using hw)

theorem box_of_occ_above_ell (hF : _root_.TameTaylorWilesSystems.T.FinIdx) (hO : AutomorphyLifting.E.T.Out0) (hC : CrystallineWeightZeroEveryRank) (hAt : At) (hb : IsDefiniteUnitaryBaseField l a K) (ha1 : 1 < a)
    (hT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q) (hp : D'.p = 𝒢.D.p) (hQ : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun w g => (η w g : Ql l)))
    (hQl : ∀ w ∈ Q, ∀ P', Ov w P' → (l : Zb) ∉ P')
    (A : AutomorphicModuleDataEveryRank 𝒢 𝒟 Q J D' η) {Q' : Finset (Pl K)} {b : Pl K → Fin a → ℕ}
    {χ : ∀ w : Pl K, Fin a → Fv w → Ql l} (hB : Adm (PolarisedDeformation.kp K) T Q' b χ) {x : A.𝒜.X}
    (hx : A.𝒜.OccursAtLevel Q' b χ x) {σ : Rep a (Ol l)} (hσ : IsRep (Gal K) σ) (hI : Irr (Gal K) (red σ))
    (hi : AutomorphyLiftingStatement.Iso (Gal K) (gen σ) (gen (A.𝒜.r x))) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) :
    TameTaylorWilesSystems.Box a (a - 1) K P σ := by
  have hap : ∀ w ∈ Q ∪ Q', ∀ P', Ov w P' → ¬ Same (PolarisedDeformation.kp K) P P' := fun w hw P' hov s => by
    rcases Finset.mem_union.1 hw with h | h
    · exact hQl w h P' hov ((UnitaryFormTowers.same_nat s l).1 hl)
    · exact (hT P' hov.1 ((hB.1 w h).1 P' hov).1).2.1 ((UnitaryFormTowers.same_nat s l).1 hl)
  have hg := good_of_iso_of_irreducible_reduction A hI hi
  have hm' := 𝒟.mem _ hg
  have h2 : AutomorphyLiftingStatement.Iso (Gal K) (gen (𝒟.r (A.e x))) (gen σ) := HeckeEigensystems.iso_symm (A.hr x ▸ hi)
  exact hC l a K ι (𝒟.π (A.e x)) σ (inDefiniteUnitaryRange_of_conjSelfDualSphericalInert hm' ha1 hb.fd) hm'.wt hb
    (isAttachedHalfExponent_of_iso_of_unitary hAt (lt_trans zero_lt_one ha1) hm'.conjSelfDual₂.1 (𝒟.att _ hg) hσ h2) hI P hP hl
    (spherical_of_occ_of_apart hF hO hT hp hQ A hB hg hx hP hap)
end ad

end UnitaryLevelSystemAllRanks
end AutomorphyLifting.E
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace AutomorphyLifting.E
open _root_.TameTaylorWilesSystems hiding Aut
open UnitaryLevelSystemAllRanks

theorem systemSmallAuxiliaryLevel_of_attachedProperties (hU : UnitaryFormsExistEveryRank) (hA : T.AutOf0) (hS : T.TaylorWilesSystemExistsEveryRank) (hO : T.Out0) (hC : CrystallineWeightZeroEveryRank)
    (hF : _root_.TameTaylorWilesSystems.T.FinIdx) (hAt : At) (hG : BaseChangeAndInduction.Glob) : SystemSmallAuxiliaryLevel := by
  intro l a _ K _ ι π' R' P₃ T hk hmax₃ hs₃ hl₃ hCov
  have hbf := hk.bf
  have ha : 0 < a := lt_trans zero_lt_one hk.one
  have hfk : FiniteDimensional ℚ K := inferInstance
  have hu : π'.Unitary := hk.w0.1.1
  obtain ⟨w₃, hw₃⟩ : ∃ w : Pl K, (PolarisedDeformation.pt K P₃ hmax₃).v = w := ⟨_, rfl⟩
  have hov₃ : Ov w₃ P₃ := hw₃ ▸ UnitaryFormTowers.liesOver_place₂ hmax₃
  have same₃ : ∀ P'', Ov w₃ P'' → Same K P₃ P'' := fun P'' h => UnitaryFormTowers.same_place_of_liesOver hov₃ h
  have inU₃ : ∀ P'', Ov w₃ P'' → Same (PolarisedDeformation.kp K) P₃ P'' := fun P'' h => UnitaryFormTowers.same_mono (UnitaryFormTowers.subfield_le_self K) (same₃ P'' h)
  have gd₃ : Gd (PolarisedDeformation.kp K) ∅ w₃ := fun P'' h => by
    obtain ⟨g, hg, rfl⟩ := same₃ P'' h
    exact ⟨fun P' hP' => absurd hP' (Finset.notMem_empty _), UnitaryFormTowers.spl_conj hs₃ hg⟩
  have l₃ : (l : 𝓞 K) ∉ w₃.asIdeal := fun h => hl₃ ((UnitaryFormTowers.natCast_mem_iff_of_liesOver hov₃ l).2 h)
  obtain ⟨𝒢, -, -, h𝒢⟩ := hU l a K ι hk.one hbf
  obtain ⟨𝒟⟩ := h𝒢 0 UnitaryFormTowers.isDominantConjSelfDualWeight_zero
  obtain ⟨mf, hmf⟩ := UnitaryFormTowers.iso_deep (v := w₃) (hG K a π' w₃ ha).1
  set M := 1 + mf
  have hM1 : 1 ≤ M := Nat.le_add_right 1 _
  set Q : Finset (Pl K) := {w₃}
  set J : ∀ w : Pl K, Subgroup (Gv w a) := fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin a) M
  have hQgd : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) ∅ w := fun w hw => by
    rw [Finset.mem_singleton.1 hw]; exact gd₃
  obtain ⟨E₁, hE₁, hρ₁⟩ := 𝒢.int
  obtain ⟨E₀, hE₁₀, hE₀, -, hE₀'⟩ := HeckeEigensystems.exists_field K hfk hk.att.1 E₁ hE₁ ∅ (2 ^ a)
  refine ⟨E₀, hE₀, fun E hE hRes => ?_⟩
  have hfE := hRes.fd
  have hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E := fun g i j => by
    have := LocalLiftingRing.mem_coefficientRing_iff.1 (hρ₁ g i j)
    exact LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hE (hE₁₀ this.1), this.2⟩
  have hsm := UnitaryFormTowers.small 𝒢 E Q hQgd hM1 (Finset.mem_singleton_self w₃) l₃
  have hTm : ∀ P ∈ T, P.IsMaximal := hRes.reps.1
  have hHT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q := fun P hP ho => by
    obtain ⟨h1, h2⟩ := (hCov P hP).1 ho
    refine ⟨fun P' hP' => absurd hP' (Finset.notMem_empty _), h2, fun w hw hov => h1 ?_⟩
    rw [Finset.mem_singleton.1 hw] at hov
    exact inU₃ P hov
  obtain ⟨D', -, hDp, hη⟩ := hA l a K ι T 𝒢 𝒟 Q J E hk.one hbf.fd (fun P hP ho => (hHT P hP ho).2) hTm hfE
    hρE hsm hQgd
  set η : ∀ w : Pl K, Gv w a → OE E := fun _ _ => 1
  have hAdm : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun w g => (η w g : Ql l)) :=
    ⟨fun w hw => ⟨hQgd w hw, UnitaryFormTowers.principalCongruenceSubgroupGL_le_Kx M, by simp [η], fun _ _ _ _ => by simp [η], M, UnitaryFormTowers.principalCongruence_le_principalCongruenceGL M,
      fun _ _ => by simp [η]⟩, fun w hw w' hw' hne => absurd
        ((Finset.mem_singleton.1 hw).trans (Finset.mem_singleton.1 hw').symm) hne⟩
  obtain ⟨τ, 𝒜, e, hτ, hx⟩ := hη η hAdm
  let A : AutomorphicModuleDataEveryRank 𝒢 𝒟 Q J D' η := ⟨τ, 𝒜, e, hτ, fun x => (hx x).1, fun x => (hx x).2⟩
  have hQl : ∀ w ∈ Q, ∀ P', Ov w P' → (l : Zb) ∉ P' := fun w hw P' h => by
    rw [Finset.mem_singleton.1 hw] at h
    exact fun hP' => hl₃ ((UnitaryFormTowers.same_nat (inU₃ P' h) l).2 hP')
  obtain ⟨y₀, hgy, hy₀⟩ := 𝒟.desc π' ⟨hk.w0.1, hk.w0.2, fun P hP _ => hk.sph P hP⟩
  have hglob := 𝒟.glob y₀ Q J (fun w g => (η w g : Ql l)) hgy hAdm (fun w hw => ?_) (fun w hgd hap => ?_)
  rotate_left
  · rw [Finset.mem_singleton.1 hw, hy₀]
    exact hmf M (Nat.le_add_left _ _) _ fun _ => by simp [η]
  · rw [hy₀]
    obtain ⟨P, hP⟩ := S1.exists_liesOver₂ w
    obtain ⟨h1, h2⟩ := hk.sph P hP.1
    rwa [S1.place_eq_of_over hP h1] at h2
  set x₀ := A.e.symm y₀
  have hex : A.e x₀ = y₀ := A.e.apply_symm_apply y₀
  have hocc : A.𝒜.OccursAtLevel ∅ 0 1 x₀ := (occ_empty_iff_inf_SJ_ne_bot hDp A x₀).2 (by rw [hex]; exact hglob)
  have hIrrK : Irr (Gal K) (red R') := hk.irr.mono inf_le_left
  have hAx : IsAttachedHalfExponent π' ι (hf a) (A.𝒜.r x₀) := by
    have := 𝒟.att y₀ hgy
    rwa [hy₀, ← hex, ← A.hr] at this
  obtain ⟨-, hgi, hri⟩ := ((hAt l a K ι π' (hf a) R').2 ha hu hk.att).2.2.2.1 _ hAx
  have hIso₀ := hgi (TensorProductLifting.irr_gen hIrrK)
  obtain ⟨X, hX⟩ := hri hIrrK
  have hCg : HasSameResidualTraces K (red R') (A.𝒜.r x₀) := HeckeEigensystems.cg_conj X hX fun _ _ => rfl
  obtain ⟨hE₀a, hE₀b⟩ := hE₀' E hE hfE
  obtain ⟨d, M₀, hSys, hM⟩ := hS l a E (PolarisedDeformation.kp K) K T (red R') 𝒢.Γ (𝒢.D.levelAtPlaces Q J) 𝒢.Δ D' _ Unit
    (fun _ => A.τ) (fun _ => A.𝒜) (fun _ P σ => (l : Zb) ∈ P → TameTaylorWilesSystems.Box a (a - 1) K P σ) hRes hE₀a hE₀b
    (fun _ _ u _ i j => by simp)
    (fun _ x Q' b χ hB hocc' σ hσ hi P hPT hl =>
      box_of_occ_above_ell hF hO hC hAt hbf hk.one hHT hDp hAdm hQl A hB hocc' hσ.1 (MinimalSystemOccurrence.irr_lift hIrrK hσ) hi (hTm P hPT) hl)
    ⟨(), x₀, hocc, hCg⟩
  obtain ⟨h1, h2⟩ := hM ()
  refine ⟨d, M₀, hSys, ?_, fun z => ?_⟩
  · obtain ⟨z, hz⟩ := h2 x₀ hocc hCg
    exact ⟨z, HeckeEigensystems.iso_trans hIso₀ (HeckeEigensystems.iso_symm hz)⟩
  · obtain ⟨x, hxo, hxi⟩ := h1 z
    have hb := hSys.base () z
    refine ⟨𝒟.π (A.e x), out_mk hF hO hAt ha hHT hDp hAdm A (good_of_iso_of_irreducible_reduction A (MinimalSystemOccurrence.irr_lift hIrrK hb.lift) hxi) hxo hb.lift.1 hxi
      fun P hP hU w hw P' hov s => hU ?_⟩
    rw [Finset.mem_singleton.1 hw] at hov
    exact UnitaryFormTowers.same_trans (inU₃ P' hov) (UnitaryFormTowers.same_symm s)

theorem cuspFormLocalPropertyEveryRank_of_attachedProperties (hU : UnitaryFormsExistEveryRank) (hA : T.AutOf0) (hI : AutomorphyLifting.LR.T.InterpolationModPower) (hB : AutomorphyLifting.T.BfF) (hAt : At)
    (hLo : PolarisedDeformation.K.Lo) (hG : BaseChangeAndInduction.Glob) (hFl : PolarisedDeformation.K.Fl) (hUp : PolarisedDeformation.K.Up) : CuspFormLocalPropertyEveryRank := by
  intro n
  refine ⟨n, fun l _ K _ ι π R P s b τ hRg hW hAtt hBf hLrg hIrr _ hlP hsP hcyc _ hLG hPar => ?_⟩
  have hln : n < l := hLrg.1
  have hn0 : 0 < n := lt_trans zero_lt_one hRg.one
  have hunit : π.Unitary := hRg.conjSelfDual₂.1
  have hfd : FiniteDimensional ℚ K := inferInstance
  obtain ⟨hP, β, hr, hsz, hfix⟩ := hPar
  subst hr
  have hIwa : PolarisedDeformation.HasIwahoriFixedVector π P := (hLo n K π P hn0 hRg.fd hunit).2.2.2.2.2.1 β.r b ⟨hP, β, rfl, hsz, hfix⟩
  have hq1 : GaloisComparison.qq K P ≡ 1 [MOD l] := UnitaryFormTowers.q_mod hfd hP hlP hcyc
  show JordanTypeEquations b (fun _ => (1 : Ql l)) ((R τ).val.map (algebraMap (Ol l) (Ql l)))
  refine UnitaryFormTowers.jordanTypeEquations_of β (R τ).val (fun j => ?_) b hsz
  have hD0 : PolarisedDeformation.IsSplitPlaceSetAwayFromEll l K (∅ : Set (Ideal Zb)) :=
    ⟨fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, ⟨∅, fun _ h => h.elim⟩, fun _ h => h.elim⟩
  obtain ⟨K', htw, hFd', hfd', hle, himg, -, hIne, hsplP, hqq⟩ :=
    UnitaryFormTowers.tower hFl hRg.fd hAtt.1 hD0 hP (Set.notMem_empty P) (l ^ j) (pow_pos (Fact.out : l.Prime).pos j)
  haveI : NumberField K' := CharactersWithLocalConditions.nf K'
  have hIrr' : Irr (Gal K') (red R) := hIrr.of_im fun g hg => himg g hg
  have hBf' : IsDefiniteUnitaryBaseField l n K' := (hB l n K (Fact.out : l.Prime)).1 K' hBf htw
  have hAt₀ := (hAt l n K ι π (hf n) R).2 hn0 hunit hAtt
  obtain ⟨π', hπ'u, hBC⟩ := hAt₀.2.2.2.2.2.2 K' htw (TensorProductLifting.irr_gen hIrr')
  have hU' := hUp n K K' π π' hRg.fd htw hunit hπ'u hBC
  have hCsd' : PolarisedDeformation.IsUnitaryConjSelfDual π' := hU'.2.1 hRg.conjSelfDual₂
  have hW' : π'.Wt 0 := by
    have hW0 : PolarisedDeformation.W0 π := ⟨hRg.conjSelfDual₂, hW⟩
    have hAP := ((hLo n K π P hn0 hRg.fd hunit).1.1 hW0).2
    have hAP' := (hU'.2.2.2.2.2.1 1).1 hAP
    exact ((hLo n K' π' P hn0 hU'.1 hπ'u).1.2 ⟨hCsd', hAP'⟩).2
  have hRg' : Rg π' := ⟨hRg.one, hU'.1, hCsd', ⟨0, hW'⟩, hU'.2.2.2.1 hRg.gd⟩
  have hAtt' : IsAttachedHalfExponent π' ι (hf n) R := (hAt₀.1 K' π' hle).1 hBC
  obtain ⟨hP', β', hr', hsz', hfix'⟩ :=
    (((hU'.2.2.2.2.2.2 P).2.2.2.2.1 hIwa).1 β.r b).1 ⟨hP, β, rfl, hsz, hfix⟩
  have hq' : Ideal.absNorm (PolarisedDeformation.pt K' P hP').v.asIdeal ≡ 1 [MOD l ^ (j + 1)] := by
    rw [UnitaryFormTowers.absNorm_pt, hqq]; exact UnitaryFormTowers.pow_mod hq1 j
  have key := UnitaryLevelSystemAllRanks.step1 hU hA hI hAt hLo hG hP' β' (j + 1) hRg' hW' hAtt' hln hBf' hIrr' hlP
    hsplP hfix' hq' τ ⟨hLG.1.1, hIne hLG.1⟩
  rw [Nat.add_sub_cancel] at key
  have e : (fun j : Fin n => (Finset.univ.filter fun i => (β'.blk i : ℕ) = j).card) =
      (fun j : Fin n => (Finset.univ.filter fun i => (β.blk i : ℕ) = j).card) := by
    funext m
    exact UnitaryFormTowers.sz_eq β β' hr' (fun m => (hsz' m).trans (hsz m).symm) m
  rw [e] at key
  exact key

end AutomorphyLifting.E

end
