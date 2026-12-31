import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.IrreducibleConstituents
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.SemilinearJointEigenvector
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting
open _root_.TameTaylorWilesSystems hiding Aut
export _root_.TameTaylorWilesSystems (Pl Iso Gd HasSameResidualTraces)
variable {l : ℕ} [Fact l.Prime] {a : ℕ}
structure IsConjSelfDualSphericalInert {K : Fld} [NumberField K] (wt : (K →+* ℂ) → Fin a → ℤ) (π : Cusp K (Fin a)) : Prop where
  conjSelfDual₂ : PolarisedDeformation.IsUnitaryConjSelfDual π
  wt : π.Wt wt
  inert : ∀ P : Ideal Zb, P.IsMaximal → ¬ PolarisedDeformation.Spl K P → PolarisedDeformation.Sph π P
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
  att : ∀ x, gd x → PolarisedDeformation.IsAttachedIntegerExponent (π x) ι (PolarisedDeformation.hf a) (r x)
  desc : ∀ σ, IsConjSelfDualSphericalInert wt σ → ∃ x, gd x ∧ π x = σ
  loc : ∀ x w, gd x → Gd (PolarisedDeformation.kp K) ∅ w → V x ≤ Submodule.span (Ql l)
    {f | ∃ φ : ((π x).loc w).Y →ₛₗ[ι.symm.toRingHom] (𝒢.Γ → Fin 𝒢.n × Fin d → Ql l), (∀ y, φ y ∈ V x) ∧
      (∀ h y, φ (((π x).loc w).π h y) = 𝒢.D.act ξ w h (φ y)) ∧ ∃ y, f = φ y}
  glob : ∀ x Q J η, gd x → IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η →
    (∀ w ∈ Q, Iso ((π x).loc w).π (J w) (fun g => ι (η w g)) ≠ ⊥) →
    (∀ w, Gd (PolarisedDeformation.kp K) ∅ w → (∀ w' ∈ Q, Apart (PolarisedDeformation.kp K) w w') → ((π x).loc w).Sph) →
    V x ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ ξ) Q J η ≠ ⊥

def UnitaryFormsExistOddRank : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ), Odd a → 1 < a →
  IsDefiniteUnitaryBaseField l a K → ∃ 𝒢 : DefiniteUnitaryGroupDatum l a K ∅, 𝒢.n = 1 ∧ (∀ g, 𝒢.ρ g = 1) ∧ ∀ wt, IsDominantConjSelfDualWeight wt → Nonempty (UD0 𝒢 ι wt)
namespace T
def AutOf0 : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (T : Finset (Ideal Zb)) (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) (𝒟 : UD0 𝒢 ι 0)
  (Q : Finset (Pl K)) (J : ∀ w : Pl K, Subgroup (Gv w a)) (E : Cf l), Odd a → 1 < a → PolarisedDeformation.Fd K →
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

open PolarisedDeformation in
def SystemSmallAuxiliaryLevel : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι (π' : Cusp K (Fin a)) R'
  (P₃ : Ideal Zb) (T : Finset (Ideal Zb)), Known K ι π' R' ∅ → IsDefiniteUnitaryBaseField l a K → P₃.IsMaximal → Spl K P₃ → (l : Zb) ∉ P₃ →
  Cov l K T {P | Same (kp K) P₃ P} → ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧ ∀ E, E₀ ≤ E →
    Res (kp K) K T E (red R') → ∃ (d : ℕ) (M₀ : Unit → HeckeModule E (Gal K) a (Fin d → OE E)),
      Sys (kp K) K T (red R') (fun _ P σ => (l : Zb) ∈ P → TameTaylorWilesSystems.Box a (a - 1) K P σ) M₀ ∧
      (∃ x, AutomorphyLiftingStatement.Iso (Gal K) (gen R') (gen ((M₀ ()).r x))) ∧
      ∀ x, ∃ π, Out ι π' π ((M₀ ()).r x) ∅ {P | Same (kp K) P₃ P} ∅
open PolarisedDeformation in
def SystemLargePrime : Prop := ∀ a : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι
  (π' : Cusp K (Fin a)) R' (Y : TameTypeData l a) (T : Finset (Ideal Zb)), Known K ι π' R' ∅ → IsDefiniteUnitaryBaseField l a K →
  Lrg C l K → Y.Ok K ∅ (red R') → Y.T ⊆ T → Cov l K T (Y.U K) →
  ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧ ∀ E, E₀ ≤ E → Res (kp K) K T E (red R') →
    ∃ (d : ℕ) (M₀ : Bool → HeckeModule E (Gal K) a (Fin d → OE E)), Sys (kp K) K T (red R') (Y.S K) M₀ ∧
      ∀ b x, ∃ π, Out ι π' π ((M₀ b).r x) ∅ (Y.U K) ∅ ∧ Y.Lev ι b π
open PolarisedDeformation in
def CuspFormLocalPropertyOddRank : Prop := ∀ n : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι
  (π : Cusp K (Fin n)) (R : Rep n (Ol l)) (P : Ideal Zb) (s : ℕ) (b : Fin s → ℕ) (τ : G), Rg π → π.Wt 0 →
  IsAttachedIntegerExponent π ι (hf n) R → IsDefiniteUnitaryBaseField l n K → Lrg C l K → Irr (Gal K) (red R) →
  (∀ P' : Ideal Zb, (l : Zb) ∈ P' → P'.IsMaximal → Sph π P') → (l : Zb) ∉ P → Spl K P → loc K P ≤ Gal (cyc l) →
  (∀ g ∈ loc K P, red R g = 1) → TameTaylorWilesSystems.GeneratesProLInertia l K P τ → HasParahoricFixedVector π P b → TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen R τ).val
open PolarisedDeformation in
def CongruenceWeightZero : Prop := ∀ n : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (π : Cusp K (Fin n)) (r : Rep n (Ol l)) (U : Set (Ideal Zb)), Rg π → π.Wt 0 → IsDefiniteUnitaryBaseField l n K → Lrg C l K →
  IsAttachedIntegerExponent π ι (hf n) r → Irr (Gal K) (red r) → IsSplitPlaceSetAwayFromEll l K U → (∀ P ∈ U, HasIwahoriFixedVector π P ∧ loc K P ≤ Gal (cyc l)) →
  (∀ P : Ideal Zb, P.IsMaximal → P ∉ U → Sph π P) →
  ∃ (π₁ : Cusp K (Fin n)) (r₁ : Rep n (Ol l)), W0 π₁ ∧ IsAttachedIntegerExponent π₁ ι (hf n) r₁ ∧ AutomorphyLiftingStatement.Iso (Gal K) (red r₁) (red r) ∧
    (∀ P ∈ U, ∃ X, IsUnlinkedPrincipalSeries π₁ P X) ∧ ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → Sph π₁ P
open PolarisedDeformation in
def JacobiSumWeightsMetabelianRigidity : Prop := ∀ (l n u : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (π : Cusp K (Fin n)) (r : Rep n (Ol l)) (U : Set (Ideal Zb)), Rg π → IsDefiniteUnitaryBaseField l n K → 0 < u → IsAttachedIntegerExponent π ι (hf n) r →
  Irr (Gal K) (red r) → IsSplitPlaceSetAwayFromEll l K U → (∀ P ∈ U, HasIwahoriFixedVector π P ∧ loc K P ≤ Gal (cyc (l ^ n))) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → n ≤ GaloisComparison.qq K P) →
  (∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → Sph π P) →
  ∃ (π₃ : Cusp K (Fin n)) (r₃ : Rep n (Ol l)), IsUnitaryConjSelfDual π₃ ∧ HasArithmeticProgressionWeights π₃ u ∧ IsAttachedIntegerExponent π₃ ι (hf n) r₃ ∧
    AutomorphyLiftingStatement.Iso (Gal K) (red r₃) (red r) ∧ ∀ P : Ideal Zb, P.IsMaximal →
      ((P ∈ U ∨ (l : Zb) ∈ P) → ∃ X, IsUnlinkedPrincipalSeries π₃ P X) ∧ (P ∉ U → (l : Zb) ∉ P → Sph π₃ P)
end AutomorphyLifting
end
end
section

open scoped NumberField Pointwise Classical Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.UnitaryFormTowers
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace AutomorphyLifting
namespace UnitaryLevelSystem

structure Setup0 (l : ℕ) (K : Fld) [NumberField K] (P : Ideal Zb) (hP : P.IsMaximal) (B : Finset ℕ) where
  Q : Finset (Pl K)
  w₀ : Pl K
  T : Finset (Ideal Zb)
  w₀Q : w₀ ∈ Q
  l₀ : (l : 𝓞 K) ∉ w₀.asIdeal
  gd : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) ∅ w
  pw : ∀ w ∈ Q, ∀ w' ∈ Q, w ≠ w' → Apart (PolarisedDeformation.kp K) w w'
  apP : ∀ w ∈ Q, Apart (PolarisedDeformation.kp K) w (PolarisedDeformation.pt K P hP).v
  sph : ∀ w'' : Pl K, Gd (PolarisedDeformation.kp K) ∅ w'' → Apart (PolarisedDeformation.kp K) w'' (PolarisedDeformation.pt K P hP).v →
    (∀ q ∈ Q, Apart (PolarisedDeformation.kp K) w'' q) → ∀ P'', Ov w'' P'' → Off B P''
  out : ∀ P'' : Ideal Zb, P''.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P'' →
    (l : Zb) ∉ P'' ∧ ∀ w ∈ Q, ¬ Ov w P''
  maxT : ∀ P' ∈ T, P'.IsMaximal
  gdP : Gd (PolarisedDeformation.kp K) T (PolarisedDeformation.pt K P hP).v
  good_basePlace : Gd (PolarisedDeformation.kp K) ∅ (PolarisedDeformation.pt K P hP).v

variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem setup0_ex {P : Ideal Zb} (hP : P.IsMaximal) (hlP : (l : Zb) ∉ P) (hsP : PolarisedDeformation.Spl K P) (B : Finset ℕ) :
    Nonempty (Setup0 l K P hP B) := by
  have hfk : FiniteDimensional ℚ K := inferInstance
  obtain ⟨pP, hpP, hpPP⟩ := CharactersWithLocalConditions.exists_prime_under P
  set B₀ := (B ∪ {l, pP}).filter Nat.Prime
  obtain ⟨P₀, hP₀, hav, hdec⟩ := split_place K B₀ (fun p hp => (Finset.mem_filter.1 hp).2)
  have av : ∀ p, p.Prime → p ∈ B ∪ {l, pP} → (p : Zb) ∉ P₀ := fun p hp hm =>
    hav p (Finset.mem_filter.2 ⟨hm, hp⟩)
  obtain ⟨p₀, hp₀, hp₀P⟩ := CharactersWithLocalConditions.exists_prime_under P₀
  set w₀ := (PolarisedDeformation.pt K P₀ hP₀).v
  set wP := (PolarisedDeformation.pt K P hP).v
  have sameP : ∀ P'', Ov wP P'' → Same K P P'' := fun P'' h => same_place_of_liesOver (liesOver_place₂ hP) h
  have same0 : ∀ P'', Ov w₀ P'' → Same K P₀ P'' := fun P'' h => same_place_of_liesOver (liesOver_place₂ hP₀) h
  have spl0 : PolarisedDeformation.Spl K P₀ := fun x hx => hdec (Subgroup.mem_inf.1 hx).1
  have gd0 : Gd (PolarisedDeformation.kp K) ∅ w₀ := by
    intro P'' h
    obtain ⟨g, hg, rfl⟩ := same0 P'' h
    exact ⟨fun P' hP' _ => absurd hP' (Finset.notMem_empty _), spl_conj spl0 hg⟩
  have l0 : (l : 𝓞 K) ∉ w₀.asIdeal := fun h =>
    av l (Fact.out) (by simp) ((natCast_mem_iff_of_liesOver (liesOver_place₂ hP₀) l).2 h)
  have ap0 : Apart (PolarisedDeformation.kp K) w₀ wP := by
    intro P1 P2 h1 h2 hs
    have e1 := (same_nat (same_mono (subfield_le_self K) (sameP P2 h2)) pP).1 hpPP
    have e2 := (same_nat (same_symm hs) pP).1 e1
    have e3 := (same_nat (same_symm (same0 P1 h1)) pP).1 e2
    exact av pP hpP (by simp) e3
  have good_basePlace : Gd (PolarisedDeformation.kp K) ∅ wP := by
    intro P'' h
    obtain ⟨g, hg, rfl⟩ := sameP P'' h
    exact ⟨fun P' hP' _ => absurd hP' (Finset.notMem_empty _), spl_conj hsP hg⟩
  obtain ⟨S, hS⟩ := CharactersWithLocalConditions.exists_places K (B.filter Nat.Prime) (fun p hp => (Finset.mem_filter.1 hp).2)
  have hCf : Set.Finite {w | w ∈ S ∧ Gd (PolarisedDeformation.kp K) ∅ w ∧ Apart (PolarisedDeformation.kp K) w wP ∧ Apart (PolarisedDeformation.kp K) w w₀} :=
    S.finite_toSet.subset fun w hw => hw.1
  set C := hCf.toFinset
  have hCm : ∀ w, w ∈ C ↔ w ∈ S ∧ Gd (PolarisedDeformation.kp K) ∅ w ∧ Apart (PolarisedDeformation.kp K) w wP ∧ Apart (PolarisedDeformation.kp K) w w₀ :=
    fun w => hCf.mem_toFinset
  obtain ⟨Q₁, hQ₁C, hQ₁pw, hQ₁max⟩ := exists_maximal_pairwise_subset C (Apart (PolarisedDeformation.kp K)) fun _ _ h => apart_symm h
  have hC : ∀ w ∈ Q₁, Gd (PolarisedDeformation.kp K) ∅ w ∧ Apart (PolarisedDeformation.kp K) w wP ∧ Apart (PolarisedDeformation.kp K) w w₀ := fun w hw =>
    ((hCm w).1 (hQ₁C hw)).2
  set Q := insert w₀ Q₁
  have hQgd : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) ∅ w := by
    intro w hw; rcases Finset.mem_insert.1 hw with rfl | hw
    · exact gd0
    · exact (hC w hw).1
  have hQap : ∀ w ∈ Q, Apart (PolarisedDeformation.kp K) w wP := by
    intro w hw; rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ap0
    · exact (hC w hw).2.1
  set BT := B ∪ {l, p₀}
  let A : Ideal Zb → Prop := fun P'' => P''.IsMaximal ∧ ((l : Zb) ∈ P'' ∨ ∃ w ∈ Q, Ov w P'')
  have hA : ∀ P'', A P'' → P''.IsMaximal ∧ ¬ Off BT P'' := by
    rintro P'' ⟨hm, h | ⟨w, hw, hov⟩⟩
    · exact ⟨hm, not_off.2 ⟨l, by simp [BT], Fact.out, h⟩⟩
    · refine ⟨hm, ?_⟩
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact not_off.2 ⟨p₀, by simp [BT], hp₀, (same_nat (same0 P'' hov) p₀).1 hp₀P⟩
      · obtain ⟨p, hp, hpw⟩ := (hS w).1 ((hCm w).1 (hQ₁C hw)).1
        exact not_off.2 ⟨p, by simp [BT, (Finset.mem_filter.1 hp).1], (Finset.mem_filter.1 hp).2,
          (natCast_mem_iff_of_liesOver hov p).2 hpw⟩
  obtain ⟨T, hTA, -, hTcov⟩ := AutomorphyLiftingStatement.reps (finiteDimensional_realSubfield₂ K) A BT hA
  refine ⟨⟨Q, w₀, T, Finset.mem_insert_self _ _, l0, hQgd, ?_, hQap, ?_, ?_,
    fun P' hP' => (hTA P' hP').1, ?_, good_basePlace⟩⟩
  · intro w hw w' hw' hne
    rcases Finset.mem_insert.1 hw with rfl | hw <;> rcases Finset.mem_insert.1 hw' with rfl | hw'
    · exact absurd rfl hne
    · exact apart_symm (hC w' hw').2.2
    · exact (hC w hw).2.2
    · exact hQ₁pw w hw w' hw' hne
  · intro w'' hgd hap hall P'' hov p hpB hp hpP''
    have hw''S : w'' ∈ S := (hS w'').2 ⟨p, Finset.mem_filter.2 ⟨hpB, hp⟩, (natCast_mem_iff_of_liesOver hov p).1 hpP''⟩
    have hw''C : w'' ∈ C := by
      exact (hCm w'').2 ⟨hw''S, hgd, hap, hall w₀ (Finset.mem_insert_self _ _)⟩
    have hnot : w'' ∉ Q₁ := fun h => not_apart_self w'' (hall w'' (Finset.mem_insert_of_mem h))
    obtain ⟨q, hq, hnq⟩ := hQ₁max w'' hw''C hnot
    exact hnq (hall q (Finset.mem_insert_of_mem hq))
  · intro P'' hm hout
    have hnA : ¬ A P'' := fun hA' => by
      obtain ⟨P', hP', hs⟩ := hTcov P'' hA'
      exact hout P' hP' hs
    simp only [A, not_and, not_or, not_exists] at hnA
    obtain ⟨h1, h3⟩ := hnA hm
    exact ⟨h1, fun w hw hov => h3 w hw hov⟩
  · intro P'' hov
    obtain ⟨g, hg, rfl⟩ := sameP P'' hov
    refine ⟨fun P' hP' hs => ?_, spl_conj hsP hg⟩
    have hsP' : Same (PolarisedDeformation.kp K) P P' := same_trans (same_mono (subfield_le_self K) ⟨g, hg, rfl⟩) (same_symm hs)
    rcases (hTA P' hP').2 with h | ⟨w, hw, hov'⟩
    · exact hlP ((same_nat hsP' l).2 h)
    · exact hQap w hw P' (g • P) hov' hov hs

variable {a : ℕ}

theorem occ_of_inf_parahoric_ne_bot {ι : Ql l ≃+* ℂ} (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) (𝒟 : UD0 𝒢 ι 0)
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

end UnitaryLevelSystem
end AutomorphyLifting
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedSectionVars false

namespace AutomorphyLifting
namespace IntegralAutomorphicCongruence
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.S1
noncomputable section

theorem ps_field0 (hF : _root_.TameTaylorWilesSystems.T.FinIdx) (hU : _root_.TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : _root_.TameTaylorWilesSystems.T.Jac)
    (hPs : _root_.TameTaylorWilesSystems.T.Psi) (hL : _root_.TameTaylorWilesSystems.T.PrincipalSeriesOfTraces) (hG : BaseChangeAndInduction.Glob) {l a : ℕ} [Fact l.Prime]
    (ι : Ql l ≃+* ℂ) (K : Fld) [NumberField K]
    (ha1 : 0 < a) (π : AutomorphicRepresentationsGL.Cusp K (Fin a)) (R : Rep a (Ol l))
    (hcont : IsRep (Gal K) R) (hc : AutomorphyLifting.LocalGlobalCompatibleAwayFromEll π ι R)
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
end IntegralAutomorphicCongruence
end AutomorphyLifting
end
section

open scoped Matrix Classical NumberField Kronecker
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedSectionVars false

namespace AutomorphyLifting
namespace IntegralAutomorphicCongruence
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.S1

theorem autOf0' (hGal : AutomorphyLifting.GaloisRepresentationExistsOddRank) (hF : _root_.TameTaylorWilesSystems.T.FinIdx) (hU : _root_.TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : _root_.TameTaylorWilesSystems.T.Jac)
    (hPs : _root_.TameTaylorWilesSystems.T.Psi) (hL : _root_.TameTaylorWilesSystems.T.PrincipalSeriesOfTraces) (hG : BaseChangeAndInduction.Glob) : AutomorphyLifting.T.AutOf0 := by
  intro l a _ K _ ι T 𝒢 𝒟 Q J E ha ha1 hFd hT hTmax hE hρE hsmall hQ
  obtain ⟨-, hξ⟩ := 𝒟.zero rfl
  have hHT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q := fun P hP ho =>
    ⟨fun P' h => absurd h (Finset.notMem_empty _), (hT P hP ho).1, (hT P hP ho).2⟩
  have hG0 : ∀ w : Pl K, Gd (PolarisedDeformation.kp K) T w → Gd (PolarisedDeformation.kp K) ∅ w := fun w hw => goodPlace_base_of_goodPlace hHT hw
  let D' := restrictedFactorDatum 𝒢.D (levelAtPlaces_le 𝒢.D Q J) hG0 (localInclusion_mem_levelAtPlaces 𝒢.D J hHT hQ)
  refine ⟨D', rfl, rfl, fun η hη => ?_⟩
  have hcmp : ∀ x, 𝒟.gd x → AutomorphyLifting.LocalGlobalCompatibleAwayFromEll (𝒟.π x) ι (𝒟.r x) := fun x hx =>
    (hGal l a K ι (𝒟.π x) ha hFd (𝒟.mem x hx).conjSelfDual₂ ⟨0, (𝒟.mem x hx).wt⟩).2 (𝒟.r x) (𝒟.att x hx) (𝒟.ss x)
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

end IntegralAutomorphicCongruence
end AutomorphyLifting
end
