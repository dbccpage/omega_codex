import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.ConjugatePlace
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.SplitPlaceLevels
import Gln.Functoriality.SmallRank.TraceFormula.ParabolicDescent.Resultant
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.SphericalHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalCoefficientSystems
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.CoefficientTransport
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.SemilinearJointEigenvector
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.SphericalHeckeOperators
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
section

open scoped Matrix Classical NumberField
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open UnitaryTraceFormula (A0 StandardMatrixAlgebra HermitianMatrixFrame AlgebraicWeight₂ DefiniteUnitaryForms₂ e0 IsSplitLocalComponent IsSphericalAtInertPlaces)
open UnitaryTraceFormula.SplitPlaceFrame (pG jG FixesSphericalVector)
open UnitaryTraceFormula.UnitaryOrbitalIntegral (U1)
open UnitaryBaseChange (IsIrreducibleSubrepresentation rationalUnitaryInclusion)
open scoped UnitaryBaseChange SimpleTraceFormula TR LocalHarmonicAnalysis
set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.U
open _root_.TameTaylorWilesSystems hiding Aut
variable {K : Fld} [NumberField K] [IsCMField K] {n : ℕ}
variable (K n) in
abbrev FiniteAdelicUnitaryGroup : Type := UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ K (StandardMatrixAlgebra K (n + 1))
variable (K n) in
abbrev RationalUnitarySubgroup : Subgroup (FiniteAdelicUnitaryGroup K n) := (rationalUnitaryInclusion (E := K) (𝔅 := StandardMatrixAlgebra K (n + 1))).range
variable (q : HermitianMatrixFrame (A0 K n))
def iV (w : TameTaylorWilesSystems.Pl K) : Gv w (n + 1) →* FiniteAdelicUnitaryGroup K n := if hw : cP w ≠ w then jG q hw else 1
abbrev pV (w : TameTaylorWilesSystems.Pl K) : FiniteAdelicUnitaryGroup K n →* Gv w (n + 1) := pG q w
structure UnitaryGroupBasicProperties : Prop where
  gd : ∀ w : TameTaylorWilesSystems.Pl K, TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w ↔ cP w ≠ w
  ap : ∀ w w' : TameTaylorWilesSystems.Pl K, Apart (PolarisedDeformation.kp K) w w' ↔ w' ≠ w ∧ w' ≠ cP w
  pi : ∀ w, TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w → ∀ h, pV q w (iV q w h) = h
  po : ∀ w w', TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w → TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w' → Apart (PolarisedDeformation.kp K) w w' → ∀ h, pV q w' (iV q w h) = 1
  cm : ∀ w, TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w → ∀ g h, pV q w g = 1 → Commute g (iV q w h)
  pU : ∀ w, TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w → ∀ u ∈ U1 q, pV q w u ∈ Kx w (n + 1)
  iU : ∀ w, TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w → ∀ h ∈ Kx w (n + 1), iV q w h ∈ U1 q
  cls : ∃ X : Finset (FiniteAdelicUnitaryGroup K n), ∀ x, ∃ δ ∈ RationalUnitarySubgroup K n, ∃ y ∈ X, ∃ u ∈ U1 q, x = δ * y * u
  fin : ∀ x, Finite ↥(U1 q ⊓ (RationalUnitarySubgroup K n).map (MulAut.conj x).toMonoidHom)
  emb : ∀ w, ∀ δ ∈ RationalUnitarySubgroup K n, pV q w δ = 1 → δ = 1
  tors : ∀ δ ∈ RationalUnitarySubgroup K n, ∀ p : ℕ, p.Prime → orderOf δ = p → (Gal (cyc p)).relIndex (Gal K) ≤ n + 1
  opn : ∀ (Q : Finset (TameTaylorWilesSystems.Pl K)) (m : TameTaylorWilesSystems.Pl K → ℕ),
    IsOpen ((U1 q ⊓ ⨅ w ∈ Q, (PrincipalCongruenceSubgroup₅ w (n + 1) (m w)).comap (pV q w) : Subgroup (FiniteAdelicUnitaryGroup K n)) : Set (FiniteAdelicUnitaryGroup K n))
  sph : ∀ g, FixesSphericalVector q g → g ∈ U1 q ∧ ∀ w, cP w ≠ w → pV q w g = 1
variable {q}
def UnitaryGroupBasicProperties.fac (h : UnitaryGroupBasicProperties q) : Fac (PolarisedDeformation.kp K) K ∅ (n + 1) (FiniteAdelicUnitaryGroup K n) (U1 q) := ⟨iV q, pV q, h.pi, h.po, h.cm, h.pU, h.iU⟩
variable (l : ℕ) [Fact l.Prime]
def UnitaryGroupBasicProperties.gr (h : UnitaryGroupBasicProperties q) : DefiniteUnitaryGroupDatum l (n + 1) K ∅ where
  Γ := FiniteAdelicUnitaryGroup K n
  Δ := RationalUnitarySubgroup K n
  U := U1 q
  D := h.fac
  n := 1
  ρ _ := 1
  rep := ⟨rfl, fun _ _ _ _ => (mul_one _).symm⟩
  inv _ _ _ _ := rfl
  int := ⟨⊥, inferInstance, fun _ i j => by
    rw [Subsingleton.elim i j, Matrix.one_apply_eq]; exact one_mem _⟩
  cls := h.cls
  fin := h.fin
  emb w _ := h.emb w
  tors := h.tors
variable {l}
abbrev k1 {d : ℕ} (A : Matrix (Fin d) (Fin d) (Ql l)) : Matrix (Fin 1 × Fin d) (Fin 1 × Fin d) (Ql l) :=
  Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 1) (Fin 1) (Ql l)) A
structure EllAdicCoefficientTransport (ι : Ql l ≃+* ℂ) {lw : AlgebraicWeight₂ (A0 K n)} (D : DefiniteUnitaryForms₂ lw) : Type where
  d : ℕ
  pos : 0 < d
  ξ : FiniteAdelicUnitaryGroup K n →* Matrix (Fin d) (Fin d) (Ql l)
  zero : lw.a = 0 → d = 1 ∧ ξ = 1
  ξ1 : ∀ g, (∀ w : TameTaylorWilesSystems.Pl K, (l : 𝓞 K) ∈ w.asIdeal → pV D.q w g = 1) → ξ g = 1
  int : ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧ ∀ u ∈ U1 D.q, ∀ i j, ξ u i j ∈ OE E
  deep : ∃ m, ∀ u ∈ U1 D.q, (∀ w : TameTaylorWilesSystems.Pl K, (l : 𝓞 K) ∈ w.asIdeal →
    pV D.q w u ∈ PrincipalCongruenceSubgroup₅ w (n + 1) m ∨ pV D.q (cP w) u ∈ PrincipalCongruenceSubgroup₅ (cP w) (n + 1) m) → ∀ i j, ‖(ξ u - 1) i j‖ < 1
  T : D.M.Y →ₛₗ[ι.symm.toRingHom] (FiniteAdelicUnitaryGroup K n → Fin 1 × Fin d → Ql l)
  inj : Function.Injective T
  eqv : ∀ u y x, T (D.M.π u y) x = k1 (ξ u) *ᵥ T y (x * u)
  rng : ∀ f : FiniteAdelicUnitaryGroup K n → Fin 1 × Fin d → Ql l, (∃ y, T y = f) ↔ (∀ δ ∈ RationalUnitarySubgroup K n, ∀ x, f (δ * x) = f x) ∧
    ∃ V : Subgroup (FiniteAdelicUnitaryGroup K n), IsOpen (V : Set (FiniteAdelicUnitaryGroup K n)) ∧ ∀ u ∈ V, ∀ x, k1 (ξ u) *ᵥ f (x * u) = f x
structure IsGaloisRepresentationOfConstituent (ι : Ql l ≃+* ℂ) {lw : AlgebraicWeight₂ (A0 K n)} (D : DefiniteUnitaryForms₂ lw) (Y : Submodule ℂ D.M.Y) (r : Rep (n + 1) (Ol l))
    (σ : ∀ w : TameTaylorWilesSystems.Pl K, Rp (GLv (Fin (n + 1)) w)) : Prop where
  cont : IsRep (Gal K) r
  ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r)
  pol : PolarisedDeformation.Pol (PolarisedDeformation.kp K) K (eps l) (gen r)
  inert : ∀ P : Ideal Zb, P.IsMaximal → ¬ PolarisedDeformation.Spl K P → Unram K P r
  loc : ∀ w, cP w ≠ w → IsSplitLocalComponent D.q D.M Y w (σ w)
  sph : ∀ w P, cP w ≠ w → Ov w P → (l : Zb) ∉ P → (σ w).Sph → PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι K P r (UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (σ w)))

namespace T
def Soft : Prop := ∀ (K : Fld) [NumberField K] [IsCMField K] (n : ℕ) (q : HermitianMatrixFrame (A0 K n)), PolarisedDeformation.Fd K → q.e = e0 K (n + 1) → UnitaryGroupBasicProperties q
def Coef : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] [IsCMField K] (n : ℕ) (ι : Ql l ≃+* ℂ)
  (lw : AlgebraicWeight₂ (A0 K n)) (D : DefiniteUnitaryForms₂ lw), (∀ w : TameTaylorWilesSystems.Pl K, (l : 𝓞 K) ∈ w.asIdeal → cP w ≠ w) → Nonempty (EllAdicCoefficientTransport ι D)
def Span : Prop := ∀ (K : Fld) [NumberField K] [IsCMField K] (n : ℕ) (lw : AlgebraicWeight₂ (A0 K n)) (D : DefiniteUnitaryForms₂ lw)
  (S : Set (FiniteAdelicUnitaryGroup K n)) (c : FiniteAdelicUnitaryGroup K n → ℂ) (y : D.M.Y), (∀ g ∈ S, D.M.π g y = c g • y) →
  (∀ g, FixesSphericalVector D.q g → g ∈ S ∧ c g = 1) → ∃ (t : Finset (Submodule ℂ D.M.Y)) (z : Submodule ℂ D.M.Y → D.M.Y),
    y = ∑ Y ∈ t, z Y ∧ ∀ Y ∈ t, IsIrreducibleSubrepresentation D.M Y ∧ IsSphericalAtInertPlaces D.q D.M Y ∧ z Y ∈ Y ∧ ∀ g ∈ S, D.M.π g (z Y) = c g • z Y
def Loc : Prop := ∀ (K : Fld) [NumberField K] [IsCMField K] (n : ℕ) (lw : AlgebraicWeight₂ (A0 K n)) (D : DefiniteUnitaryForms₂ lw)
  (Y : Submodule ℂ D.M.Y) (w : TameTaylorWilesSystems.Pl K), IsIrreducibleSubrepresentation D.M Y → cP w ≠ w → (∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ) ∧
  ∀ ρ, IsSplitLocalComponent D.q D.M Y w ρ → Y ≤ Submodule.span ℂ {y | ∃ φ : ρ.Y →ₗ[ℂ] D.M.Y, (∀ z, φ z ∈ Y) ∧
    (∀ h z, φ (ρ.π h z) = D.M.π (iV D.q w h) (φ z)) ∧ ∃ z, y = φ z}
def Glob : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] [IsCMField K] (n : ℕ) (ι : Ql l ≃+* ℂ)
  (lw : AlgebraicWeight₂ (A0 K n)) (D : DefiniteUnitaryForms₂ lw) (Y : Submodule ℂ D.M.Y) (σ : ∀ w : TameTaylorWilesSystems.Pl K, Rp (GLv (Fin (n + 1)) w))
  (Q : Finset (TameTaylorWilesSystems.Pl K)) (J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (Gv w (n + 1))) (η : ∀ w : TameTaylorWilesSystems.Pl K, Gv w (n + 1) → Ql l),
  UnitaryGroupBasicProperties D.q → IsIrreducibleSubrepresentation D.M Y → IsSphericalAtInertPlaces D.q D.M Y → (∀ w, cP w ≠ w → IsSplitLocalComponent D.q D.M Y w (σ w)) → IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η →
  (∀ w ∈ Q, TameTaylorWilesSystems.Iso (σ w).π (J w) (fun g => ι (η w g)) ≠ ⊥) →
  (∀ w, cP w ≠ w → w ∉ Q → cP w ∉ Q → (σ w).Sph) →
  ∃ y ∈ Y, y ≠ 0 ∧ ∀ u ∈ U1 D.q, (∀ w ∈ Q, pV D.q w u ∈ J w) → D.M.π u y = ι (∏ w ∈ Q, η w (pV D.q w u)) • y
def Gal : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] [IsCMField K] (n : ℕ) (ι : Ql l ≃+* ℂ)
  (lw : AlgebraicWeight₂ (A0 K n)) (D : DefiniteUnitaryForms₂ lw), Odd (n + 1) → IsDefiniteUnitaryBaseField l (n + 1) K →
  (∀ π, IsConjSelfDualSphericalInert lw.a π → ∃ Y, IsIrreducibleSubrepresentation D.M Y ∧ IsSphericalAtInertPlaces D.q D.M Y ∧ D.IsUnitaryBaseChange₃ Y π) ∧ ∀ Y, IsIrreducibleSubrepresentation D.M Y → IsSphericalAtInertPlaces D.q D.M Y →
    (∀ π, D.IsUnitaryBaseChange₃ Y π → IsConjSelfDualSphericalInert lw.a π ∧ ∃ r, IsGaloisRepresentationOfConstituent ι D Y r (fun w => π.loc w) ∧ PolarisedDeformation.IsAttachedIntegerExponent π ι (PolarisedDeformation.hf (n + 1)) r) ∧
    ((¬ ∃ π, D.IsUnitaryBaseChange₃ Y π) → ∃ r σ, IsGaloisRepresentationOfConstituent ι D Y r σ ∧ ¬ Irr (CharactersWithLocalConditions.Gal K) (gen r))
def SphericalHeckeEigenvalueIsotypic : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (w : TameTaylorWilesSystems.Pl K) (P : Ideal Zb)
  (ρ : Rp (GLv (Fin a) w)) (R : Rep a (Ol l)) (M : Type) [AddCommGroup M] [Module (Ql l) M]
  (τ : Representation (Ql l) (Gv w a) M) (W : Submodule (Ql l) M), 0 < a → Ov w P → ρ.Good →
  (ρ.Sph → PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι K P R ((AutomorphicTensorProduct.sat ρ).map fun α => Polynomial.X -
    Polynomial.C ((SymplecticTransfer.qv w : ℂ) ^ (((a : ℂ) - 1) / 2) * α)).prod) →
  W ≤ Submodule.span (Ql l) {f | ∃ φ : ρ.Y →ₛₗ[ι.symm.toRingHom] M, (∀ y, φ y ∈ W) ∧
    (∀ h y, φ (ρ.π h y) = τ h (φ y)) ∧ ∃ y, f = φ y} →
  W ⊓ TameTaylorWilesSystems.Iso τ (Kx w a) 1 ≠ ⊥ → Unram K P R ∧ ∀ ϖ φ, Unif ϖ → IsFrob K P φ → ∀ f ∈ W ⊓ TameTaylorWilesSystems.Iso τ (Kx w a) 1,
    hkR τ (Kx w a) (Kx w a) 1 (diagonalPowerOnSet ϖ (firstS a 1)) f = (gen R φ⁻¹).val.trace • f
def WeightsAndFormSpacesExist : Prop := ∀ (K : Fld) [NumberField K] [IsCMField K] (n : ℕ), ∃ q : HermitianMatrixFrame (A0 K n), q.e = e0 K (n + 1) ∧
  ∀ wt : (K →+* ℂ) → Fin (n + 1) → ℤ, IsDominantConjSelfDualWeight wt → ∃ (lw : AlgebraicWeight₂ (A0 K n)) (D : DefiniteUnitaryForms₂ lw), lw.a = wt ∧ D.q = q
def Asm : Prop := Soft → Coef → Span → Loc → Glob → Gal → SphericalHeckeEigenvalueIsotypic → WeightsAndFormSpacesExist → UnitaryFormsExistOddRank
end T
end AutomorphyLifting.U
end
end
section

open scoped Matrix Classical NumberField
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open UnitaryTraceFormula (A0 StandardMatrixAlgebra HermitianMatrixFrame AlgebraicWeight₂ DefiniteUnitaryForms₂ e0 IsSplitLocalComponent IsSphericalAtInertPlaces)
open UnitaryTraceFormula.SplitPlaceFrame (pG jG FixesSphericalVector)
open UnitaryTraceFormula.UnitaryOrbitalIntegral (U1)
open UnitaryBaseChange (IsIrreducibleSubrepresentation rationalUnitaryInclusion)
open scoped UnitaryBaseChange SimpleTraceFormula TR LocalHarmonicAnalysis
set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.U
open _root_.TameTaylorWilesSystems hiding Aut
namespace DefiniteUnitaryDatum
variable {K : Fld} [NumberField K] [IsCMField K] {n l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ}
  {lw : AlgebraicWeight₂ (A0 K n)} {D : DefiniteUnitaryForms₂ lw} (t : EllAdicCoefficientTransport ι D)

theorem T_smul (c : Ql l) (y : D.M.Y) : t.T (ι c • y) = c • t.T y := by
  rw [map_smulₛₗ]; simp

def TransportedSubmodule (Y : Submodule ℂ D.M.Y) : Submodule (Ql l) (FiniteAdelicUnitaryGroup K n → Fin 1 × Fin t.d → Ql l) where
  carrier := {f | ∃ y ∈ Y, t.T y = f}
  add_mem' := by rintro _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩; exact ⟨y + z, Y.add_mem hy hz, map_add _ _ _⟩
  zero_mem' := ⟨0, Y.zero_mem, map_zero _⟩
  smul_mem' := by
    rintro c _ ⟨y, hy, rfl⟩
    exact ⟨ι c • y, Y.smul_mem _ hy, T_smul t c y⟩

theorem T_mem {Y : Submodule ℂ D.M.Y} {y : D.M.Y} (hy : y ∈ Y) : t.T y ∈ TransportedSubmodule t Y := ⟨y, hy, rfl⟩

theorem act_T (h : UnitaryGroupBasicProperties D.q) (w : TameTaylorWilesSystems.Pl K) (g : Gv w (n + 1)) (y : D.M.Y) :
    h.fac.act (m := 1) t.ξ w g (t.T y) = t.T (D.M.π (iV D.q w g) y) := by
  funext x
  rw [t.eqv]
  simp only [Fac.act, sh, LinearMap.coe_mk, AddHom.coe_mk, mul_one]
  rfl

theorem xi1 (h : UnitaryGroupBasicProperties D.q) (split : ∀ w : TameTaylorWilesSystems.Pl K, (l : 𝓞 K) ∈ w.asIdeal → cP w ≠ w) {w : TameTaylorWilesSystems.Pl K}
    (hw : Gd (PolarisedDeformation.kp K) ∅ w) (hl : (l : 𝓞 K) ∉ w.asIdeal) (g : Gv w (n + 1)) : t.ξ (iV D.q w g) = 1 :=
  t.ξ1 _ fun w' hw' => h.po w w' hw ((h.gd w').2 (split w' hw'))
    ((h.ap w w').2 ⟨fun e => hl (e ▸ hw'), fun e => hl ((DefiniteUnitaryGroup.nat_c w l).1 (by rw [e] at hw'; exact hw'))⟩) g

theorem T_tr (h : UnitaryGroupBasicProperties D.q) (split : ∀ w : TameTaylorWilesSystems.Pl K, (l : 𝓞 K) ∈ w.asIdeal → cP w ≠ w) {w : TameTaylorWilesSystems.Pl K}
    (hw : Gd (PolarisedDeformation.kp K) ∅ w) (hl : (l : 𝓞 K) ∉ w.asIdeal) (g : Gv w (n + 1)) (y : D.M.Y) :
    t.T (D.M.π (iV D.q w g) y) = h.fac.tr w (Ql l) (Fin 1 × Fin t.d) g (t.T y) := by
  rw [← act_T t h, SphericalHeckeEigenvalues₂.act_eq_tr h.fac t.ξ w g (xi1 t h split hw hl g)]

theorem deep' (h : UnitaryGroupBasicProperties D.q) {m : ℕ} (hm : ∀ u ∈ U1 D.q, (∀ w : TameTaylorWilesSystems.Pl K, (l : 𝓞 K) ∈ w.asIdeal →
      pV D.q w u ∈ PrincipalCongruenceSubgroup₅ w (n + 1) m ∨ pV D.q (cP w) u ∈ PrincipalCongruenceSubgroup₅ (cP w) (n + 1) m) → ∀ i j, ‖(t.ξ u - 1) i j‖ < 1) :
    ∀ u ∈ U1 D.q, (∀ w : TameTaylorWilesSystems.Pl K, (l : 𝓞 K) ∈ w.asIdeal →
      ∃ w', ¬ Apart (PolarisedDeformation.kp K) w w' ∧ pV D.q w' u ∈ PrincipalCongruenceSubgroup₅ w' (n + 1) m) → ∀ i j, ‖(t.ξ u - 1) i j‖ < 1 := by
  intro u hu hp
  refine hm u hu fun w hw => ?_
  obtain ⟨w', na, hk⟩ := hp w hw
  have : w' = w ∨ w' = cP w := by
    by_contra c
    exact na ((h.ap w w').2 (not_or.1 c))
  rcases this with rfl | rfl
  · exact .inl hk
  · exact .inr hk

variable {Q : Finset (TameTaylorWilesSystems.Pl K)} {J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (Gv w (n + 1))}
  {η : ∀ w : TameTaylorWilesSystems.Pl K, Gv w (n + 1) → Ql l}

theorem mem_lev (h : UnitaryGroupBasicProperties D.q) {u : FiniteAdelicUnitaryGroup K n} :
    u ∈ h.fac.levelAtPlaces Q J ↔ u ∈ U1 D.q ∧ ∀ w ∈ Q, pV D.q w u ∈ J w := by
  simp only [Fac.levelAtPlaces, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap]
  rfl

theorem prod_inv (ad : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η) {u : FiniteAdelicUnitaryGroup K n} (hu : ∀ w ∈ Q, pV D.q w u ∈ J w) :
    (∏ w ∈ Q, η w (pV D.q w u⁻¹)) * (∏ w ∈ Q, η w (pV D.q w u)) = 1 := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun w hw => ?_
  obtain ⟨-, -, h1, h2, -⟩ := ad.1 w hw
  rw [map_inv, ← h2 _ (inv_mem (hu w hw)) _ (hu w hw), inv_mul_cancel, h1]

theorem mem_levelForms_iff (h : UnitaryGroupBasicProperties D.q) {f : FiniteAdelicUnitaryGroup K n → Fin 1 × Fin t.d → Ql l} :
    f ∈ (h.gr l).D.CharacterIsotypicForms (h.gr l).Δ ((h.gr l).τ t.ξ) Q J η ↔ (∀ δ ∈ RationalUnitarySubgroup K n, ∀ x, f (δ * x) = f x) ∧
      ∀ u ∈ h.fac.levelAtPlaces Q J, ∀ x, ((∏ w ∈ Q, η w (pV D.q w u⁻¹)) • k1 (t.ξ u)) *ᵥ f (x * u) = f x := Iff.rfl

theorem transport_mem_levelForms (h : UnitaryGroupBasicProperties D.q) (ad : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η) {y : D.M.Y}
    (hy : ∀ u ∈ h.fac.levelAtPlaces Q J, D.M.π u y = ι (∏ w ∈ Q, η w (pV D.q w u)) • y) :
    t.T y ∈ (h.gr l).D.CharacterIsotypicForms (h.gr l).Δ ((h.gr l).τ t.ξ) Q J η := by
  refine (mem_levelForms_iff t h).2 ⟨((t.rng _).1 ⟨y, rfl⟩).1, fun u hu x => ?_⟩
  have e := t.eqv u y x
  rw [hy u hu, T_smul] at e
  rw [Matrix.smul_mulVec, ← e, Pi.smul_apply, smul_smul, prod_inv ad ((mem_lev h).1 hu).2, one_smul]

theorem equivariant_of_transport_mem_levelForms (h : UnitaryGroupBasicProperties D.q) (ad : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η) {y : D.M.Y}
    (hy : t.T y ∈ (h.gr l).D.CharacterIsotypicForms (h.gr l).Δ ((h.gr l).τ t.ξ) Q J η) :
    ∀ u ∈ h.fac.levelAtPlaces Q J, D.M.π u y = ι (∏ w ∈ Q, η w (pV D.q w u)) • y := by
  intro u hu
  have e1 : t.T (ι (∏ w ∈ Q, η w (pV D.q w u⁻¹)) • D.M.π u y) = t.T y := by
    funext x
    have := ((mem_levelForms_iff t h).1 hy).2 u hu x
    rw [Matrix.smul_mulVec, ← t.eqv] at this
    rw [T_smul]
    exact this
  have e2 := t.inj e1
  conv_rhs => rw [← e2]
  rw [smul_smul, ← map_mul, mul_comm, prod_inv ad ((mem_lev h).1 hu).2, map_one, one_smul]

theorem ex_T (h : UnitaryGroupBasicProperties D.q) (ad : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η) {f : FiniteAdelicUnitaryGroup K n → Fin 1 × Fin t.d → Ql l}
    (hf : f ∈ (h.gr l).D.CharacterIsotypicForms (h.gr l).Δ ((h.gr l).τ t.ξ) Q J η) : ∃ y, t.T y = f := by
  have hm : ∀ w, ∃ m, w ∈ Q → PrincipalCongruenceSubgroup₅ w (n + 1) m ≤ J w ∧ ∀ x ∈ PrincipalCongruenceSubgroup₅ w (n + 1) m, η w x = 1 := fun w => by
    by_cases hw : w ∈ Q
    · obtain ⟨-, -, -, -, m, h1, h2⟩ := ad.1 w hw
      exact ⟨m, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun c => (hw c).elim⟩
  choose m hm using hm
  obtain ⟨h1, h2⟩ := (mem_levelForms_iff t h).1 hf
  refine (t.rng f).2 ⟨h1, _, h.opn Q m, fun u hu x => ?_⟩
  have hu' : u ∈ U1 D.q ∧ ∀ w ∈ Q, pV D.q w u ∈ PrincipalCongruenceSubgroup₅ w (n + 1) (m w) := by
    simpa only [Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap] using hu
  have := h2 u ((mem_lev h).2 ⟨hu'.1, fun w hw => (hm w hw).1 (hu'.2 w hw)⟩) x
  rwa [Finset.prod_eq_one (fun w hw => (hm w hw).2 _ (by
    rw [map_inv]; exact inv_mem (hu'.2 w hw))), one_smul] at this

variable {w : TameTaylorWilesSystems.Pl K} {ρ : Rp (GLv (Fin (n + 1)) w)}
theorem span_map (τ : Gv w (n + 1) → Module.End (Ql l) (FiniteAdelicUnitaryGroup K n → Fin 1 × Fin t.d → Ql l))
    (hτ : ∀ g y, t.T (D.M.π (iV D.q w g) y) = τ g (t.T y)) {Y : Submodule ℂ D.M.Y}
    (hY : Y ≤ Submodule.span ℂ {y | ∃ φ : ρ.Y →ₗ[ℂ] D.M.Y, (∀ z, φ z ∈ Y) ∧
      (∀ h z, φ (ρ.π h z) = D.M.π (iV D.q w h) (φ z)) ∧ ∃ z, y = φ z}) :
    TransportedSubmodule t Y ≤ Submodule.span (Ql l) {f | ∃ φ : ρ.Y →ₛₗ[ι.symm.toRingHom] (FiniteAdelicUnitaryGroup K n → Fin 1 × Fin t.d → Ql l),
      (∀ y, φ y ∈ TransportedSubmodule t Y) ∧ (∀ h y, φ (ρ.π h y) = τ h (φ y)) ∧ ∃ y, f = φ y} := by
  rintro _ ⟨y, hy, rfl⟩
  have hy2 := hY hy
  clear hy
  induction hy2 using Submodule.span_induction with
  | mem y hy' =>
    obtain ⟨φ, h1, h2, z, rfl⟩ := hy'
    refine Submodule.subset_span ⟨{
        toFun := fun z => t.T (φ z)
        map_add' := fun a b => by rw [map_add, map_add]
        map_smul' := fun c a => by rw [map_smul, map_smulₛₗ] },
      fun z => T_mem t (h1 z), fun g z => ?_, z, rfl⟩
    show t.T (φ _) = τ g (t.T (φ z))
    rw [h2, hτ]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ ha
end DefiniteUnitaryDatum
end AutomorphyLifting.U
end
end
section

open scoped Matrix Classical NumberField
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open UnitaryTraceFormula (A0 StandardMatrixAlgebra HermitianMatrixFrame AlgebraicWeight₂ DefiniteUnitaryForms₂ e0 IsSplitLocalComponent IsSphericalAtInertPlaces)
open UnitaryTraceFormula.SplitPlaceFrame (pG jG FixesSphericalVector)
open UnitaryTraceFormula.UnitaryOrbitalIntegral (U1)
open UnitaryBaseChange (IsIrreducibleSubrepresentation rationalUnitaryInclusion)
open scoped UnitaryBaseChange SimpleTraceFormula TR LocalHarmonicAnalysis
set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.U
open _root_.TameTaylorWilesSystems hiding Aut
namespace DefiniteUnitaryDatum
variable {K : Fld} [NumberField K] [IsCMField K] {n l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ}
  {lw : AlgebraicWeight₂ (A0 K n)} {D : DefiniteUnitaryForms₂ lw} (t : EllAdicCoefficientTransport ι D)
  {Q : Finset (TameTaylorWilesSystems.Pl K)} {J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (Gv w (n + 1))}
  {η : ∀ w : TameTaylorWilesSystems.Pl K, Gv w (n + 1) → Ql l}

def ConstituentsWithBaseChange (D : DefiniteUnitaryForms₂ lw) : Type := {p : Submodule ℂ D.M.Y × Option (Cusp K (Fin (n + 1))) //
  IsIrreducibleSubrepresentation D.M p.1 ∧ IsSphericalAtInertPlaces D.q D.M p.1 ∧ (∀ π, p.2 = some π → D.IsUnitaryBaseChange₃ p.1 π) ∧ (p.2 = none → ¬ ∃ π, D.IsUnitaryBaseChange₃ p.1 π)}

theorem ex_x {Y : Submodule ℂ D.M.Y} (h1 : IsIrreducibleSubrepresentation D.M Y) (h2 : IsSphericalAtInertPlaces D.q D.M Y) : ∃ x : ConstituentsWithBaseChange D, x.1.1 = Y := by
  by_cases hb : ∃ π, D.IsUnitaryBaseChange₃ Y π
  · obtain ⟨π, hπ⟩ := hb
    exact ⟨⟨(Y, some π), h1, h2, fun π' e => by obtain rfl := Option.some.inj e; exact hπ,
      fun e => by simp at e⟩, rfl⟩
  · exact ⟨⟨(Y, none), h1, h2, fun π e => by simp at e, fun _ => hb⟩, rfl⟩

theorem span' (hs : T.Span) (h : UnitaryGroupBasicProperties D.q) (ad : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η) :
    (h.gr l).D.CharacterIsotypicForms (h.gr l).Δ ((h.gr l).τ t.ξ) Q J η ≤
      ⨆ x : ConstituentsWithBaseChange D, TransportedSubmodule t x.1.1 ⊓ (h.gr l).D.CharacterIsotypicForms (h.gr l).Δ ((h.gr l).τ t.ξ) Q J η := by
  intro f hf
  obtain ⟨y, rfl⟩ := ex_T t h ad hf
  have hy := equivariant_of_transport_mem_levelForms t h ad hf
  have sp : ∀ g, FixesSphericalVector D.q g → g ∈ (h.fac.levelAtPlaces Q J : Set (FiniteAdelicUnitaryGroup K n)) ∧ ι (∏ w ∈ Q, η w (pV D.q w g)) = 1 := by
    intro g hg
    obtain ⟨a, b⟩ := h.sph g hg
    have one : ∀ w ∈ Q, pV D.q w g = 1 := fun w hw => b w ((h.gd w).1 (ad.1 w hw).1)
    refine ⟨(mem_lev h).2 ⟨a, fun w hw => by rw [one w hw]; exact one_mem _⟩, ?_⟩
    rw [Finset.prod_eq_one (fun w hw => by rw [one w hw]; exact (ad.1 w hw).2.2.1), map_one]
  obtain ⟨s, z, e, hz⟩ := hs K n lw D (h.fac.levelAtPlaces Q J : Set (FiniteAdelicUnitaryGroup K n))
    (fun u => ι (∏ w ∈ Q, η w (pV D.q w u))) y hy sp
  have e2 : t.T y = ∑ Y ∈ s, t.T (z Y) := by rw [e, map_sum]
  have main : ∀ W : Submodule (Ql l) (FiniteAdelicUnitaryGroup K n → Fin 1 × Fin t.d → Ql l), (∀ Y ∈ s, t.T (z Y) ∈ W) → t.T y ∈ W :=
    fun W hW => by rw [e2]; exact Submodule.sum_mem _ hW
  refine main _ fun Y hY => ?_
  obtain ⟨i1, i2, i3, i4⟩ := hz Y hY
  obtain ⟨x, rfl⟩ := ex_x i1 i2
  exact Submodule.mem_iSup_of_mem x ⟨T_mem t i3, transport_mem_levelForms t h ad i4⟩

theorem glob' (hg : T.Glob) (h : UnitaryGroupBasicProperties D.q) {Y : Submodule ℂ D.M.Y} {π : Cusp K (Fin (n + 1))}
    (i1 : IsIrreducibleSubrepresentation D.M Y) (i2 : IsSphericalAtInertPlaces D.q D.M Y) (b : D.IsUnitaryBaseChange₃ Y π) (ad : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J η)
    (hI : ∀ w ∈ Q, Iso (π.loc w).π (J w) (fun g => ι (η w g)) ≠ ⊥)
    (hS : ∀ w, Gd (PolarisedDeformation.kp K) ∅ w → (∀ w' ∈ Q, Apart (PolarisedDeformation.kp K) w w') → (π.loc w).Sph) :
    TransportedSubmodule t Y ⊓ (h.gr l).D.CharacterIsotypicForms (h.gr l).Δ ((h.gr l).τ t.ξ) Q J η ≠ ⊥ := by
  obtain ⟨y, hy, y0, e⟩ := hg l K n ι lw D Y (fun w => π.loc w) Q J η h i1 i2 b.2.2 ad hI
    (fun w c a1 a2 => hS w ((h.gd w).2 c) fun w' hw' =>
      (h.ap w w').2 ⟨fun e => a1 (e ▸ hw'), fun e => a2 (e ▸ hw')⟩)
  intro hb
  have : t.T y ∈ TransportedSubmodule t Y ⊓ (h.gr l).D.CharacterIsotypicForms (h.gr l).Δ ((h.gr l).τ t.ξ) Q J η :=
    ⟨T_mem t hy, transport_mem_levelForms t h ad fun u hu => e u ((mem_lev h).1 hu).1 ((mem_lev h).1 hu).2⟩
  rw [hb, Submodule.mem_bot] at this
  exact y0 (t.inj (this.trans (map_zero t.T).symm))

theorem stab' (h : UnitaryGroupBasicProperties D.q) {Y : Submodule ℂ D.M.Y} (i1 : IsIrreducibleSubrepresentation D.M Y) (w : TameTaylorWilesSystems.Pl K) (g : Gv w (n + 1))
    {f : FiniteAdelicUnitaryGroup K n → Fin 1 × Fin t.d → Ql l} (hf : f ∈ TransportedSubmodule t Y) : h.fac.act (m := 1) t.ξ w g f ∈ TransportedSubmodule t Y := by
  obtain ⟨y, hy, rfl⟩ := hf
  rw [act_T]
  exact T_mem t (i1.2.1 _ y hy)

theorem sph' (hF : T.SphericalHeckeEigenvalueIsotypic) (hL : T.Loc) (h : UnitaryGroupBasicProperties D.q) (split : ∀ w : TameTaylorWilesSystems.Pl K, (l : 𝓞 K) ∈ w.asIdeal → cP w ≠ w)
    {Y : Submodule ℂ D.M.Y} (i1 : IsIrreducibleSubrepresentation D.M Y) {r : Rep (n + 1) (Ol l)} {σ : ∀ w : TameTaylorWilesSystems.Pl K, Rp (GLv (Fin (n + 1)) w)}
    (g : IsGaloisRepresentationOfConstituent ι D Y r σ) {w : TameTaylorWilesSystems.Pl K} {P : Ideal Zb} (hw : Gd (PolarisedDeformation.kp K) ∅ w) (hO : Ov w P)
    (hl : (l : 𝓞 K) ∉ w.asIdeal) (hl' : (l : Zb) ∉ P)
    (hne : TransportedSubmodule t Y ⊓ Iso (h.fac.tr w (Ql l) (Fin 1 × Fin t.d)) (Kx w (n + 1)) 1 ≠ ⊥) :
    Unram K P r ∧ ∀ ϖ φ, Unif ϖ → IsFrob K P φ → ∀ f ∈ TransportedSubmodule t Y ⊓ Iso (h.fac.tr w (Ql l) (Fin 1 × Fin t.d)) (Kx w (n + 1)) 1,
      hkR (h.fac.tr w (Ql l) (Fin 1 × Fin t.d)) (Kx w (n + 1)) (Kx w (n + 1)) 1 (diagonalPowerOnSet ϖ (firstS (n + 1) 1)) f =
        (gen r φ⁻¹).val.trace • f := by
  have c := (h.gd w).1 hw
  have lo := g.loc w c
  exact hF l (n + 1) K ι w P (σ w) r _ (h.fac.tr w (Ql l) (Fin 1 × Fin t.d)) (TransportedSubmodule t Y) (Nat.succ_pos n) hO lo.1
    (fun hs => g.sph w P c hO hl' hs)
    (span_map t (fun g => h.fac.tr w (Ql l) (Fin 1 × Fin t.d) g) (T_tr t h split hw hl)
      ((hL K n lw D Y w i1 c).2 _ lo)) hne

theorem ud0 (hS : T.Span) (hL : T.Loc) (hGl : T.Glob) (hG : T.Gal) (hF : T.SphericalHeckeEigenvalueIsotypic)
    (hp : ∀ (w : TameTaylorWilesSystems.Pl K) (P : Ideal Zb), Ov w P → ((l : Zb) ∈ P ↔ (l : 𝓞 K) ∈ w.asIdeal))
    (c0 : Cusp K (Fin (n + 1))) (h : UnitaryGroupBasicProperties D.q) (t : EllAdicCoefficientTransport ι D) (odd : Odd (n + 1)) (bf : IsDefiniteUnitaryBaseField l (n + 1) K)
    (split : ∀ w : TameTaylorWilesSystems.Pl K, (l : 𝓞 K) ∈ w.asIdeal → cP w ≠ w) : Nonempty (UD0 (h.gr l) ι lw.a) := by
  obtain ⟨G1, G2⟩ := hG l K n ι lw D odd bf
  have key : ∀ x : ConstituentsWithBaseChange D, ∃ (r : Rep (n + 1) (Ol l)) (σ : ∀ w : TameTaylorWilesSystems.Pl K, Rp (GLv (Fin (n + 1)) w)),
      IsGaloisRepresentationOfConstituent ι D x.1.1 r σ ∧ (∀ π, x.1.2 = some π → IsConjSelfDualSphericalInert lw.a π ∧ PolarisedDeformation.IsAttachedIntegerExponent π ι (PolarisedDeformation.hf (n + 1)) r) ∧
        (x.1.2 = none → ¬ Irr (CharactersWithLocalConditions.Gal K) (gen r)) := by
    rintro ⟨⟨Y, o⟩, h1, h2, h3, h4⟩
    cases o with
    | none =>
      obtain ⟨r, σ, g, ni⟩ := (G2 Y h1 h2).2 (h4 rfl)
      exact ⟨r, σ, g, fun π e => by simp at e, fun _ => ni⟩
    | some π =>
      obtain ⟨m, r, g, a⟩ := (G2 Y h1 h2).1 π (h3 π rfl)
      exact ⟨r, _, g, fun π' e => by obtain rfl := Option.some.inj e; exact ⟨m, a⟩, fun e => by simp at e⟩
  choose r σ hx h1 h2 using key
  have bc : ∀ x : ConstituentsWithBaseChange D, (∃ π, x.1.2 = some π) → D.IsUnitaryBaseChange₃ x.1.1 (x.1.2.getD c0) := by
    rintro x ⟨π, e⟩
    rw [e]
    exact x.2.2.2.1 π e
  exact ⟨{
    d := t.d
    pos := t.pos
    ξ := t.ξ
    zero := t.zero
    ξ1 := fun w hw hl g => xi1 t h split hw hl g
    int := t.int
    deep := let ⟨m, hm⟩ := t.deep; ⟨m, deep' t h hm⟩
    X := ConstituentsWithBaseChange D
    V := fun x => TransportedSubmodule t x.1.1
    stab := fun x w _ g f hf => stab' t h x.2.1 w g hf
    span := fun Q J η ad => span' t hS h ad
    r := r
    cont := fun x => (hx x).cont
    ss := fun x => (hx x).ss
    pol := fun x => (hx x).pol
    inert := fun x P hP hn => (hx x).inert P hP hn
    sph := fun x w P hw hO hl hne => sph' t hF hL h split x.2.1 (hx x) hw hO (fun c => hl ((hp w P hO).2 c)) hl hne
    gd := fun x => ∃ π, x.1.2 = some π
    π := fun x => x.1.2.getD c0
    up := fun x hi => by
      cases e : x.1.2 with
      | none => exact absurd hi (h2 x e)
      | some π => exact ⟨π, rfl⟩
    mem := fun x hg => by
      obtain ⟨π, e⟩ := hg
      show IsConjSelfDualSphericalInert lw.a (x.1.2.getD c0)
      rw [e]
      exact (h1 x π e).1
    att := fun x hg => by
      obtain ⟨π, e⟩ := hg
      show PolarisedDeformation.IsAttachedIntegerExponent (x.1.2.getD c0) ι (PolarisedDeformation.hf (n + 1)) (r x)
      rw [e]
      exact (h1 x π e).2
    desc := fun s hs => by
      obtain ⟨Y, i1, i2, b⟩ := G1 s hs
      exact ⟨⟨(Y, some s), i1, i2, fun π e => by obtain rfl := Option.some.inj e; exact b,
        fun e => by simp at e⟩, ⟨s, rfl⟩, rfl⟩
    loc := fun x w hg hw => span_map t (fun g => h.fac.act (m := 1) t.ξ w g)
      (fun g y => (act_T t h w g y).symm)
      ((hL K n lw D _ w x.2.1 ((h.gd w).1 hw)).2 _ ((bc x hg).2.2 w ((h.gd w).1 hw)))
    glob := fun x Q J η hg ad hI hS' => glob' t hGl h x.2.1 x.2.2.1 (bc x hg) ad hI hS' }⟩
end DefiniteUnitaryDatum

theorem asm (ne : ∀ (l a : ℕ) (K : Fld) [NumberField K], l.Prime → 0 < a → AutomorphyLifting.IsDefiniteUnitaryBaseField l a K →
    Nonempty (AutomorphicRepresentationsGL.Cusp K (Fin a))) : T.Asm := by
  intro hSoft hCoef hSpan hLoc hGlob hGal hSphericalHeckeEigenvalueIsotypic hWts l a _ K _ ι ho h1 bf
  have : IsCMField K := (TameTaylorWilesSystems.UnitaryDatumConstruction₂.placesAndPrimesCM_holds K bf.fd).some
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  obtain ⟨-, -, hOvE, -, hSpl, hp, -, -⟩ := TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict K bf.fd
  have split : ∀ w : TameTaylorWilesSystems.Pl K, (l : 𝓞 K) ∈ w.asIdeal → cP w ≠ w := fun w hw => by
    obtain ⟨P, hP⟩ := hOvE w
    exact (hSpl w P hP).1 (bf.ell P hP.1 ((hp l w P hP).2 hw)).1
  obtain ⟨q, qe, hq⟩ := hWts K n
  have h : UnitaryGroupBasicProperties q := hSoft K n q bf.fd qe
  refine ⟨h.gr l, rfl, fun _ => rfl, fun wt hwt => ?_⟩
  obtain ⟨lw, D, rfl, rfl⟩ := hq wt hwt
  obtain ⟨t⟩ := hCoef l K n ι lw D split
  obtain ⟨c0⟩ := ne l (n + 1) K (Fact.out) (Nat.succ_pos n) bf
  exact DefiniteUnitaryDatum.ud0 hSpan hLoc hGlob hGal hSphericalHeckeEigenvalueIsotypic (hp l) c0 h t ho bf split
end AutomorphyLifting.U
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open TameTaylorWilesSystems.UnitaryDatumConstruction₂ (trM cjH conjHom_apply₄)
set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.U.DefiniteUnitaryDeepLevel
variable {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ} (e : Fin d ≃ κ)

def tv (F : κ → ℂ) : Fin d → Ql l := fun j => ι.symm (F (e j))
def bv (v : Fin d → Ql l) : κ → ℂ := fun k => ι (v (e.symm k))
theorem tv_bv_eq_self (v : Fin d → Ql l) : tv ι e (bv ι e v) = v := by
  funext j; simp [tv, bv]
theorem transportVector_injective {F G : κ → ℂ} (h : tv ι e F = tv ι e G) : F = G := by
  funext k
  have := congrFun h (e.symm k)
  simpa [tv] using this
theorem transportVector_add (F G : κ → ℂ) : tv ι e (F + G) = tv ι e F + tv ι e G := by
  funext j; simp [tv]
theorem transportVector_smul (c : ℂ) (F : κ → ℂ) : tv ι e (c • F) = ι.symm c • tv ι e F := by
  funext j; simp [tv]
theorem tv_mulVec₂ (M : Matrix κ κ ℂ) (F : κ → ℂ) : tv ι e (M *ᵥ F) = trM ι e M *ᵥ tv ι e F := by
  funext j
  simp only [tv, Matrix.mulVec, dotProduct, trM, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, map_sum, map_mul,
    ← e.sum_comp]

theorem k1_mv (A : Matrix (Fin d) (Fin d) (Ql l)) (v : Fin 1 × Fin d → Ql l) (p : Fin 1 × Fin d) :
    (k1 A *ᵥ v) p = (A *ᵥ fun j => v (0, j)) p.2 := by
  obtain ⟨a, j⟩ := p
  obtain rfl : a = 0 := Subsingleton.elim _ _
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]

variable {Γ R Y : Type} [Group Γ] [TopologicalSpace Γ] [Group R] [AddCommGroup Y] [Module ℂ Y]
  (τ : Γ →* Matrix κ κ ℂ) (X : GL (Fin d) (Ql l))

def xi : Γ →* Matrix (Fin d) (Fin d) (Ql l) := (cjH X).comp ((trM ι e).comp τ)
theorem xi_apply (g : Γ) : xi ι e τ X g = X.val * trM ι e (τ g) * X⁻¹.val := rfl
def TransportMatrix₂ (g : Γ) : Matrix (Fin d) (Fin d) (Ql l) := xi ι e τ X g⁻¹ * X.val
def TransportMatrixInv (g : Γ) : Matrix (Fin d) (Fin d) (Ql l) := X⁻¹.val * xi ι e τ X g
theorem B_A (g : Γ) : TransportMatrixInv ι e τ X g * TransportMatrix₂ ι e τ X g = 1 := by
  rw [TransportMatrixInv, TransportMatrix₂, mul_assoc, ← mul_assoc (xi ι e τ X g), ← map_mul, mul_inv_cancel, map_one, one_mul, Units.inv_mul]
theorem A_B (g : Γ) : TransportMatrix₂ ι e τ X g * TransportMatrixInv ι e τ X g = 1 := by
  rw [TransportMatrixInv, TransportMatrix₂, mul_assoc, ← mul_assoc X.val, Units.mul_inv, one_mul, ← map_mul, inv_mul_cancel, map_one]
theorem xi_Am (u x : Γ) : xi ι e τ X u * TransportMatrix₂ ι e τ X (x * u) = TransportMatrix₂ ι e τ X x := by
  rw [TransportMatrix₂, TransportMatrix₂, ← mul_assoc, ← map_mul, mul_inv_rev, mul_inv_cancel_left]
theorem Am_t (a x : Γ) : TransportMatrix₂ ι e τ X (a * x) * trM ι e (τ a) = TransportMatrix₂ ι e τ X x := by
  have h : trM ι e (τ a⁻¹) * trM ι e (τ a) = 1 := by
    rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  rw [TransportMatrix₂, TransportMatrix₂, mul_inv_rev, map_mul, xi_apply ι e τ X a⁻¹]
  calc _ = xi ι e τ X x⁻¹ * (X.val * trM ι e (τ a⁻¹) * (X⁻¹.val * X.val) * trM ι e (τ a)) := by
        simp only [mul_assoc]
    _ = _ := by rw [Units.inv_mul, mul_one, mul_assoc X.val, h, mul_one]
theorem Bm_mul_eq_trM_mul (a x : Γ) : TransportMatrixInv ι e τ X (a * x) = trM ι e (τ a) * TransportMatrixInv ι e τ X x := by
  rw [TransportMatrixInv, TransportMatrixInv, map_mul, xi_apply ι e τ X a]
  calc _ = (X⁻¹.val * X.val) * trM ι e (τ a) * (X⁻¹.val * xi ι e τ X x) := by simp only [mul_assoc]
    _ = _ := by rw [Units.inv_mul, one_mul]
theorem Bm_mul_eq_mul_xi (x u : Γ) : TransportMatrixInv ι e τ X (x * u) = TransportMatrixInv ι e τ X x * xi ι e τ X u := by
  rw [TransportMatrixInv, TransportMatrixInv, map_mul, mul_assoc]

def Tm (i : Y →ₗ[ℂ] (Γ → κ → ℂ)) : Y →ₛₗ[ι.symm.toRingHom] (Γ → Fin 1 × Fin d → Ql l) where
  toFun y g p := (TransportMatrix₂ ι e τ X g *ᵥ tv ι e (i y g)) p.2
  map_add' a b := by
    funext g p
    simp only [map_add, Pi.add_apply, transportVector_add, Matrix.mulVec_add]
  map_smul' c y := by
    funext g p
    simp only [map_smul, Pi.smul_apply, transportVector_smul, Matrix.mulVec_smul]
    rfl
theorem transportMap_apply (i : Y →ₗ[ℂ] (Γ → κ → ℂ)) (y g p) : Tm ι e τ X i y g p = (TransportMatrix₂ ι e τ X g *ᵥ tv ι e (i y g)) p.2 := rfl
theorem Tm_eq_Am_mulVec_tv (i : Y →ₗ[ℂ] (Γ → κ → ℂ)) (y g) : (fun j => Tm ι e τ X i y g (0, j)) = TransportMatrix₂ ι e τ X g *ᵥ tv ι e (i y g) := rfl

variable {ι e τ X} {i : Y →ₗ[ℂ] (Γ → κ → ℂ)}
theorem transportMap_injective (hi : Function.Injective i) : Function.Injective (Tm ι e τ X i) := fun a b h => by
  refine hi (funext fun g => transportVector_injective ι e ?_)
  have h1 : TransportMatrix₂ ι e τ X g *ᵥ tv ι e (i a g) = TransportMatrix₂ ι e τ X g *ᵥ tv ι e (i b g) := by
    rw [← Tm_eq_Am_mulVec_tv, ← Tm_eq_Am_mulVec_tv, h]
  have h2 := congrArg (TransportMatrixInv ι e τ X g *ᵥ ·) h1
  simpa only [Matrix.mulVec_mulVec, B_A, Matrix.one_mulVec] using h2
theorem Tm_equivariant {π : Γ → Y → Y} (hπ : ∀ x y g, i (π x y) g = i y (g * x)) (u y x) :
    Tm ι e τ X i (π u y) x = k1 (xi ι e τ X u) *ᵥ Tm ι e τ X i y (x * u) := by
  funext p
  rw [k1_mv, Tm_eq_Am_mulVec_tv, Matrix.mulVec_mulVec, xi_Am, transportMap_apply, hπ]
theorem mem_range_Tm_iff (rat : R →* Γ) (ρ : R →* Matrix κ κ ℂ) (hr : ∀ γ, τ (rat γ) = ρ γ)
    (hF : ∀ F, F ∈ LinearMap.range i ↔ (∀ γ g, F (rat γ * g) = ρ γ *ᵥ F g) ∧
      ∃ U : Subgroup Γ, IsOpen (U : Set Γ) ∧ ∀ u ∈ U, ∀ g, F (g * u) = F g)
    (f : Γ → Fin 1 × Fin d → Ql l) : (∃ y, Tm ι e τ X i y = f) ↔ (∀ δ ∈ rat.range, ∀ x, f (δ * x) = f x) ∧
    ∃ V : Subgroup Γ, IsOpen (V : Set Γ) ∧ ∀ u ∈ V, ∀ x, k1 (xi ι e τ X u) *ᵥ f (x * u) = f x := by
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨h1, U, hU, h2⟩ := (hF (i y)).1 ⟨y, rfl⟩
    refine ⟨?_, U, hU, fun u hu x => ?_⟩
    · rintro _ ⟨γ, rfl⟩ x
      funext p
      rw [transportMap_apply, transportMap_apply, h1, tv_mulVec₂, ← hr, Matrix.mulVec_mulVec, Am_t]
    · funext p
      rw [k1_mv, Tm_eq_Am_mulVec_tv, Matrix.mulVec_mulVec, xi_Am, transportMap_apply, h2 u hu]
  · rintro ⟨h1, V, hV, h2⟩
    let f' : Γ → Fin d → Ql l := fun g j => f g (0, j)
    have e2 : ∀ u ∈ V, ∀ x, xi ι e τ X u *ᵥ f' (x * u) = f' x := fun u hu x => by
      funext j
      have := congrFun (h2 u hu x) (0, j)
      rwa [k1_mv] at this
    let F : Γ → κ → ℂ := fun g => bv ι e (TransportMatrixInv ι e τ X g *ᵥ f' g)
    have tF : ∀ g, tv ι e (F g) = TransportMatrixInv ι e τ X g *ᵥ f' g := fun g => tv_bv_eq_self ι e _
    obtain ⟨y, hy⟩ := (hF F).2 ⟨fun γ g => transportVector_injective ι e (by
      rw [tv_mulVec₂, tF, tF, ← hr, Bm_mul_eq_trM_mul, ← Matrix.mulVec_mulVec]
      have : f' (rat γ * g) = f' g := funext fun j => congrFun (h1 _ ⟨γ, rfl⟩ g) (0, j)
      rw [this]), V, hV, fun u hu g => transportVector_injective ι e (by
      rw [tF, tF, Bm_mul_eq_mul_xi, ← Matrix.mulVec_mulVec, e2 u hu])⟩
    refine ⟨y, funext fun g => funext fun p => ?_⟩
    rw [transportMap_apply, hy, tF, Matrix.mulVec_mulVec, A_B, Matrix.one_mulVec]
    obtain ⟨a, j⟩ := p
    obtain rfl : a = 0 := Subsingleton.elim _ _
    rfl
end AutomorphyLifting.U.DefiniteUnitaryDeepLevel
end
end
section
open scoped Matrix Classical NumberField
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicComparison (Rp GLv)
open scoped UnitaryBaseChange SimpleTraceFormula TR LocalHarmonicAnalysis
set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.U
open _root_.TameTaylorWilesSystems hiding Aut

theorem esymm_one (s : Multiset ℂ) : s.esymm 1 = s.sum := by
  simp [Multiset.esymm, Multiset.powersetCard_one, Multiset.map_map, Function.comp_def]

theorem sphericalHeckeEigenvalueIsotypic_holds : T.SphericalHeckeEigenvalueIsotypic := by
  intro l a _ K _ ι w P ρ R M _ _ τ W ha hw hg hFr hW hne
  have h1 : (fun g : Gv w a => ι ((1 : Gv w a → Ql l) g)) = 1 := by funext; simp
  have LV : ∀ f ∈ W ⊓ Iso τ (Kx w a) 1, ∃ (n : ℕ) (φ : Fin n → (ρ.Y →ₛₗ[ι.symm.toRingHom] M))
      (y : Fin n → ρ.Y), (∀ i, (∀ y, φ i y ∈ W) ∧ ∀ h y, φ i (ρ.π h y) = τ h (φ i y)) ∧
      (∀ i, y i ∈ Iso ρ.π (Kx w a) 1) ∧ f = ∑ i, φ i (y i) := fun f hf => by
    obtain ⟨n, φ, y, a1, a2, a3⟩ := S1.loc_vec ι ρ hg τ (Kx w a) le_rfl S1.principalCongruenceSubgroup_le_maximalCompact 1 rfl
      (fun _ _ _ _ => (mul_one 1).symm) (fun _ _ => rfl) W hW (Submodule.mem_inf.1 hf).1
      (Submodule.mem_inf.1 hf).2
    exact ⟨n, φ, y, a1, fun i => h1 ▸ a2 i, a3⟩
  obtain ⟨f0, hf0, hf00⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨n, φ0, y0, -, hy0, hs0⟩ := LV f0 hf0
  obtain ⟨i0, hi0⟩ : ∃ i, y0 i ≠ 0 := by
    by_contra hc; push_neg at hc
    exact hf00 (by rw [hs0]; exact Finset.sum_eq_zero fun i _ => by rw [hc i]; exact map_zero _)
  have hsph : ρ.Sph := ⟨y0 i0, hi0, fun k hk => by
    have := S1.mem_Iso.1 (hy0 i0) k (S1.integralGL_le_Kx hk); simpa using this⟩
  obtain ⟨hU, hch⟩ := hFr hsph
  refine ⟨hU, fun ϖ φ hϖ hφ f hf => ?_⟩
  set c : ℂ := (SymplecticTransfer.δnh w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj a 1)) : ℂ) * (AutomorphicTensorProduct.sat ρ).esymm 1 with hc'
  obtain ⟨n, φ', y, hφ', hy, hs⟩ := LV f hf
  have step : hkR τ (Kx w a) (Kx w a) 1 (diagonalPowerOnSet ϖ (firstS a 1)) f = ι.symm c • f := by
    rw [hs, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (TameTaylorWilesSystems.finIdx K w a (fun _ => 0) (fun _ => 0) (diagonalPowerOnSet ϖ (firstS a 1))).1
    have hk' : hkR ρ.π (Kx w a) (Kx w a) 1 (diagonalPowerOnSet ϖ (firstS a 1)) (y i) = c • y i :=
      spherical_hecke_eq_esymm_satake hg hsph hϖ ha (hy i)
    rw [← S1.map_doubleCoset_hecke ι ρ.π τ (φ' i) (hφ' i).2 _ _ 1 1 (fun _ => by simp), hk', map_smulₛₗ]
    rfl
  rw [step]
  congr 1
  apply ι.injective
  obtain ⟨α, -, hα⟩ := sat_spec hg hsph
  have hc := hch φ hφ
  rw [S1.trace_hp ι _ _ _ (by rw [hα]; simp [AutomorphicRepresentationsGL.ms]) ha hc, RingEquiv.apply_symm_apply, hc', esymm_one,
    TameTaylorWilesSystems.ParahoricBlocks.delta_one w ha]
  simp [SymplecticTransfer.qv]
end AutomorphyLifting.U
end
end
