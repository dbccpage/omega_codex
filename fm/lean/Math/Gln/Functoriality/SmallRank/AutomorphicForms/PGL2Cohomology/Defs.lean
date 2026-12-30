import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.Defs
import Gln.Functoriality.SmallRank.LinearAlgebra.CharacteristicPolynomial.TracesOfPowers
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.FreeComplexes
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.MinimalModels
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField IsDedekindDomain MvPolynomial
open ArithmeticGroupCohomology (Level PGa PGq rationalToAdelicPGL localToAdelicPGL prodSubgroupPGL prodGL localComponentGL)

noncomputable section
namespace DerivedPatching
section
variable {F : Type} [Field F] [NumberField F] {S : Type} [CommRing S]
def IwahoriLevelOn (D : Finset (AdelicSymplecticBasics.Pl F)) (w : AdelicSymplecticBasics.Pl F) : Subgroup (TameTaylorWilesSystems.Gv w 2) := if w ∈ D then TameTaylorWilesSystems.IwahoriSubgroup₃ w 2 else TameTaylorWilesSystems.Kx w 2
def psi (w : AdelicSymplecticBasics.Pl F) (c : TameTaylorWilesSystems.Fv w → S) : TameTaylorWilesSystems.Gv w 2 → S := TameTaylorWilesSystems.chB w (fun i => i.val) ![c, fun y => c y⁻¹]
def hkE (w : AdelicSymplecticBasics.Pl F) (J : Subgroup (TameTaylorWilesSystems.Gv w 2)) (ψ : TameTaylorWilesSystems.Gv w 2 → S) (δ : TameTaylorWilesSystems.Gv w 2) : MonoidAlgebra S (PGa F) :=
  ∑ᶠ x : J ⧸ TameTaylorWilesSystems.cap J J δ, MonoidAlgebra.single (localToAdelicPGL w ((x.out : J) * δ)) (ψ (x.out : J)⁻¹.val)
structure PGL2IwahoriSystem (S : Type) [CommRing S] (D : Finset (AdelicSymplecticBasics.Pl F)) (c : ∀ w : AdelicSymplecticBasics.Pl F, TameTaylorWilesSystems.Fv w → S)
    (I : Set (AdelicSymplecticBasics.Pl F)) (ϖ : ∀ w : AdelicSymplecticBasics.Pl F, (TameTaylorWilesSystems.Fv w)ˣ) : Type where
  L : Level S (PGa F)
  hK : L.K = prodSubgroupPGL (IwahoriLevelOn D)
  hχ : ∀ g ∈ prodGL (IwahoriLevelOn D), ∀ h : Matrix.ProjGenLinGroup.mk g ∈ L.K,
    (L.χ ⟨_, h⟩ : S) = ∏ w ∈ D, psi w (c w) (localComponentGL w g)
  a : L.Act (MvPolynomial I S)
  hop : ∀ w : I, a.op (X w) - hkE w.1 (IwahoriLevelOn D w) (if w.1 ∈ D then psi w.1 (c w) else 1)
    (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ w) (TameTaylorWilesSystems.firstS 2 1)) ∈ L.ideal
variable {D : Finset (AdelicSymplecticBasics.Pl F)} {c : ∀ w : AdelicSymplecticBasics.Pl F, TameTaylorWilesSystems.Fv w → S} {I : Set (AdelicSymplecticBasics.Pl F)}
  {ϖ : ∀ w : AdelicSymplecticBasics.Pl F, (TameTaylorWilesSystems.Fv w)ˣ}
abbrev PGL2IwahoriSystem.H (Y : PGL2IwahoriSystem S D c I ϖ) (N : Type) [AddCommGroup N] [Module S N] (j : ℕ) : ModuleCat (MvPolynomial I S) :=
  ArithmeticGroupCohomology.coh Y.a N (rationalToAdelicPGL F) j
def PGL2IwahoriSystem.Eig (Y : PGL2IwahoriSystem S D c I ϖ) (u : I → S) (j : ℕ) : Prop := ∃ x : Y.H S j, x ≠ 0 ∧
  ∀ w : I, (X w : MvPolynomial I S) • x = (C (u w) : MvPolynomial I S) • x
def Tm (D : Finset (AdelicSymplecticBasics.Pl F)) (c : ∀ w : AdelicSymplecticBasics.Pl F, TameTaylorWilesSystems.Fv w → S) (ϖ : ∀ w : AdelicSymplecticBasics.Pl F, (TameTaylorWilesSystems.Fv w)ˣ) : Prop :=
  (∀ w ∈ D, TameTaylorWilesSystems.IsTameChar w (c w)) ∧ ∀ w, TameTaylorWilesSystems.Unif (ϖ w)
end
def PrimaryPart {T : Type} [CommRing T] (𝔪 : Ideal T) (M : Type) [AddCommGroup M] [Module T M] : Submodule T M :=
  ⨅ f ∈ 𝔪, ⨆ n : ℕ, Submodule.torsionBy T M (f ^ n)
variable {l : ℕ} [Fact l.Prime] {E : Cf l}
def residualSystemMaximalIdeal {S I : Type} [CommRing S] (e : S →+* OE E) (a : I → OE E) : Ideal (MvPolynomial I S) :=
  RingHom.ker ((rs E).comp (eval₂Hom e a))
def IsPlacesUnder {F : Fld} (U : Set (Ideal Zb)) (D : Finset (TameTaylorWilesSystems.Pl F)) : Prop := ∀ w, w ∈ D ↔ ∃ P ∈ U, TameTaylorWilesSystems.Ov w P
def HeckePolynomialComparisonPlaces (l : ℕ) (F : Fld) (B : Finset ℕ) (U : Set (Ideal Zb)) : Set (TameTaylorWilesSystems.Pl F) :=
  {w | ∀ P, TameTaylorWilesSystems.Ov w P → ModularityOverCMFields.Cmp l F B U P}
def Trc {F : Fld} (ρb : Rep 2 (kl l)) (w : TameTaylorWilesSystems.Pl F) (a : OE E) : Prop :=
  ∀ P φ, TameTaylorWilesSystems.Ov w P → IsFrob F P φ → rs E a = (ρb φ⁻¹).val.trace
def Rgl (F : Fld) (ρb : Rep 2 (kl l)) (P : Ideal Zb) (α β : OE E) : Prop := rs E α ≠ rs E β ∧ ∀ φ, IsFrob F P φ →
  (ρb φ⁻¹).val.charpoly = (Polynomial.X - Polynomial.C (rs E α)) * (Polynomial.X - Polynomial.C (rs E β))

structure TaylorWilesData (F : Fld) (E : Cf l) (q : ℕ) : Type where
  P : Fin q → Ideal Zb
  w : Fin q → TameTaylorWilesSystems.Pl F
  w' : Fin q → TameTaylorWilesSystems.Pl F
  α : Fin q → OE E
  β : Fin q → OE E
  α' : Fin q → OE E
  β' : Fin q → OE E
structure TaylorWilesData.Ok {F : Fld} {q : ℕ} (Q : TaylorWilesData F E q) (I : Set (TameTaylorWilesSystems.Pl F)) (ρb : Rep 2 (kl l)) (N : ℕ) : Prop where
  ov : ∀ i, TameTaylorWilesSystems.Ov (Q.w i) (Q.P i)
  ov' : ∀ i s, ModularityOverCMFields.InducesComplexConjugation F s → TameTaylorWilesSystems.Ov (Q.w' i) (s • Q.P i)
  mem : ∀ i, Q.w i ∈ I ∧ Q.w' i ∈ I
  inj : Function.Injective (Sum.elim Q.w Q.w')
  cyc : ∀ i, loc F (Q.P i) ≤ Gal (cyc (l ^ (N + 2)))
  reg : ∀ i, Rgl F ρb (Q.P i) (Q.α i) (Q.β i)
  reg' : ∀ i s, ModularityOverCMFields.InducesComplexConjugation F s → Rgl F ρb (s • Q.P i) (Q.α' i) (Q.β' i)
def TaylorWilesData.off {F : Fld} {q : ℕ} (Q : TaylorWilesData F E q) (I : Set (TameTaylorWilesSystems.Pl F)) : Set (TameTaylorWilesSystems.Pl F) :=
  {w ∈ I | ∀ i, w ≠ Q.w i ∧ w ≠ Q.w' i}
def TaylorWilesData.lev {F : Fld} {q : ℕ} (Q : TaylorWilesData F E q) (D : Finset (TameTaylorWilesSystems.Pl F)) : Finset (TameTaylorWilesSystems.Pl F) :=
  D ∪ Finset.univ.image Q.w ∪ Finset.univ.image Q.w'
structure TaylorWilesData.Ch {F : Fld} [NumberField F] {q : ℕ} (Q : TaylorWilesData F E q) (N : ℕ) (D : Finset (TameTaylorWilesSystems.Pl F)) (I : Set (TameTaylorWilesSystems.Pl F))
    (ρb : Rep 2 (kl l)) (cU : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → OE E) (c : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → PolarisedDeformation.DiamondGroupRing E q N)
    (a : I → OE E) : Prop where
  atU : ∀ w ∈ D, ∀ y, c w y = algebraMap _ _ (cU w y)
  atQ : ∀ i y, ∃ n : ZMod (l ^ N), c (Q.w i) y = AddMonoidAlgebra.single (Pi.single i n) 1
  atC : ∀ i y, c (Q.w' i) y = 1
  ord : ∀ w ∈ D, ∀ y, Valued.v y = 1 → cU w y ^ l = 1
  alt : (∀ w ∈ D, ∀ y, Valued.v y = 1 → cU w y = 1) ∨ ∀ w ∈ D, ∃ y, Valued.v y = 1 ∧ cU w y ≠ 1
  tr : ∀ w : I, w.1 ∈ Q.off I → Trc ρb w.1 (a w)
  eig : ∀ (w : I) i, (w.1 = Q.w i → a w = Q.α i) ∧ (w.1 = Q.w' i → a w = Q.α' i)
structure IsLiftOfLevelType (F : Fld) [NumberField F] (U : Set (Ideal Zb)) (ρb : Rep 2 (kl l)) {q : ℕ} (Q : TaylorWilesData F E q)
    (cU : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → OE E) (A : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 A.R) (dm : ∀ i, TameTaylorWilesSystems.Fv (Q.w i) → A.R) : Prop where
  lift : IsLift E (Gal F) ρb (maximalIdeal A.R) ρ
  det : ∀ g ∈ Gal F, algebraMap _ A.R (PolarisedDeformation.integralCyclotomicChar E g) * (ρ g).val.det = 1
  unr : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → (∀ i, ¬ Same F (Q.P i) P) → Unram F P ρ
  fl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → LocalGlobalTorsion.Cov (loc F P) ρb (TameTaylorWilesSystems.Box 2 1 F P) A ρ
  ih : ∀ P ∈ U, ∀ w, TameTaylorWilesSystems.Ov w P → LocalGlobalTorsion.Ihc F P ρ (fun g => algebraMap _ _ (cU w (TameTaylorWilesSystems.rc w P g)))
    fun g => algebraMap _ _ (cU w (TameTaylorWilesSystems.rc w P g)⁻¹)
  tw : ∀ i φ, IsFrob F (Q.P i) φ → LocalGlobalTorsion.TaylorWilesSplitCondition F (Q.P i) φ⁻¹ (Q.α i) (Q.β i) A ρ
    (fun g => dm i (TameTaylorWilesSystems.rc (Q.w i) (Q.P i) g)) fun g => dm i (TameTaylorWilesSystems.rc (Q.w i) (Q.P i) g)⁻¹

def PGLTwoSystemExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Type) [CommRing S] (D : Finset (AdelicSymplecticBasics.Pl F)) c I ϖ,
  Tm D c ϖ → Nonempty (PGL2IwahoriSystem S D c I ϖ)
def A1f : Prop := ∀ (l : ℕ) (F : Fld) [NumberField F] (S : Type) [CommRing S] (D : Finset (TameTaylorWilesSystems.Pl F)) c I ϖ
  (Y : PGL2IwahoriSystem S D c I ϖ) (N : Type) [AddCommGroup N] [Module S N] (j : ℕ), l.Prime → ModularityOverCMFields.IsAdmissibleCMField F → PolarisedDeformation.Lrg 5 l F → Finite N →
  (∃ r, ∀ x : N, l ^ r • x = 0) → Finite (Y.H N j) ∧ (3 * Module.finrank ℚ (PolarisedDeformation.kp F) < j → Subsingleton (Y.H N j))
def A1b : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) [NumberField F] (D : Finset (TameTaylorWilesSystems.Pl F)) I ϖ
  (Y : PGL2IwahoriSystem (OE E) D 1 I ϖ) (Y' : PGL2IwahoriSystem ℂ D 1 I ϖ) (φ : OE E →+* ℂ) (j : ℕ), FiniteDimensional ℚ_[l] E → ModularityOverCMFields.IsAdmissibleCMField F →
  PolarisedDeformation.Lrg 5 l F → Function.Injective φ → Module.Finite (OE E) (RestrictScalars (OE E) (MvPolynomial I (OE E)) (Y.H (OE E) j)) ∧
  ∀ u : I → ℂ, Y'.Eig u j ↔ ∀ f : MvPolynomial I (OE E), (∀ x : Y.H (OE E) j, f • x = 0) → eval₂ φ u f = 0
def A1l : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) [NumberField F] (D : Finset (TameTaylorWilesSystems.Pl F)) (I : Set (TameTaylorWilesSystems.Pl F)) ϖ (v : I)
  (Y₀ : PGL2IwahoriSystem (OE E) D 1 I ϖ) (Y₁ : PGL2IwahoriSystem (OE E) (insert v.1 D) 1 I ϖ) (a₀ a₁ : I → OE E) (β : OE E) (𝔟 : Ideal (OE E)) (j : ℕ),
  FiniteDimensional ℚ_[l] E → ModularityOverCMFields.IsAdmissibleCMField F → PolarisedDeformation.Lrg 5 l F → (∀ w, TameTaylorWilesSystems.Unif (ϖ w)) → v.1 ∉ D → Finite (OE E ⧸ 𝔟) →
  (Ideal.absNorm v.1.asIdeal : OE E) - 1 ∈ 𝔟 → (∀ w ≠ v, a₀ w = a₁ w) → rs E (a₁ v) ≠ rs E β →
  rs E (a₁ v * β) = 1 → rs E (a₀ v) = rs E (a₁ v + β) →
  ∃ e : PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a₁) (Y₁.H (OE E ⧸ 𝔟) j) ≃+ PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a₀) (Y₀.H (OE E ⧸ 𝔟) j),
    ∀ f ∈ supported (OE E) ({v}ᶜ : Set I), ∀ x, e (f • x) = f • e x
def Hke {F : Fld} [NumberField F] (D : Finset (TameTaylorWilesSystems.Pl F)) {I : Set (TameTaylorWilesSystems.Pl F)} (π : AutomorphicRepresentationsGL.Cusp F (Fin 2)) (u : I → ℂ) : Prop :=
  ∀ (w : I) P (h : TameTaylorWilesSystems.Ov w.1 P), if w.1 ∈ D then ModularityOverCMFields.UEig π P h.1 (u w) else (TotallyRealModularity.hp2 π P h.1).coeff 1 = -u w
def IsTemperedAtSomePlace {F : Fld} [NumberField F] (D : Finset (TameTaylorWilesSystems.Pl F)) {I : Set (TameTaylorWilesSystems.Pl F)} (u : I → ℂ) : Prop :=
  ∃ w : I, w.1 ∉ D ∧ ∃ t : ℝ, u w = t ∧ t ^ 2 ≤ 4 * Ideal.absNorm w.1.asIdeal
def A2i : Prop := ∀ (F : Fld) [NumberField F] (U : Set (Ideal Zb)) (D : Finset (TameTaylorWilesSystems.Pl F)) I ϖ (Y : PGL2IwahoriSystem ℂ D 1 I ϖ)
  (π : AutomorphicRepresentationsGL.Cusp F (Fin 2)) (u : I → ℂ), ModularityOverCMFields.IsAdmissibleCMField F → (∀ P ∈ U, P.IsMaximal) → (∀ P ∈ U, ∀ g ∈ Gal F, g • P ∈ U) → IsPlacesUnder U D →
  (∀ w, TameTaylorWilesSystems.Unif (ϖ w)) → ModularityOverCMFields.Lev U π → Hke D π u → ∃ j, Y.Eig u j
def A2o : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (B : Finset ℕ) (U : Set (Ideal Zb))
  (D : Finset (TameTaylorWilesSystems.Pl F)) ϖ (Y : PGL2IwahoriSystem ℂ D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ) (ρb : Rep 2 (kl l)) (u : HeckePolynomialComparisonPlaces l F B U → Ol l) (j : ℕ),
  ModularityOverCMFields.IsAdmissibleCMField F → ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U → IsPlacesUnder U D → (∀ w, TameTaylorWilesSystems.Unif (ϖ w)) → IsHom (Gal F) ρb → LocalLiftingRing.Sm (Gal F) ρb →
  Irr (Gal F ⊓ Gal (cyc l)) ρb → (∀ g ∈ Gal F, ModularityOverCMFields.eb l g * (ρb g).val.det = 1) →
  (∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → residue _ (u w) = (ρb φ⁻¹).val.trace) →
  IsTemperedAtSomePlace D (fun w => ι (u w)) → Y.Eig (fun w => ι (u w)) j →
  (Module.finrank ℚ (PolarisedDeformation.kp F) ≤ j ∧ j ≤ 2 * Module.finrank ℚ (PolarisedDeformation.kp F)) ∧
    ∃ π, ModularityOverCMFields.Lev U π ∧ Hke D π fun w => ι (u w)
def LocalGlobalTorsionTheorem : Prop := ∃ C₀ : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (B : Finset ℕ) (U : Set (Ideal Zb))
  (D : Finset (TameTaylorWilesSystems.Pl F)) (R : Rep 2 (Ol l)), ModularityOverCMFields.IsAdmissibleCMField F → PolarisedDeformation.Lrg C₀ l F → ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U → IsPlacesUnder U D → ModularityOverCMFields.IsLiftingTarget F U R →
  ∃ (δ : ℕ) (E₀ : Cf l), FiniteDimensional ℚ_[l] E₀ ∧ ∀ (E : Cf l) (q N m : ℕ) (Q : TaylorWilesData F E q) cU c ϖ
    (a : HeckePolynomialComparisonPlaces l F B U → OE E) (Y : PGL2IwahoriSystem (PolarisedDeformation.DiamondGroupRing E q N) (Q.lev D) c (HeckePolynomialComparisonPlaces l F B U) ϖ), E₀ ≤ E → FiniteDimensional ℚ_[l] E →
    Over E (Gal F) (red R) → Q.Ok (HeckePolynomialComparisonPlaces l F B U) (red R) N → Tm (Q.lev D) c ϖ → Q.Ch N D _ (red R) cU c a →
    (∃ j, PrimaryPart (residualSystemMaximalIdeal (PolarisedDeformation.aug E q N).toRingHom a) (Y.H (PolarisedDeformation.DiamondGroupRing E q N ⧸ maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E q N) ^ m) j) ≠ ⊥) →
    ∃ (A : CompleteNoetherianLocalAlgebra E) (ev : MvPolynomial (Q.off (HeckePolynomialComparisonPlaces l F B U)) (PolarisedDeformation.DiamondGroupRing E q N) →ₐ[OE E] A.R) (ρ : Rep 2 A.R), Finite A.R ∧
      IsLiftOfLevelType F U (red R) Q cU A ρ (fun i y => ev (C (c (Q.w i) y))) ∧
      (∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → ev (X w) = (ρ φ⁻¹).val.trace) ∧
      ∀ j, ∀ f ∈ RingHom.ker ev ^ δ,
        ∀ x ∈ PrimaryPart (residualSystemMaximalIdeal (PolarisedDeformation.aug E q N).toRingHom a) (Y.H (PolarisedDeformation.DiamondGroupRing E q N ⧸ maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E q N) ^ m) j),
          rename (Set.inclusion fun _ h => h.1) f • x = 0
def LocalGlobalModUniformizer : Prop := ∃ C₀ : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (B : Finset ℕ) (U : Set (Ideal Zb))
  (D : Finset (TameTaylorWilesSystems.Pl F)) (R : Rep 2 (Ol l)), ModularityOverCMFields.IsAdmissibleCMField F → PolarisedDeformation.Lrg C₀ l F → ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U → IsPlacesUnder U D → ModularityOverCMFields.Tg₀ F U R →
  ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧ ∀ (E : Cf l) (v : TameTaylorWilesSystems.Pl F) ϖ (a : (insert v (HeckePolynomialComparisonPlaces l F B U) : Set _) → OE E)
    (Y : PGL2IwahoriSystem (OE E) D 1 (insert v (HeckePolynomialComparisonPlaces l F B U)) ϖ) (j : ℕ), E₀ ≤ E → FiniteDimensional ℚ_[l] E →
    Over E (Gal F) (red R) → v ∈ D → (∀ w, TameTaylorWilesSystems.Unif (ϖ w)) → (∀ w, w.1 ≠ v → Trc (red R) w.1 (a w)) →
    PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a) (Y.H (OE E ⧸ maximalIdealExtension₂ E (OE E)) j) ≠ ⊥ →
    ∀ P φ, TameTaylorWilesSystems.Ov v P → IsFrob F P φ → (red R φ⁻¹).val.charpoly.IsRoot (rs E (a ⟨v, Set.mem_insert _ _⟩))
end DerivedPatching
end
end
section

noncomputable section
namespace DerivedPatching.PrimaryPartComplex
variable {T : Type} [CommRing T] {𝔪 : Ideal T} {M : Type} [AddCommGroup M] [Module T M]

theorem mem_Prm {x : M} : x ∈ PrimaryPart 𝔪 M ↔ ∀ f ∈ 𝔪, ∃ n : ℕ, f ^ n • x = 0 := by
  have hd : ∀ f : T, Directed (· ≤ ·) fun n : ℕ => Submodule.torsionBy T M (f ^ n) := fun f =>
    Monotone.directed_le fun a b h y hy => by
      rw [Submodule.mem_torsionBy_iff] at hy ⊢
      rw [← Nat.sub_add_cancel h, pow_add, mul_smul, hy, smul_zero]
  simp only [PrimaryPart, Submodule.mem_iInf, Submodule.mem_iSup_of_directed _ (hd _), Submodule.mem_torsionBy_iff]

theorem Prm_inv [𝔪.IsMaximal] {x : M} (hx : x ∈ PrimaryPart 𝔪 M) {t : T} (ht : t ∉ 𝔪) : ∃ r : T, (r * t) • x = x := by
  obtain ⟨y, m, hm, e⟩ := Ideal.IsMaximal.exists_inv (I := 𝔪) inferInstance ht
  obtain ⟨n, hn⟩ := mem_Prm.1 hx m hm
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (1 : T) m n
  refine ⟨y * c, ?_⟩
  have h1 : 1 - m = y * t := by rw [← e]; ring
  have h2 : y * c * t = 1 - m ^ n := by rw [one_pow] at hc; rw [hc, h1]; ring
  rw [h2, sub_smul, hn, one_smul, sub_zero]

theorem Prm_ex [𝔪.IsMaximal] [Finite M] : ∃ s ∉ 𝔪, ∀ x : M, s • x ∈ PrimaryPart 𝔪 M := by
  let f : ℕ →o (Submodule T M)ᵒᵈ := ⟨fun n => OrderDual.toDual (𝔪 ^ n • ⊤), fun a b h =>
    Submodule.smul_mono_left (Ideal.pow_le_pow_right h)⟩
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes f
  have h1 : (𝔪 ^ n • ⊤ : Submodule T M) = 𝔪 ^ (n + 1) • ⊤ := hn (n + 1) (Nat.le_succ n)
  have hfg : (𝔪 ^ n • ⊤ : Submodule T M).FG := IsNoetherian.noetherian _
  obtain ⟨s, hs, hk⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul 𝔪 _ hfg (by
    rw [← Submodule.mul_smul, ← pow_succ']; exact h1.le)
  refine ⟨s, fun h => ?_, fun x => mem_Prm.2 fun g hg => ⟨n, ?_⟩⟩
  · exact (Ideal.ne_top_iff_one 𝔪).1 (Ideal.IsPrime.ne_top inferInstance) (by simpa using 𝔪.sub_mem h hs)
  · rw [smul_comm]
    exact hk _ (Submodule.smul_mem_smul (Ideal.pow_mem_pow hg n) trivial)

theorem Prm_bij [𝔪.IsMaximal] [Finite M] : Function.Bijective
    (fun x : PrimaryPart 𝔪 M => LocalizedModule.mk (x : M) (1 : 𝔪.primeCompl)) := by
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.1 h
    have hz : (x - y) ∈ PrimaryPart 𝔪 M := Submodule.sub_mem _ hx hy
    obtain ⟨r, hr⟩ := Prm_inv hz u.2
    refine Subtype.ext (sub_eq_zero.1 ?_)
    rw [← hr, mul_smul]
    have : (u : T) • (x - y) = 0 := by
      simpa [smul_sub, sub_eq_zero, Submonoid.smul_def] using hu
    rw [this, smul_zero]
  · intro z
    induction z using LocalizedModule.induction_on with
    | h x t =>
      obtain ⟨s, hs, hP⟩ := Prm_ex (𝔪 := 𝔪) (M := M)
      have hst : s * t ∉ 𝔪 := fun h => ((Ideal.IsPrime.mem_or_mem inferInstance h).elim hs t.2)
      obtain ⟨r, hr⟩ := Prm_inv (hP x) hst
      refine ⟨⟨r • s • x, Submodule.smul_mem _ _ (hP x)⟩, LocalizedModule.mk_eq.2 ⟨⟨s, hs⟩, ?_⟩⟩
      have e : s • (t : T) • r • s • x = (r * (s * t)) • s • x := by
        simp only [smul_smul]; congr 1; ring
      simpa only [Submonoid.smul_def, OneMemClass.coe_one, one_smul, hr] using e
end DerivedPatching.PrimaryPartComplex
end
end
section

noncomputable section
namespace DerivedPatching.IwahoriInclusionTrace
section jr
variable (T : Type) {M : Type} [CommRing T] [AddCommGroup M] [Module T M]
def NilpotentOnIdeal (x : M) : Ideal T := (Ideal.torsionOf T M x).radical
variable {T}
theorem mem_nilpotentOnIdeal_iff {f : T} {x : M} : f ∈ NilpotentOnIdeal T x ↔ ∃ n : ℕ, f ^ n • x = 0 := by
  simp [NilpotentOnIdeal, Ideal.radical, Ideal.mem_torsionOf_iff]
theorem mem_Jr_smul {f : T} {x : M} (c : T) (h : f ∈ NilpotentOnIdeal T x) : f ∈ NilpotentOnIdeal T (c • x) := by
  obtain ⟨n, e⟩ := mem_nilpotentOnIdeal_iff.1 h
  exact mem_nilpotentOnIdeal_iff.2 ⟨n, by rw [smul_comm, e, smul_zero]⟩
theorem mem_Jr_sub {f : T} {x y : M} (h : f ∈ NilpotentOnIdeal T x) (h' : f ∈ NilpotentOnIdeal T y) : f ∈ NilpotentOnIdeal T (x - y) := by
  obtain ⟨n, e⟩ := mem_nilpotentOnIdeal_iff.1 h
  obtain ⟨m, e'⟩ := mem_nilpotentOnIdeal_iff.1 h'
  refine mem_nilpotentOnIdeal_iff.2 ⟨n + m, ?_⟩
  rw [smul_sub, show f ^ (n + m) • x = 0 by rw [add_comm, pow_add, mul_smul, e, smul_zero],
    show f ^ (n + m) • y = 0 by rw [pow_add, mul_smul, e', smul_zero], sub_zero]
theorem mem_Jr_neg {f : T} {x : M} (h : f ∈ NilpotentOnIdeal T x) : f ∈ NilpotentOnIdeal T (-x) := by
  obtain ⟨n, e⟩ := mem_nilpotentOnIdeal_iff.1 h
  exact mem_nilpotentOnIdeal_iff.2 ⟨n, by rw [smul_neg, e, neg_zero]⟩
def InGeneralisedEigenpart (G : Set T) (u γ : T) (x : M) : Prop := Ideal.span G ≤ NilpotentOnIdeal T x ∧ u - γ ∈ NilpotentOnIdeal T x
theorem mem_Prm_W {G : Set T} {u γ : T} {x : M} :
    x ∈ PrimaryPart (Ideal.span G ⊔ Ideal.span {u - γ}) M ↔ InGeneralisedEigenpart G u γ x := by
  have e : x ∈ PrimaryPart (Ideal.span G ⊔ Ideal.span {u - γ}) M ↔ Ideal.span G ⊔ Ideal.span {u - γ} ≤ NilpotentOnIdeal T x :=
    PrimaryPartComplex.mem_Prm.trans ⟨fun h f hf => mem_nilpotentOnIdeal_iff.2 (h f hf), fun h f hf => mem_nilpotentOnIdeal_iff.1 (h hf)⟩
  rw [e, sup_le_iff, Ideal.span_singleton_le_iff_mem]; rfl
theorem Wp_smul {G : Set T} {u γ : T} {x : M} (c : T) (h : InGeneralisedEigenpart G u γ x) : InGeneralisedEigenpart G u γ (c • x) :=
  ⟨fun _ hf => mem_Jr_smul c (h.1 hf), mem_Jr_smul c h.2⟩
theorem Wp_sub {G : Set T} {u γ : T} {x y : M} (h : InGeneralisedEigenpart G u γ x) (h' : InGeneralisedEigenpart G u γ y) : InGeneralisedEigenpart G u γ (x - y) :=
  ⟨fun _ hf => mem_Jr_sub (h.1 hf) (h'.1 hf), mem_Jr_sub h.2 h'.2⟩
end jr

variable {T H₀ H₁ : Type} [CommRing T] [AddCommGroup H₀] [Module T H₀] [AddCommGroup H₁] [Module T H₁]
structure Dat (Tp : Subring T) (G : Set T) (u u' α β τ d : T) (i : H₀ →+ H₁) (t : H₁ →+ H₀) : Prop where
  hG : G ⊆ Tp
  hα : α ∈ Tp
  hβ : β ∈ Tp
  hτ : τ ∈ Tp
  li : ∀ f ∈ Tp, ∀ y, i (f • y) = f • i y
  lt : ∀ f ∈ Tp, ∀ x, t (f • x) = f • t x
  ti : ∀ y, t (i y) = y + y
  two : ∀ y : H₀, y + y = 0 → y = 0
  inv : ∀ x : H₁, (u * u') • x = x
  su : ∀ x, i (t (u • x)) - u • x = u' • (i (t x) - x)
  iu : ∀ y, i (u • y) = (u + u') • i y
  ab : α * β - 1 ∈ Ideal.span G
  sm : α + β - τ ∈ Ideal.span G
  dif : d * (α - β) = 1
def sO (i : H₀ →+ H₁) (t : H₁ →+ H₀) : H₁ →+ H₁ := i.comp t - AddMonoidHom.id _
theorem incl_trace_sub_id_apply (i : H₀ →+ H₁) (t : H₁ →+ H₀) (x : H₁) : sO i t x = i (t x) - x := rfl
variable {Tp : Subring T} {G : Set T} {u u' α β τ d : T} {i : H₀ →+ H₁} {t : H₁ →+ H₀}
  (h : Dat Tp G u u' α β τ d i t)
include h
theorem incl_trace_sub_id_smul_of_mem {f : T} (hf : f ∈ Tp) (x : H₁) : sO i t (f • x) = f • sO i t x := by
  rw [incl_trace_sub_id_apply, incl_trace_sub_id_apply, h.lt f hf, h.li f hf, smul_sub]
theorem incl_trace_sub_id_incl (y : H₀) : sO i t (i y) = i y := by
  rw [incl_trace_sub_id_apply, h.ti, map_add]; abel
theorem t_s (x : H₁) : t (sO i t x) = t x := by
  rw [incl_trace_sub_id_apply, map_sub, h.ti]; abel
theorem incl_trace_sub_id_smul_swap (x : H₁) : sO i t (u • x) = u' • sO i t x := h.su x
theorem incl_trace_sub_id_smul_swap_symm (x : H₁) : sO i t (u' • x) = u • sO i t x := by
  have e := incl_trace_sub_id_smul_swap h (u' • x)
  rw [← mul_smul, h.inv] at e
  rw [e, ← mul_smul, h.inv]
theorem t_u (x : H₁) : u • t x = t ((u + u') • x) := by
  have e1 : i (t x) = x + sO i t x := by rw [incl_trace_sub_id_apply]; abel
  have e2 : (u + u') • sO i t x = sO i t ((u + u') • x) := by
    rw [add_smul, add_smul, map_add, incl_trace_sub_id_smul_swap h, incl_trace_sub_id_smul_swap_symm h]; abel
  have e := congrArg t (h.iu (t x))
  rw [h.ti, e1, smul_add, map_add, e2, t_s h] at e
  refine sub_eq_zero.1 (h.two _ ?_)
  have : ∀ a b : H₀, a + a = b + b → (a - b) + (a - b) = 0 := fun a b e => by
    rw [sub_add_sub_comm, e, sub_self]
  exact this _ _ e
theorem inv_J (x : H₁) : u * u' - 1 ∈ NilpotentOnIdeal T x :=
  mem_nilpotentOnIdeal_iff.2 ⟨1, by rw [pow_one, sub_smul, h.inv, one_smul, sub_self]⟩
theorem sub_pow_smul_trace (n : ℕ) (x : H₁) : (u - τ) ^ n • t x = t ((u + u' - τ) ^ n • x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_smul, pow_succ, mul_smul, sub_smul, t_u h, ← h.lt τ h.hτ, ← map_sub, ← sub_smul, ih]
theorem incl_sub_pow_smul (n : ℕ) (y : H₀) : i ((u - τ) ^ n • y) = (u + u' - τ) ^ n • i y := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_smul, pow_succ, mul_smul, ih, sub_smul, map_sub, h.iu, h.li τ h.hτ, ← sub_smul]
theorem s_pow {γ : T} (hγ : γ ∈ Tp) (n : ℕ) (x : H₁) :
    sO i t ((u - γ) ^ n • x) = (u' - γ) ^ n • sO i t x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, sub_smul _ _ ((u - γ) ^ n • x), map_sub, incl_trace_sub_id_smul_swap h, incl_trace_sub_id_smul_of_mem h hγ, ← sub_smul, ih,
      pow_succ', mul_smul]
theorem s_W {γ γ' : T} (hγ : γ ∈ Tp) (hc : γ * γ' - 1 ∈ Ideal.span G) {x : H₁} (hx : InGeneralisedEigenpart G u γ x) :
    InGeneralisedEigenpart G u γ' (sO i t x) := by
  have hG : Ideal.span G ≤ NilpotentOnIdeal T (sO i t x) := Ideal.span_le.2 fun f hf => by
    obtain ⟨n, e⟩ := mem_nilpotentOnIdeal_iff.1 (hx.1 (Ideal.subset_span hf))
    exact mem_nilpotentOnIdeal_iff.2 ⟨n, by rw [← incl_trace_sub_id_smul_of_mem h (Subring.pow_mem _ (h.hG hf) n), e, map_zero]⟩
  refine ⟨hG, ?_⟩
  obtain ⟨n, e⟩ := mem_nilpotentOnIdeal_iff.1 hx.2
  have h1 : u' - γ ∈ NilpotentOnIdeal T (sO i t x) := mem_nilpotentOnIdeal_iff.2 ⟨n, by rw [← s_pow h hγ, e, map_zero]⟩
  have e2 : u - γ' = (-(u * γ')) * (u' - γ) + γ' * (u * u' - 1) - u * (γ * γ' - 1) := by ring
  rw [e2]
  exact sub_mem (add_mem (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ (inv_J h _)))
    (Ideal.mul_mem_left _ _ (hG hc))
theorem W_zero {x : H₁} (h1 : InGeneralisedEigenpart G u α x) (h2 : InGeneralisedEigenpart G u β x) : x = 0 := by
  have : (1 : T) ∈ NilpotentOnIdeal T x := by
    rw [← h.dif, show α - β = (u - β) - (u - α) by ring]
    exact Ideal.mul_mem_left _ _ (sub_mem h2.2 h1.2)
  simpa using mem_nilpotentOnIdeal_iff.1 this
theorem tr_W {x : H₁} (hx : InGeneralisedEigenpart G u α x) : InGeneralisedEigenpart G u τ (t x) := by
  refine ⟨Ideal.span_le.2 fun f hf => ?_, ?_⟩
  · obtain ⟨n, e⟩ := mem_nilpotentOnIdeal_iff.1 (hx.1 (Ideal.subset_span hf))
    exact mem_nilpotentOnIdeal_iff.2 ⟨n, by rw [← h.lt _ (Subring.pow_mem _ (h.hG hf) n), e, map_zero]⟩
  · have e : u + u' - τ = (1 - β * u') * (u - α) + β * (u * u' - 1) - u' * (α * β - 1) + (α + β - τ) := by ring
    have : u + u' - τ ∈ NilpotentOnIdeal T x := by
      rw [e]
      exact add_mem (sub_mem (add_mem (Ideal.mul_mem_left _ _ hx.2) (Ideal.mul_mem_left _ _ (inv_J h _)))
        (Ideal.mul_mem_left _ _ (hx.1 h.ab))) (hx.1 h.sm)
    obtain ⟨n, e⟩ := mem_nilpotentOnIdeal_iff.1 this
    exact mem_nilpotentOnIdeal_iff.2 ⟨n, by rw [sub_pow_smul_trace h, e, map_zero]⟩
theorem tr_inj {x : H₁} (hx : InGeneralisedEigenpart G u α x) (h0 : t x = 0) : x = 0 := by
  have e : sO i t x = -x := by rw [incl_trace_sub_id_apply, h0, map_zero, zero_sub]
  have h2 := s_W h h.hα h.ab hx
  rw [e] at h2
  have h3 : InGeneralisedEigenpart G u β x := ⟨fun _ hf => by simpa using mem_Jr_neg (h2.1 hf), by simpa using mem_Jr_neg h2.2⟩
  exact W_zero h hx h3
theorem i_inj {y y' : H₀} (e : i y = i y') : y = y' := by
  have := congrArg t e
  rw [h.ti, h.ti] at this
  refine sub_eq_zero.1 (h.two _ ?_)
  rw [sub_add_sub_comm, this, sub_self]
theorem tr_surj {y : H₀} (hy : InGeneralisedEigenpart G u τ y) : ∃ x, InGeneralisedEigenpart G u α x ∧ t x = y := by
  have hG : Ideal.span G ≤ NilpotentOnIdeal T (i y) := Ideal.span_le.2 fun f hf => by
    obtain ⟨n, e⟩ := mem_nilpotentOnIdeal_iff.1 (hy.1 (Ideal.subset_span hf))
    exact mem_nilpotentOnIdeal_iff.2 ⟨n, by rw [← h.li _ (Subring.pow_mem _ (h.hG hf) n), e, map_zero]⟩
  have hθ : u + u' - τ ∈ NilpotentOnIdeal T (i y) := by
    obtain ⟨n, e⟩ := mem_nilpotentOnIdeal_iff.1 hy.2
    exact mem_nilpotentOnIdeal_iff.2 ⟨n, by rw [← incl_sub_pow_smul h, e, map_zero]⟩
  have hc : (u - α) * (u - β) ∈ NilpotentOnIdeal T (i y) := by
    have e : (u - α) * (u - β) = u * (u + u' - τ) - (u * u' - 1) - u * (α + β - τ) + (α * β - 1) := by ring
    rw [e]
    exact add_mem (sub_mem (sub_mem (Ideal.mul_mem_left _ _ hθ) (inv_J h _))
      (Ideal.mul_mem_left _ _ (hG h.sm))) (hG h.ab)
  obtain ⟨n, e⟩ := mem_nilpotentOnIdeal_iff.1 hc
  have cp : IsCoprime (u - α) (u - β) := ⟨-d, d, by linear_combination h.dif⟩
  obtain ⟨a, b, hab⟩ := cp.pow (m := n) (n := n)
  set x := (b * (u - β) ^ n) • i y with hxd
  set x' := (a * (u - α) ^ n) • i y with hxd'
  have hs : x + x' = i y := by
    rw [hxd, hxd', ← add_smul, add_comm, hab, one_smul]
  have hW : ∀ c : T, Ideal.span G ≤ NilpotentOnIdeal T (c • i y) := fun c _ hf => mem_Jr_smul c (hG hf)
  have w1 : InGeneralisedEigenpart G u α x := ⟨hW _, mem_nilpotentOnIdeal_iff.2 ⟨n, by
    rw [hxd, smul_smul, show (u - α) ^ n * (b * (u - β) ^ n) = b * ((u - α) * (u - β)) ^ n by rw [mul_pow]; ring,
      mul_smul, e, smul_zero]⟩⟩
  have w2 : InGeneralisedEigenpart G u β x' := ⟨hW _, mem_nilpotentOnIdeal_iff.2 ⟨n, by
    rw [hxd', smul_smul, show (u - β) ^ n * (a * (u - α) ^ n) = a * ((u - α) * (u - β)) ^ n by rw [mul_pow]; ring,
      mul_smul, e, smul_zero]⟩⟩
  have hss : sO i t x + sO i t x' = x + x' := by rw [← map_add, hs, incl_trace_sub_id_incl h]
  have w3 : InGeneralisedEigenpart G u α (x - sO i t x') :=
    Wp_sub w1 (s_W h h.hβ (by rw [mul_comm]; exact h.ab) w2)
  have e5 : x - sO i t x' = sO i t x - x' := sub_eq_sub_iff_add_eq_add.2 hss.symm
  have w4 : InGeneralisedEigenpart G u β (x - sO i t x') := by
    rw [e5]
    exact Wp_sub (s_W h h.hα h.ab w1) w2
  have hz := W_zero h w3 w4
  refine ⟨x, w1, i_inj h ?_⟩
  have e6 : sO i t x = x' := by rw [e5] at hz; exact sub_eq_zero.1 hz
  rw [← hs, ← e6, incl_trace_sub_id_apply]; abel
theorem exists_primary_addEquiv_span_sup : ∃ e : PrimaryPart (Ideal.span G ⊔ Ideal.span {u - α}) H₁ ≃+ PrimaryPart (Ideal.span G ⊔ Ideal.span {u - τ}) H₀,
    ∀ f ∈ Tp, ∀ x, e (f • x) = f • e x := by
  let g : PrimaryPart (Ideal.span G ⊔ Ideal.span {u - α}) H₁ →+ PrimaryPart (Ideal.span G ⊔ Ideal.span {u - τ}) H₀ :=
    { toFun := fun x => ⟨t x.1, mem_Prm_W.2 (tr_W h (mem_Prm_W.1 x.2))⟩
      map_zero' := Subtype.ext (map_zero t)
      map_add' := fun x y => Subtype.ext (map_add t _ _) }
  refine ⟨AddEquiv.ofBijective g ⟨(injective_iff_map_eq_zero g).2 fun x hx => ?_, fun y => ?_⟩,
    fun f hf x => Subtype.ext (h.lt f hf _)⟩
  · exact Subtype.ext (tr_inj h (mem_Prm_W.1 x.2) (congrArg Subtype.val hx))
  · obtain ⟨x, hx, e⟩ := tr_surj h (mem_Prm_W.1 y.2)
    exact ⟨⟨x, mem_Prm_W.2 hx⟩, Subtype.ext e⟩
omit h
theorem dat_of [Finite H₁] (hG : G ⊆ Tp) (hα : α ∈ Tp) (hβ : β ∈ Tp) (hτ : τ ∈ Tp)
    (li : ∀ f ∈ Tp, ∀ y, i (f • y) = f • i y) (lt : ∀ f ∈ Tp, ∀ x, t (f • x) = f • t x)
    (ti : ∀ y, t (i y) = y + y) (two : ∀ y : H₀, y + y = 0 → y = 0)
    (hA : ∀ x, u • sO i t (u • sO i t x) = x) (hiu : ∀ y, i (u • y) = u • i y + sO i t (u • i y))
    (ab : α * β - 1 ∈ Ideal.span G) (sm : α + β - τ ∈ Ideal.span G) (dif : d * (α - β) = 1) :
    ∃ u', Dat Tp G u u' α β τ d i t := by
  have s2 : ∀ x, sO i t (sO i t x) = x := fun x => by
    simp only [incl_trace_sub_id_apply, map_sub, ti, map_add]; abel
  have si : ∀ y, sO i t (i y) = i y := fun y => by
    rw [incl_trace_sub_id_apply, ti, map_add]; abel
  have hsurj : Function.Surjective (fun x : H₁ => u • x) := fun x => ⟨_, hA x⟩
  have hinj := Finite.injective_iff_surjective.2 hsurj
  let e : Equiv.Perm H₁ := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  obtain ⟨n, hn, hen⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite e)
  have hp : ∀ (k : ℕ) (x : H₁), (e ^ k) x = u ^ k • x := fun k x => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', mul_smul]; rfl
  have uu : ∀ x : H₁, (u * u ^ (n - 1)) • x = x := fun x => by
    rw [← pow_succ', Nat.sub_add_cancel hn, ← hp, hen]; rfl
  have V : ∀ x, sO i t (u • sO i t x) = u ^ (n - 1) • x := fun x =>
    hinj (by show u • _ = u • _; rw [hA, ← mul_smul, uu])
  refine ⟨u ^ (n - 1), hG, hα, hβ, hτ, li, lt, ti, two, uu, fun x => ?_, fun y => ?_, ab, sm, dif⟩
  · have := V (sO i t x)
    rwa [s2] at this
  · rw [hiu, add_smul, ← V, si]
end DerivedPatching.IwahoriInclusionTrace
end
end
section

noncomputable section
namespace DerivedPatching.IwahoriInclusionTrace
section cx
variable {T : Type} [CommRing T] {C C' : Cx T}
def cocycleImageClass (p : ∀ j, C.X j →+ C'.X j) (hd : ∀ j v, p (j + 1) (C.d j v) = C'.d j (p j v)) (j : ℕ) :
    C.Z ⊥ j →+ C'.H ⊥ j where
  toFun z := Submodule.Quotient.mk ⟨p j z.1, (PrimaryPartComplex.mem_Z_bot _ _ _).2 (by
    rw [← hd, (PrimaryPartComplex.mem_Z_bot _ _ _).1 z.2, map_zero])⟩
  map_zero' := (congrArg Submodule.Quotient.mk (Subtype.ext (map_zero _))).trans (Submodule.Quotient.mk_zero _)
  map_add' x y := (congrArg Submodule.Quotient.mk (Subtype.ext (map_add _ _ _))).trans (Submodule.Quotient.mk_add _)
def ComplexCohomologyMap (p : ∀ j, C.X j →+ C'.X j) (hd : ∀ j v, p (j + 1) (C.d j v) = C'.d j (p j v)) (j : ℕ) :
    C.H ⊥ j →+ C'.H ⊥ j :=
  QuotientAddGroup.lift ((C.B j ⊔ ⊥ • ⊤).submoduleOf (C.Z ⊥ j)).toAddSubgroup (cocycleImageClass p hd j) fun z hz =>
    (PrimaryPartComplex.mk_eq_zero_bot C' j _).2 (PrimaryPartComplex.p_B hd ((PrimaryPartComplex.mk_eq_zero_bot C j z).1
      ((Submodule.Quotient.mk_eq_zero _).2 hz)))
end cx
section rep
variable {T Γ : Type} [CommRing T] [Group Γ]
abbrev InhomogeneousCochainComplex₂ (R : Rep T Γ) : Cx T := PrimaryPartComplex.complexOfCochainComplex (groupCohomology.inhomogeneousCochains R)
variable {R R' : Rep T Γ}
def cochainPostcomp₂ (φ : R.V →+ R'.V) (j : ℕ) : (InhomogeneousCochainComplex₂ R).X j →+ (InhomogeneousCochainComplex₂ R').X j where
  toFun v := fun c => φ (v c)
  map_zero' := funext fun _ => map_zero φ
  map_add' v v' := funext fun c => map_add φ (v c) (v' c)
theorem pC_comm_differential {φ : R.V →+ R'.V} (hφ : ∀ g x, φ (R.ρ g x) = R'.ρ g (φ x)) (j : ℕ) (v : (InhomogeneousCochainComplex₂ R).X j) :
    cochainPostcomp₂ φ (j + 1) ((InhomogeneousCochainComplex₂ R).d j v) = (InhomogeneousCochainComplex₂ R').d j (cochainPostcomp₂ φ j v) := by
  funext g
  refine (congrArg φ (PrimaryPartComplex.dX R j v g)).trans (Eq.trans ?_ (PrimaryPartComplex.dX R' j (cochainPostcomp₂ φ j v) g).symm)
  rw [map_add, map_sum, hφ]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
  rcases neg_one_pow_eq_or T ((i : ℕ) + 1) with e | e <;> simp only [e, one_smul, neg_smul, map_neg] <;> rfl
def GroupCohomologyMap₂ (φ : R.V →+ R'.V) (hφ : ∀ g x, φ (R.ρ g x) = R'.ρ g (φ x)) (j : ℕ) : (InhomogeneousCochainComplex₂ R).H ⊥ j →+ (InhomogeneousCochainComplex₂ R').H ⊥ j :=
  ComplexCohomologyMap (cochainPostcomp₂ φ) (pC_comm_differential hφ) j
theorem lin_H {φ : R.V →+ R'.V} (hφ : ∀ g x, φ (R.ρ g x) = R'.ρ g (φ x)) {f : T}
    (h : ∀ m, φ (f • m) = f • φ m) (j : ℕ) (y : (InhomogeneousCochainComplex₂ R).H ⊥ j) : GroupCohomologyMap₂ φ hφ j (f • y) = f • GroupCohomologyMap₂ φ hφ j y := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun c => h (z.1 c)))
variable {a : R.V →+ R'.V} {b : R'.V →+ R.V} (ha : ∀ g x, a (R.ρ g x) = R'.ρ g (a x))
  (hb : ∀ g x, b (R'.ρ g x) = R.ρ g (b x))
include ha hb
theorem HC_HC_eq_add_self (h : ∀ m, b (a m) = m + m) (j : ℕ) (y : (InhomogeneousCochainComplex₂ R).H ⊥ j) : GroupCohomologyMap₂ b hb j (GroupCohomologyMap₂ a ha j y) = y + y := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun c => h (z.1 c)))
theorem smul_incl_trace_sub_id_involutive_cohomology {u : T} (h : ∀ m, u • sO a b (u • sO a b m) = m) (j : ℕ) (x : (InhomogeneousCochainComplex₂ R').H ⊥ j) :
    u • sO (GroupCohomologyMap₂ a ha j) (GroupCohomologyMap₂ b hb j) (u • sO (GroupCohomologyMap₂ a ha j) (GroupCohomologyMap₂ b hb j) x) = x := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun c => h (z.1 c)))
theorem HC_smul_eq_smul_add_sO {u : T} (h : ∀ m, a (u • m) = u • a m + sO a b (u • a m)) (j : ℕ) (y : (InhomogeneousCochainComplex₂ R).H ⊥ j) :
    GroupCohomologyMap₂ a ha j (u • y) = u • GroupCohomologyMap₂ a ha j y + sO (GroupCohomologyMap₂ a ha j) (GroupCohomologyMap₂ b hb j) (u • GroupCohomologyMap₂ a ha j y) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun c => h (z.1 c)))
end rep
end DerivedPatching.IwahoriInclusionTrace
end
end
section
open MvPolynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace PrimaryPartSmallLevel
section prm
variable {T M : Type} [CommRing T] [AddCommGroup M] [Module T M] {𝔪 : Ideal T}
theorem mem_primaryPart_iff_pow_smul_eq_zero {x : M} : x ∈ DerivedPatching.PrimaryPart 𝔪 M ↔ ∀ f ∈ 𝔪, ∃ n : ℕ, f ^ n • x = 0 := by
  simp only [DerivedPatching.PrimaryPart, Submodule.mem_iInf]
  refine forall₂_congr fun f _ => ?_
  have hm : Monotone fun n : ℕ => Submodule.torsionBy T M (f ^ n) := fun n m h x hx => by
    rw [Submodule.mem_torsionBy_iff] at hx ⊢
    rw [← Nat.sub_add_cancel h, pow_add, mul_smul, hx, smul_zero]
  rw [Submodule.mem_iSup_of_directed _ hm.directed_le]
  simp [Submodule.mem_torsionBy_iff]
theorem step [Finite M] (h𝔪 : 𝔪.IsPrime) {g : T} (hg : g ∈ 𝔪) : ∃ ε ∉ 𝔪, ∃ n : ℕ, ∀ x : M, g ^ n • ε • x = 0 := by
  obtain ⟨a, b, hab, e⟩ := Finite.exists_ne_map_eq_of_infinite fun k : ℕ => fun x : M => g ^ k • x
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm e.symm (lt_of_le_of_ne (not_lt.1 hlt) hab.symm)
  refine ⟨1 - g ^ (b - a), fun h => h𝔪.ne_top ((Ideal.eq_top_iff_one _).2 ?_), a, fun x => ?_⟩
  · have := add_mem h (Ideal.pow_mem_of_mem _ hg _ (Nat.sub_pos_of_lt hlt))
    simpa using this
  · have e' := congrFun e x
    rw [sub_smul, one_smul, smul_sub, smul_smul, ← pow_add, Nat.add_sub_cancel' hlt.le]
    exact sub_eq_zero.2 e'
theorem ex_fin [Finite M] (h𝔪 : 𝔪.IsPrime) (s : Finset (M → M)) (hs : ∀ φ ∈ s, ∃ g ∈ 𝔪, φ = fun x => g • x) :
    ∃ ε ∉ 𝔪, ∀ φ ∈ s, ∀ x : M, ∃ n : ℕ, φ^[n] (ε • x) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun h => h𝔪.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
  | insert φ₀ s _ ih =>
    obtain ⟨ε, hε, h⟩ := ih fun φ hφ => hs φ (Finset.mem_insert_of_mem hφ)
    obtain ⟨g, hg, rfl⟩ := hs φ₀ (Finset.mem_insert_self _ _)
    obtain ⟨ε₀, hε₀, n, hn⟩ := step (M := M) h𝔪 hg
    refine ⟨ε * ε₀, fun hh => (h𝔪.mem_or_mem hh).elim hε hε₀, fun φ hφ x => ?_⟩
    rcases Finset.mem_insert.1 hφ with rfl | hφ
    · refine ⟨n, ?_⟩
      rw [smul_iterate_apply, mul_comm, mul_smul]
      exact hn _
    · rw [mul_smul]
      exact h φ hφ _
theorem ex_eps [Finite M] (h𝔪 : 𝔪.IsPrime) : ∃ ε ∉ 𝔪, ∀ x : M, ε • x ∈ DerivedPatching.PrimaryPart 𝔪 M := by
  have hf : (Set.range fun g : 𝔪 => fun x : M => g.1 • x).Finite := Set.toFinite _
  obtain ⟨ε, hε, h⟩ := ex_fin (M := M) h𝔪 hf.toFinset fun φ hφ => by
    obtain ⟨g, rfl⟩ := hf.mem_toFinset.1 hφ
    exact ⟨g.1, g.2, rfl⟩
  refine ⟨ε, hε, fun x => mem_primaryPart_iff_pow_smul_eq_zero.2 fun f hf' => ?_⟩
  obtain ⟨n, hn⟩ := h (fun x : M => f • x) (hf.mem_toFinset.2 ⟨⟨f, hf'⟩, rfl⟩) x
  exact ⟨n, by rwa [smul_iterate_apply] at hn⟩
theorem ex_kill [Finite M] (h𝔪 : 𝔪.IsPrime) {t : T} (h : ∀ x ∈ DerivedPatching.PrimaryPart 𝔪 M, t • x = 0) :
    ∃ s ∉ 𝔪, ∀ x : M, (s * t) • x = 0 := by
  obtain ⟨ε, hε, he⟩ := ex_eps (M := M) h𝔪
  exact ⟨ε, hε, fun x => by rw [mul_comm, mul_smul]; exact h _ (he x)⟩
theorem eq_zero_of_mem_primary_of_smul_eq_zero (h : ∀ s ∉ 𝔪, ∃ u, u * s - 1 ∈ 𝔪) {s : T} (hs : s ∉ 𝔪) {z : M} (hz : z ∈ DerivedPatching.PrimaryPart 𝔪 M)
    (h0 : s • z = 0) : z = 0 := by
  obtain ⟨u, hu⟩ := h s hs
  obtain ⟨n, hn⟩ := mem_primaryPart_iff_pow_smul_eq_zero.1 hz _ hu
  have e1 : (u * s - 1) • z = -z := by rw [sub_smul, mul_smul, h0, smul_zero, one_smul, zero_sub]
  have e : ∀ k : ℕ, (u * s - 1) ^ k • z = (-1 : T) ^ k • z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, e1, smul_neg, ih, pow_succ, mul_smul]; simp
  rw [e] at hn
  have := congrArg (fun y => (-1 : T) ^ n • y) hn
  simpa [smul_smul, ← mul_pow] using this
theorem mem_primary_of_generators_pow_smul_eq_zero {y : M} (G : Set T) (hG : 𝔪 ≤ Ideal.span G) (h : ∀ g ∈ G, ∃ n : ℕ, g ^ n • y = 0) :
    y ∈ DerivedPatching.PrimaryPart 𝔪 M := by
  have hle : 𝔪 ≤ (Submodule.span T {y}).annihilator.radical := hG.trans (Ideal.span_le.2 fun g hg => by
    obtain ⟨n, hn⟩ := h g hg
    exact ⟨n, Submodule.mem_annihilator_span_singleton _ _ |>.2 hn⟩)
  refine mem_primaryPart_iff_pow_smul_eq_zero.2 fun f hf => ?_
  obtain ⟨n, hn⟩ := hle hf
  exact ⟨n, Submodule.mem_annihilator_span_singleton _ _ |>.1 hn⟩
end prm
section sat
variable {T : Type} [CommRing T]
def sat (𝔪 : Ideal T) (h : 𝔪.IsPrime) (A : Ideal T) : Ideal T where
  carrier := {t | ∃ s ∉ 𝔪, s * t ∈ A}
  add_mem' := by
    rintro a b ⟨s, hs, ha⟩ ⟨s', hs', hb⟩
    refine ⟨s * s', fun hh => (h.mem_or_mem hh).elim hs hs', ?_⟩
    have e : s * s' * (a + b) = s' * (s * a) + s * (s' * b) := by ring
    rw [e]; exact add_mem (A.mul_mem_left _ ha) (A.mul_mem_left _ hb)
  zero_mem' := ⟨1, fun hh => h.ne_top ((Ideal.eq_top_iff_one _).2 hh), by simp⟩
  smul_mem' := by
    rintro c a ⟨s, hs, ha⟩
    refine ⟨s, hs, ?_⟩
    have e : s * (c • a) = c * (s * a) := by rw [smul_eq_mul]; ring
    rw [e]; exact A.mul_mem_left _ ha
theorem mem_sat {𝔪 : Ideal T} {h : 𝔪.IsPrime} {A : Ideal T} {t : T} : t ∈ sat 𝔪 h A ↔ ∃ s ∉ 𝔪, s * t ∈ A := Iff.rfl
theorem sat_mul (𝔪 : Ideal T) (h : 𝔪.IsPrime) (A B : Ideal T) : sat 𝔪 h A * sat 𝔪 h B ≤ sat 𝔪 h (A * B) :=
  Ideal.mul_le.2 fun a ha b hb => by
    obtain ⟨s, hs, ha⟩ := ha
    obtain ⟨s', hs', hb⟩ := hb
    refine ⟨s * s', fun hh => (h.mem_or_mem hh).elim hs hs', ?_⟩
    have e : s * s' * (a * b) = (s * a) * (s' * b) := by ring
    rw [e]; exact Ideal.mul_mem_mul ha hb
theorem sat_pow (𝔪 : Ideal T) (h : 𝔪.IsPrime) (A : Ideal T) (n : ℕ) : sat 𝔪 h A ^ n ≤ sat 𝔪 h (A ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Ideal.one_eq_top]
    exact fun t _ => ⟨1, fun hh => h.ne_top ((Ideal.eq_top_iff_one _).2 hh), by simp⟩
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (Ideal.mul_mono_left ih).trans (sat_mul 𝔪 h _ _)
end sat
section ev
variable {R I κ : Type} [CommRing R] [Field κ]
theorem sub_eval_mem (v : I → R) (g : MvPolynomial I R) :
    g - C (eval v g) ∈ Ideal.span (Set.range fun w => (X w - C (v w) : MvPolynomial I R)) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have e : p + q - C (eval v (p + q)) = (p - C (eval v p)) + (q - C (eval v q)) := by simp; ring
    rw [e]; exact add_mem hp hq
  | mul_X p i hp =>
    have e : p * X i - C (eval v (p * X i)) = (p - C (eval v p)) * X i + C (eval v p) * (X i - C (v i)) := by
      simp; ring
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
theorem ev_eq (e : R →+* κ) (v : I → R) (g : MvPolynomial I R) :
    eval₂Hom e (fun w => e (v w)) g = e (eval v g) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, eval₂Hom_X', eval_X]
theorem ker_le (e : R →+* κ) (v : I → R) : RingHom.ker (eval₂Hom e fun w => e (v w)) ≤
    Ideal.span ({g | ∃ c, e c = 0 ∧ g = C c} ∪ Set.range fun w => (X w - C (v w) : MvPolynomial I R)) := by
  intro g hg
  have h0 : e (eval v g) = 0 := by rw [← ev_eq]; exact hg
  have e1 : g = (g - C (eval v g)) + C (eval v g) := by ring
  rw [e1]
  refine add_mem ((Ideal.span_mono Set.subset_union_right) (sub_eval_mem v g)) (Ideal.subset_span (Or.inl ⟨_, h0, rfl⟩))
theorem ker_inv [Finite R] (e : R →+* κ) (v : I → R) (s : MvPolynomial I R)
    (hs : s ∉ RingHom.ker (eval₂Hom e fun w => e (v w))) :
    ∃ u, u * s - 1 ∈ RingHom.ker (eval₂Hom e fun w => e (v w)) := by
  have h0 : e (eval v s) ≠ 0 := by
    intro h; apply hs; rw [RingHom.mem_ker, ev_eq, h]
  obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite fun k : ℕ => eval v s ^ k
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm h.symm (lt_of_le_of_ne (not_lt.1 hlt) hab.symm)
  have h1 : e (eval v s) ^ (b - a) = 1 := by
    have h2 : e (eval v s) ^ a = e (eval v s) ^ b := by simpa using congrArg e h
    rw [← Nat.add_sub_cancel' hlt.le, pow_add] at h2
    exact (mul_left_cancel₀ (pow_ne_zero _ h0) (by simpa using h2.symm))
  refine ⟨C (eval v s ^ (b - a - 1)), ?_⟩
  rw [RingHom.mem_ker, ev_eq]
  have h3 : b - a = b - a - 1 + 1 := by omega
  simp only [map_sub, map_mul, eval_C, map_pow, map_one]
  rw [← pow_succ, ← h3, h1, sub_self]
end ev
end PrimaryPartSmallLevel
end ArithmeticGroupCohomology
end
end
