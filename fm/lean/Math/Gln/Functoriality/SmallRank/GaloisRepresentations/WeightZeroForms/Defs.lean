import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.InjectiveModulesPID
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroFormsCM.Statements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.Augmentation
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField MvPolynomial PolarisedDeformation PolarisedDeformation.th1

noncomputable section
namespace DerivedPatching.Q
def LiftingTheoremBaseLevel : Prop := ∃ C₀ : ℕ, ∀ (F : Fld) [NumberField F] [IsCMField F], ∃ δ : ℕ, ∀ (l : ℕ) [Fact l.Prime] (E : Cf l)
  (B : Finset ℕ) (U : Set (Ideal Zb)) (D : Finset (TameTaylorWilesSystems.Pl F)) (ρb : Rep 2 (kl l)) ϖ (a : HeckePolynomialComparisonPlaces l F B U → OE E)
  (Y : PGL2IwahoriSystem (OE E) D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ) (m : ℕ), ModularityOverCMFields.IsAdmissibleCMField F → Lrg C₀ l F → ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U → IsPlacesUnder U D →
  FiniteDimensional ℚ_[l] E → LocalGlobalTorsion.Res F E ρb → (∀ w, TameTaylorWilesSystems.Unif (ϖ w)) → (∀ w, Trc ρb w.1 (a w)) →
  (∃ j, PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a) (Y.H (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ m) j) ≠ ⊥) →
  ∃ (A : CompleteNoetherianLocalAlgebra E) (ev : MvPolynomial (HeckePolynomialComparisonPlaces l F B U) (OE E) →ₐ[OE E] A.R) (ρ : Rep 2 A.R), Finite A.R ∧
    IsLift E (Gal F) ρb (maximalIdeal A.R) ρ ∧ (∀ g ∈ Gal F, algebraMap _ A.R (integralCyclotomicChar E g) * (ρ g).val.det = 1) ∧
    (∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → Unram F P ρ) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → LocalGlobalTorsion.Cov (loc F P) ρb (TameTaylorWilesSystems.Box 2 1 F P) A ρ) ∧
    (∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → ev (X w) = (ρ φ⁻¹).val.trace) ∧
    ∀ j, ∀ f ∈ RingHom.ker ev ^ δ, f ∈ Y.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ m) j
def PointKillsIntersection : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (R₀ : CompleteNoetherianLocalAlgebra E) (W : Type) (t : W → R₀.R) (δ j : ℕ)
  (𝔞 : ℕ → ℕ → Set (MvPolynomial W (OE E))) (u : W → Ql l) (𝔧 : ℕ → Ideal R₀.R), FiniteDimensional ℚ_[l] E →
  IsTopologicallyGeneratedBy R₀ (Set.range t) → (∀ w, u w ∈ E) → (∀ r, Finite (R₀.R ⧸ 𝔧 r) ∧ ∀ f, aeval t f ∈ 𝔧 r → f ^ δ ∈ 𝔞 j r) →
  EigensystemOccursBounded 𝔞 u j → ∃ z : Pt R₀, (∀ w, z (t w) = u w) ∧ ∀ x, (∀ r, x ∈ 𝔧 r) → z x = 0
def ResidualSetAndFieldExist : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (U : Set (Ideal Zb)) (ρb : Rep 2 (kl l)) (E₁ : Cf l),
  ModularityOverCMFields.IsAdmissibleCMField F → Lrg 11 l F → ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U → ModularityOverCMFields.Q.Rb F ρb → ModularityOverCMFields.Gen F ρb → FiniteDimensional ℚ_[l] E₁ →
  ∃ (E : Cf l) (T : Finset (Ideal Zb)), E₁ ≤ E ∧ FiniteDimensional ℚ_[l] E ∧ Over E (Gal F) ρb ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Large E F P) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out F T P ↔ P ∉ U ∧ (l : Zb) ∉ P)) ∧
    ((∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → Unram F P ρb) → Rsi F T E ρb)
def WeightZeroCrystallineGaloisRep : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (B : Finset ℕ)
  (U : Set (Ideal Zb)) (π : AutomorphicRepresentationsGL.Cusp F (Fin 2)) (ρb : Rep 2 (kl l)), ModularityOverCMFields.IsAdmissibleCMField F → Lrg C l F → ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U → ModularityOverCMFields.Q.Rb F ρb →
  ModularityOverCMFields.Gen F ρb → ModularityOverCMFields.Lev U π → ModularityOverCMFields.HeckeCongruentResidual ι B U π ρb → ∃ R : Rep 2 (Ol l), ModularityOverCMFields.Q.IsLiftWithInverseCyclotomicDet F ρb R ∧ (∀ g ∈ Gal F, red R g = ρb g) ∧
    (∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → Unram F P R) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box 2 1 F P R) ∧
    ∀ P hP, ModularityOverCMFields.Cmp l F B U P → UnramifiedWithFrobeniusCharpoly ι F P R (TotallyRealModularity.hp2 π P hP)
end DerivedPatching.Q
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField MvPolynomial Module PolarisedDeformation PolarisedDeformation.th1

noncomputable section
namespace DerivedPatching.U
theorem largeUnramifiedSplitPrime_mono {C C' l : ℕ} {F : Fld} (h : C ≤ C') (H : ModularityOverCMFields.LargeUnramifiedSplitPrime C' l F) : ModularityOverCMFields.LargeUnramifiedSplitPrime C l F :=
  ⟨lt_of_le_of_lt h H.lt, H.unr, H.spl, H.deg, H.two⟩
def A1f : Prop := ∀ (l : ℕ) (F : Fld) [NumberField F] (S : Type) [CommRing S] (D : Finset (TameTaylorWilesSystems.Pl F)) c I ϖ
  (Y : PGL2IwahoriSystem S D c I ϖ) (N : Type) [AddCommGroup N] [Module S N] (j : ℕ), l.Prime → ModularityOverCMFields.IsAdmissibleCMField F → ModularityOverCMFields.LargeUnramifiedSplitPrime 5 l F → Finite N →
  (∃ r, ∀ x : N, l ^ r • x = 0) → Finite (Y.H N j) ∧ (3 * Module.finrank ℚ (PolarisedDeformation.kp F) < j → Subsingleton (Y.H N j))
def A1b : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) [NumberField F] (D : Finset (TameTaylorWilesSystems.Pl F)) I ϖ
  (Y : PGL2IwahoriSystem (OE E) D 1 I ϖ) (Y' : PGL2IwahoriSystem ℂ D 1 I ϖ) (φ : OE E →+* ℂ) (j : ℕ), FiniteDimensional ℚ_[l] E → ModularityOverCMFields.IsAdmissibleCMField F →
  ModularityOverCMFields.LargeUnramifiedSplitPrime 5 l F → Function.Injective φ → Module.Finite (OE E) (RestrictScalars (OE E) (MvPolynomial I (OE E)) (Y.H (OE E) j)) ∧
  ∀ u : I → ℂ, Y'.Eig u j ↔ ∀ f : MvPolynomial I (OE E), (∀ x : Y.H (OE E) j, f • x = 0) → eval₂ φ u f = 0
def A1l : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) [NumberField F] (D : Finset (TameTaylorWilesSystems.Pl F)) (I : Set (TameTaylorWilesSystems.Pl F)) ϖ (v : I)
  (Y₀ : PGL2IwahoriSystem (OE E) D 1 I ϖ) (Y₁ : PGL2IwahoriSystem (OE E) (insert v.1 D) 1 I ϖ) (a₀ a₁ : I → OE E) (β : OE E) (𝔟 : Ideal (OE E)) (j : ℕ),
  FiniteDimensional ℚ_[l] E → ModularityOverCMFields.IsAdmissibleCMField F → ModularityOverCMFields.LargeUnramifiedSplitPrime 5 l F → (∀ w, TameTaylorWilesSystems.Unif (ϖ w)) → v.1 ∉ D → Finite (OE E ⧸ 𝔟) →
  (Ideal.absNorm v.1.asIdeal : OE E) - 1 ∈ 𝔟 → (∀ w ≠ v, a₀ w = a₁ w) → rs E (a₁ v) ≠ rs E β →
  rs E (a₁ v * β) = 1 → rs E (a₀ v) = rs E (a₁ v + β) →
  ∃ e : PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a₁) (Y₁.H (OE E ⧸ 𝔟) j) ≃+ PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a₀) (Y₀.H (OE E ⧸ 𝔟) j),
    ∀ f ∈ supported (OE E) ({v}ᶜ : Set I), ∀ x, e (f • x) = f • e x
def WeightZeroLiftingTheorem : Prop := ∃ C₀ : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (B : Finset ℕ) (U : Set (Ideal Zb))
  (D : Finset (TameTaylorWilesSystems.Pl F)) (R : Rep 2 (Ol l)), ModularityOverCMFields.IsAdmissibleCMField F → ModularityOverCMFields.LargeUnramifiedSplitPrime C₀ l F → ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U → IsPlacesUnder U D → ModularityOverCMFields.IsLiftingTarget F U R →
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
def A1h : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) [NumberField F] (D : Finset (TameTaylorWilesSystems.Pl F)) (j : ℕ),
  FiniteDimensional ℚ_[l] E → ModularityOverCMFields.IsAdmissibleCMField F → ModularityOverCMFields.LargeUnramifiedSplitPrime 5 l F →
  Module.Finite (OE E) (groupHomology (permRep (OE E) (ArithmeticGroupCohomology.rationalToAdelicPGL F) (ArithmeticGroupCohomology.prodSubgroupPGL (IwahoriLevelOn D))) j)
namespace G
def AdjointResidualImageProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) (T : Finset (Ideal Zb)) (ρb : Rep 2 (kl l))
  (D : AdjointTraceZero₂ E F ρb), Rsi F T E ρb → 11 < l → ModularityOverCMFields.ImB F ρb → D.HasEnormousImage
def Loc : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) (P : Ideal Zb) (ρb : Rep 2 (kl l))
  (τ : G) (c : (OE E)ˣ) (σ₀ : Rep 2 (Ol l)), C < l → UnramIn l F → FiniteDimensional ℚ F → FiniteDimensional ℚ_[l] E →
  P.IsMaximal → ((l : Zb) ∈ P → Large E F P) → Over E (loc F P) ρb → σ₀ ∈ Lifts (loc F P) ρb → LcP F P τ σ₀ → ((l : Zb) ∉ P →
    loc F P ≤ Gal (cyc l) ∧ (∀ g ∈ loc F P, ρb g = 1) ∧ TameTaylorWilesSystems.GeneratesProLInertia l F P τ ∧ c ^ l = 1 ∧ c ≠ 1) →
  ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep 2 Rv.R) (I : Bool → Ideal Rv.R) (e : ℕ), IsUniv E (loc F P) ρb Rv ρv ∧
    (∀ k, quotientKrullDim Rv (I k ⊔ lam _) ≤ e) ∧ IsGeometricallyIrreducibleSet _ (V _ (I false)) ∧ quotientKrullDim Rv (van _ (V _ (I false)) ⊔ lam _) ≤ e ∧
    (∀ y ∈ V _ (I true), IharaAvoidanceHypotheses Rv (I true) (van _ (V _ (I false))) e y) ∧ (e ≤ 4 + if (l : Zb) ∈ P then PerfectRingCohomology.deg l F P else 0) ∧
    (∀ (y : Pt Rv) σ, IsPt (loc F P) ρv (y : Rv.R →+* Ql l) σ → LcP F P τ σ → y ∈ V _ (I true)) ∧
    ∀ k (A B : CompleteNoetherianLocalAlgebra E) (σ : Rep 2 A.R) (j : A.R →ₐ[OE E] B.R) γ t f, IsLift E (loc F P) ρb (maximalIdeal A.R) σ →
      LcA F ρb P τ (if k then 1 else c) A σ → One B γ → t - 1 ∈ maximalIdeal B.R →
      ClassifiesUnramifiedTwist F P ρv B (push (j : A.R →+* B.R) σ) γ t f → I k ≤ RingHom.ker f
end G
namespace B
def AuxiliaryPlaceExists₅ : Prop := ∀ (l : ℕ) (F : Fld) [NumberField F] (D : Finset (TameTaylorWilesSystems.Pl F)), l.Prime → ModularityOverCMFields.LargeUnramifiedSplitPrime 5 l F →
  ∃ (w : TameTaylorWilesSystems.Pl F) (p : ℕ), w ∉ D ∧ p.Prime ∧ p ≠ 2 ∧ (p : 𝓞 F) ∈ w.asIdeal ∧ (p : 𝓞 F) ∉ w.asIdeal ^ 2 ∧
    ¬ l ∣ Ideal.absNorm w.asIdeal * (Ideal.absNorm w.asIdeal ^ 2 - 1)
def OccurrenceTorsionToComplex₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ι : Ql l ≃+* ℂ) (F : Fld) [NumberField F] (D : Finset (TameTaylorWilesSystems.Pl F))
  (I : Set (TameTaylorWilesSystems.Pl F)) ϖ (Y : PGL2IwahoriSystem (OE E) D 1 I ϖ) (Y' : PGL2IwahoriSystem ℂ D 1 I ϖ) (a : I → OE E) (u : I → Ql l) (j : ℕ),
  FiniteDimensional ℚ_[l] E → ModularityOverCMFields.IsAdmissibleCMField F → ModularityOverCMFields.LargeUnramifiedSplitPrime 5 l F → (∀ w, ‖u w - a w‖ < 1) →
  (EigensystemOccurs₂ (fun j r => Y.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) u j → Y'.Eig (fun w => ι (u w)) j) ∧
  (Y'.Eig (fun w => ι (u w)) j → EigensystemOccursBounded (fun j r => Y.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) u j)
def ClassEigenvaluesIntegral : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (F : Fld) [NumberField F] (D : Finset (TameTaylorWilesSystems.Pl F))
  (I : Set (TameTaylorWilesSystems.Pl F)) ϖ (Y' : PGL2IwahoriSystem ℂ D 1 I ϖ) (u : I → ℂ) (j : ℕ), ModularityOverCMFields.IsAdmissibleCMField F → ModularityOverCMFields.LargeUnramifiedSplitPrime 5 l F → (∀ w, TameTaylorWilesSystems.Unif (ϖ w)) →
  Y'.Eig u j → ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧ ∀ w, ι.symm (u w) ∈ OE E
def Low : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) [NumberField F] (D : Finset (TameTaylorWilesSystems.Pl F))
  (I : Set (TameTaylorWilesSystems.Pl F)) ϖ (q N r : ℕ) (Q : TaylorWilesData F E q) (ρb : Rep 2 (kl l)) c (a₀ a : I → OE E)
  (Y₀ : PGL2IwahoriSystem (OE E) D 1 I ϖ) (Y : PGL2IwahoriSystem (DiamondGroupRing E q N) (Q.lev D) c I ϖ) (j : ℕ), FiniteDimensional ℚ_[l] E → ModularityOverCMFields.IsAdmissibleCMField F →
  ModularityOverCMFields.LargeUnramifiedSplitPrime 5 l F → r ≤ N + 1 → (∀ w ∈ I, w ∉ D ∧ ∀ P, TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P) → Q.Ok I ρb N → Tm (Q.lev D) c ϖ →
  Q.Ch N D I ρb 1 c a → (∀ g ∈ Gal F, rs E (integralCyclotomicChar E g) * (ρb g).val.det = 1) → (∀ w : I, Trc ρb w.1 (a₀ w)) →
  ∃ e : PrimaryPart (residualSystemMaximalIdeal (aug E q N).toRingHom a) (Y.H (DiamondGroupRing E q N ⧸ (Ideal.span (Set.range fun i => gn E q N i - 1) ⊔
      maximalIdealExtension₂ E (DiamondGroupRing E q N) ^ r)) j) ≃+ PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a₀) (Y₀.H (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j),
    ∀ f ∈ supported (OE E) {w : I | w.1 ∈ Q.off I}, ∀ x, e (map (algebraMap (OE E) (DiamondGroupRing E q N)) f • x) = f • e x
end B
variable {l : ℕ} [Fact l.Prime]
structure WeightZeroSetup (F : Fld) [NumberField F] (B : Finset ℕ) (U : Set (Ideal Zb)) (D : Finset (TameTaylorWilesSystems.Pl F)) (T : Finset (Ideal Zb))
    (E : Cf l) (R : Rep 2 (Ol l)) (τ : Ideal Zb → G) (ζ : (OE E)ˣ) (cU : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → OE E)
    (ϖ : ∀ w : TameTaylorWilesSystems.Pl F, (TameTaylorWilesSystems.Fv w)ˣ) (a₀ : HeckePolynomialComparisonPlaces l F B U → OE E) : Prop where
  bs : ModularityOverCMFields.IsAdmissibleCMField F
  lrg : ModularityOverCMFields.LargeUnramifiedSplitPrime 11 l F
  lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U
  und : IsPlacesUnder U D
  tg : ModularityOverCMFields.IsLiftingTarget F U R
  residualCondition : Rsi F T E (red R)
  cov : ∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out F T P ↔ P ∉ U ∧ (l : Zb) ∉ P)
  large : ∀ P ∈ T, (l : Zb) ∈ P → Large E F P
  card : ∑ P ∈ T.filter (fun P => (l : Zb) ∈ P), PerfectRingCohomology.deg l F P ≤ 2 * finrank ℚ (kp F)
  gen : ∀ P ∈ T, (l : Zb) ∉ P → TameTaylorWilesSystems.GeneratesProLInertia l F P (τ P)
  zeta : ζ ^ l = 1 ∧ ζ ≠ 1
  tame : Tm D cU ϖ
  ord : ∀ w ∈ D, ∀ y, Valued.v y = 1 → cU w y ^ l = 1
  val : ∀ P ∈ T, (l : Zb) ∉ P → ∀ w, TameTaylorWilesSystems.Ov w P → cU w (TameTaylorWilesSystems.rc w P (τ P)) = ζ
  trc : ∀ w, Trc (red R) w.1 (a₀ w)
namespace A
def WeightZeroSetupExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (B : Finset ℕ) (U : Set (Ideal Zb))
  (D : Finset (TameTaylorWilesSystems.Pl F)) (R : Rep 2 (Ol l)) (E₁ : Cf l) ϖ, ModularityOverCMFields.IsAdmissibleCMField F → ModularityOverCMFields.LargeUnramifiedSplitPrime 11 l F → ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U → IsPlacesUnder U D → ModularityOverCMFields.IsLiftingTarget F U R →
  (∀ w, TameTaylorWilesSystems.Unif (ϖ w)) → FiniteDimensional ℚ_[l] E₁ →
  ∃ (E : Cf l) (T : Finset (Ideal Zb)) (τ : Ideal Zb → G) (ζ : (OE E)ˣ) (cU : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → OE E)
    (a₀ : HeckePolynomialComparisonPlaces l F B U → OE E), E₁ ≤ E ∧ WeightZeroSetup F B U D T E R τ ζ cU ϖ a₀
def LiftGivesLevelQuotient : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) [NumberField F] B U D (T : Finset (Ideal Zb)) R τ ζ cU ϖ a₀ (q N : ℕ)
  (Q : TaylorWilesData F E q) c (Rv : T → CompleteNoetherianLocalAlgebra E) ρv (Ri : CompleteNoetherianLocalAlgebra E) f (R₀ : CompleteNoetherianLocalAlgebra E) r₀ (J : Bool → ∀ P, Ideal (Rv P).R)
  (L : LG F (red R) (HeckePolynomialComparisonPlaces l F B U) Q N c ρv Ri f R₀ r₀) (k : Bool) (A : CompleteNoetherianLocalAlgebra E)
  (ev : MvPolynomial (Q.off (HeckePolynomialComparisonPlaces l F B U)) (DiamondGroupRing E q N) →ₐ[OE E] A.R) (ρ : Rep 2 A.R),
  WeightZeroSetup F B U D T E R τ ζ cU ϖ a₀ → Q.In T (red R) N → Dgn Q N c →
  (∀ i y, ∃ n : ZMod (l ^ N), c (Q.w i) y = AddMonoidAlgebra.single (Pi.single i n) 1) → AreUniversalLocalLifts F (red R) Rv ρv →
  Cut F (red R) τ ζ ρv J → IsLiftOfLevelType F U (red R) Q (if k then 1 else cU) A ρ (fun i y => ev (C (c (Q.w i) y))) →
  (∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → ev (X w) = (ρ φ⁻¹).val.trace) →
  ∃ b : L.RN.R →ₐ[OE E] A.R, b.comp L.κ = ev ∧ (loI f (J k)).map L.p ≤ (RingHom.ker b).map (constPowerSeriesAlgHom L.RN (4 * T.card))
def Lev : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) [NumberField F] B U D (T : Finset (Ideal Zb)) R τ ζ cU ϖ a₀ (q N g δ : ℕ)
  (Rv : T → CompleteNoetherianLocalAlgebra E) ρv (Ri : CompleteNoetherianLocalAlgebra E) f (x : Fin g → Ri.R) (R₀ : CompleteNoetherianLocalAlgebra E) r₀ (J : Bool → ∀ P, Ideal (Rv P).R)
  (Y₀ : PGL2IwahoriSystem (OE E) D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ) (Da : AdjointTraceZero₂ E F (red R)), WeightZeroSetup F B U D T E R τ ζ cU ϖ a₀ → T2 F B U D R δ E →
  Module.Finite Da.k (Submodule.span Da.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F Da.a' T ∅ fun _ => 0)) →
  finrank Da.k (Submodule.span Da.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F Da.a' T ∅ fun _ => 0)) ≤ q → q ≤ g + 3 * finrank ℚ (kp F) →
  AreUniversalLocalLifts F (red R) Rv ρv → Cut F (red R) τ ζ ρv J → IsCop Rv g Ri f x → UnG F T (red R) emptyPrimeFamily 0 R₀ r₀ →
  ∃ (L : Lw Ri R₀ (fun k => loI f (J k)) q (4 * T.card) δ N (HeckePolynomialComparisonPlaces l F B U) fun j =>
      Nat.card (PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a₀) (Y₀.H (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ 1) j))) (Z : Set (HeckePolynomialComparisonPlaces l F B U)),
    IsAdmissibleLevel Y₀ a₀ ρv f r₀ L Z
def Bas : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) [NumberField F] B U D (T : Finset (Ideal Zb)) R τ ζ cU ϖ a₀ (δ : ℕ)
  (R₀ : CompleteNoetherianLocalAlgebra E) r₀ (Y₀ : PGL2IwahoriSystem (OE E) D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ) (t : HeckePolynomialComparisonPlaces l F B U → R₀.R), WeightZeroSetup F B U D T E R τ ζ cU ϖ a₀ →
  T2 F B U D R δ E → UnG F T (red R) emptyPrimeFamily 0 R₀ r₀ →
  (∀ w, ∃ P φ, TameTaylorWilesSystems.Ov w.1 P ∧ IsFrob F P φ ∧ t w = (r₀ φ⁻¹).val.trace) → IsTopologicallyGeneratedBy R₀ (Set.range t) ∧
  ∀ j r, ∃ 𝔧 : Ideal R₀.R, Finite (R₀.R ⧸ 𝔧) ∧ ∀ x, aeval t x ∈ 𝔧 →
    x ^ (δ + 1) ∈ Y₀.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a₀) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j
def Core : Prop := ∃ C₀ : ℕ, ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) [NumberField F] B U D (T : Finset (Ideal Zb)) R τ ζ cU ϖ a₀ (δ : ℕ)
  (Y₀ : PGL2IwahoriSystem (OE E) D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ) (u₀ u : HeckePolynomialComparisonPlaces l F B U → Ql l), ModularityOverCMFields.LargeUnramifiedSplitPrime C₀ l F → WeightZeroSetup F B U D T E R τ ζ cU ϖ a₀ →
  T2 F B U D R δ E → (∀ w, u₀ w ∈ E) →
  (∃ j, EigensystemOccursBounded (fun j r => Y₀.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a₀) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) u₀ j) →
  (∀ j, EigensystemOccurs₂ (fun j r => Y₀.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a₀) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) u₀ j →
    finrank ℚ (kp F) ≤ j ∧ j ≤ 2 * finrank ℚ (kp F)) →
  (∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → u w = (gen R φ⁻¹).val.trace) →
  ∃ j, EigensystemOccurs₂ (fun j r => Y₀.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a₀) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) u j
end A
end DerivedPatching.U
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open LocalGlobalTorsion

noncomputable section
namespace DerivedPatching.W
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F] {D : PGL2HeckeData F E}
structure Two (F N₁ N₂ : Fld) (E : Cf l) (ρb : Rep 2 (kl l)) : Prop where
  n1 : FiniteDimensional ℚ N₁ ∧ F ≤ N₁ ∧ GalOver (PolarisedDeformation.kp F) N₁
  n2 : FiniteDimensional ℚ N₂ ∧ F ≤ N₂ ∧ GalOver (PolarisedDeformation.kp F) N₂
  dis : ∀ g ∈ Gal F, ∃ a ∈ Gal N₁, ∃ b ∈ Gal N₂, g = a * b
  irr : Irr (Gal N₁ ⊓ Gal N₂) ρb
  big : ∀ s ∈ Gal (PolarisedDeformation.kp F), s ∉ Gal F →
    ∃ h ∈ ⁅Gal N₁, Gal N₁⁆, ((ρb h).val - 1).det ≠ 0 ∧ ((ρb (s * h * s⁻¹)).val - 1).det ≠ 0
  gen : ∃ σ : G, (∀ x : G, x * σ * x⁻¹ ∈ Gal N₁) ∧ rs E (PolarisedDeformation.integralCyclotomicChar E σ) ^ 12 ≠ 1 ∧
    ∀ (x s : G) (α β α' β' : kl l), s ∈ Gal (PolarisedDeformation.kp F) → s ∉ Gal F →
      (ρb (x * σ * x⁻¹)).val.charpoly = (X - C α) * (X - C β) →
      (ρb (s * (x * σ * x⁻¹) * s⁻¹)).val.charpoly = (X - C α') * (X - C β') → α ≠ rs E (PolarisedDeformation.integralCyclotomicChar E σ) * β ∧
        α * α' ≠ rs E (PolarisedDeformation.integralCyclotomicChar E σ) ^ 2 * (β * β') ∧ α * α' ≠ rs E (PolarisedDeformation.integralCyclotomicChar E σ) ^ 4 * (β * β')
structure WeightZeroPiece (ι : Ql l ≃+* ℂ) (ρb : Rep 2 (kl l)) (c : Pc D E') (w₀ : Pl F) (X : Finset (Pl F)) (N₁ N₂ : Fld) : Prop where
  ok : D.Ok
  w0 : w₀ ∈ UnitaryTraceFormula.ovP F l
  xc : ∀ w ∈ X, cP (E := F) w ∈ X
  res : Res F E ρb
  two : Two F N₁ N₂ E ρb
  fin : Finite c.T.R
  alg : ∀ (o : OE E) (o' : OE E'), (o : Ql l) = o' → c.ev (algebraMap _ _ o) = algebraMap _ _ o'
  residueDatum : ∀ w ∉ D.B, cP (E := F) w ≠ w → ∀ P φ, TameTaylorWilesSystems.Ov w P → IsFrob F P φ → Dec P ≤ Gal N₁ ∨ Dec P ≤ Gal N₂ →
    Rsd c.T (c.ev (D.t w)) (ρb φ⁻¹).val.trace
  dia : ∀ z, Rsd c.T (c.ev (D.s z)) (rs E (D.e z))
  val : ∀ a, ∃ o : OE E', (c.ψ.η a : c.T.R) = algebraMap _ _ o
  unr : ∀ w ∉ X, w ∉ UnitaryTraceFormula.ovP F l → c.ψ.Unr w
  fd : FiniteDimensional ℚ_[l] E'
  le : E ≤ E'
  ζ : ∃ ζ : OE E', IsPrimitiveRoot ζ 53
  big : 60 < l
  lft : ∀ θ R, Adm c X θ R → IsLimitOfGL4CuspForms ι c w₀ X θ R
def AdmW : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E E' : Cf l) (F : Fld) [NumberField F] [IsCMField F]
  (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (c : Pc D E') (w₀ : Pl F) (X Z Av : Finset (Pl F)) (χ : ∀ w : Pl F, Fv w → (OE E')ˣ)
  (N₁ N₂ : Fld), WeightZeroPiece ι ρb c w₀ X N₁ N₂ → Disjoint Z X → (∀ w ∈ Z, w ∉ UnitaryTraceFormula.ovP F l) → (∀ w ∈ Z, cP (E := F) w ≠ w) →
  (∀ w ∈ Z, ∃ n : ℕ, n.Prime ∧ n ≠ 2 ∧ n ≠ l ∧ (∀ y, χ w y ^ n = 1) ∧ (∀ y z, y ≠ 0 → z ≠ 0 → χ w (y * z) = χ w y * χ w z) ∧
    ∀ y, Valued.v (y - 1) < 1 → χ w y = 1) →
  ∃ θ R q, (∀ w ∈ Z, ∀ y, y ≠ 0 → θ.loc w y = χ w y) ∧ (∀ w ∈ R, w ∈ Av → w ∈ Z ∨ cP (E := F) w ∈ Z) ∧
    q ∈ R ∧ q ∉ Av ∧ ¬ θ.Unr q ∧ θ.Unr (cP (E := F) q) ∧ Adm c X θ R ∧ Adm c X θ.sq R
def GaloisFamilyWeightZero : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E E' : Cf l) (F : Fld) [NumberField F] [IsCMField F]
  (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (c : Pc D E') (w₀ : Pl F) (X : Finset (Pl F)) θ R (N₁ N₂ : Fld),
  WeightZeroPiece ι ρb c w₀ X N₁ N₂ → IsLimitOfGL4CuspForms ι c w₀ X θ R → ∃ Θ J r σ t, GaloisFamily ι c w₀ X θ R Θ (J := J) r σ t
def BurnsideTwoSubgroups : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (H A B : Subgroup G) (r r' : Rep 2 k), (2 : k) ≠ 0 → A ≤ H → B ≤ H →
  (∀ g ∈ H, ∃ a ∈ A, ∃ b ∈ B, g = a * b) → IsHom H r → IsHom H r' → Irr (A ⊓ B) r → (∀ g ∈ A, r' g = r g) →
  (∀ g ∈ B, (r' g).val.trace = (r g).val.trace) → ∀ g ∈ H, r' g = r g
def TrW : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E E' : Cf l) (F : Fld) [NumberField F] [IsCMField F]
  (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (c : Pc D E') (w₀ : Pl F) (X : Finset (Pl F)) (N₁ N₂ : Fld), WeightZeroPiece ι ρb c w₀ X N₁ N₂ →
  ∀ w ∉ D.B ∪ X, cP (E := F) w ≠ w → ∀ P φ, TameTaylorWilesSystems.Ov w P → IsFrob F P φ → Rsd c.T (c.ev (D.t w)) (ρb φ⁻¹).val.trace
def TwoOf : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F N₁ N₂ : Fld) (ρb : Rep 2 (kl l)), 11 < l → PolarisedDeformation.CM (PolarisedDeformation.kp F) F →
  IsHom (Gal F) ρb → (∀ g ∈ Gal F, ModularityOverCMFields.eb l g * (ρb g).val.det = 1) →
  FiniteDimensional ℚ N₁ ∧ F ≤ N₁ ∧ GalOver (PolarisedDeformation.kp F) N₁ → FiniteDimensional ℚ N₂ ∧ F ≤ N₂ ∧ GalOver (PolarisedDeformation.kp F) N₂ →
  (∀ g ∈ Gal F, ∃ a ∈ Gal N₁, ∃ b ∈ Gal N₂, g = a * b) → ModularityOverCMFields.ImA (N₁ ⊔ N₂) ρb → ModularityOverCMFields.IsGenericWithConjugatesIn F N₁ ρb → Two F N₁ N₂ E ρb
def CgAll : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F N₁ N₂ : Fld) [NumberField F] [IsCMField F] (ι : Ql l ≃+* ℂ)
  (B : Finset ℕ) (U : Set (Ideal Zb)) (π : AutomorphicRepresentationsGL.Cusp F (Fin 2)) (ρb : Rep 2 (kl l)), ModularityOverCMFields.IsAdmissibleCMField F → ModularityOverCMFields.LargeUnramifiedSplitPrime C l F → ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U →
  IsHom (Gal F) ρb → LocalLiftingRing.Sm (Gal F) ρb → (∀ g ∈ Gal F, ModularityOverCMFields.eb l g * (ρb g).val.det = 1) →
  (∀ E : Cf l, FiniteDimensional ℚ_[l] E → Over E (Gal F) ρb → Res F E ρb) →
  FiniteDimensional ℚ N₁ ∧ F ≤ N₁ ∧ GalOver (PolarisedDeformation.kp F) N₁ → FiniteDimensional ℚ N₂ ∧ F ≤ N₂ ∧ GalOver (PolarisedDeformation.kp F) N₂ →
  (∀ g ∈ Gal F, ∃ a ∈ Gal N₁, ∃ b ∈ Gal N₂, g = a * b) → ModularityOverCMFields.ImA (N₁ ⊔ N₂) ρb → ModularityOverCMFields.IsGenericWithConjugatesIn F N₁ ρb → ModularityOverCMFields.Lev U π →
  ModularityOverCMFields.CgW ι B U N₁ π ρb → ModularityOverCMFields.CgW ι B U N₂ π ρb → ModularityOverCMFields.HeckeCongruentResidual ι B U π ρb
end DerivedPatching.W
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open LocalGlobalTorsion LocalGlobalTorsion.AdmissibleCharacterExistence

noncomputable section
namespace DerivedPatching.W
variable {l : ℕ} [Fact l.Prime] {E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]
def TwistWithUnramifiedPrime (N : Fld) (ρb : Rep 2 (kl l)) (X : Finset (Pl F)) (θ : RC F (OE E')) (R : Finset (Pl F)) : Prop :=
  ∃ (r : ℕ) (q : Pl F), r.Prime ∧ r ≠ l ∧ r ≠ 53 ∧ qw q = r ∧ q ∈ R ∧
    (∀ P : Ideal Zb, P.IsMaximal → (r : Zb) ∈ P → Ine P ≤ Gal F ∧ Ine P ≤ Gal N ∧ ∀ g ∈ Ine P, ρb g = 1) ∧
    (∀ w : Pl F, (r : 𝓞 F) ∈ w.asIdeal → w ∉ X ∧ (w ≠ q → θ.Unr w)) ∧
    ∃ u : Fv q, Valued.v u = 1 ∧ ∀ k : ℕ, θ.loc q u ^ k = 1 → 53 ∣ k
def GenExW : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E E' : Cf l) (F : Fld) [NumberField F] [IsCMField F]
  (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (c : Pc D E') (w₀ : Pl F) (X : Finset (Pl F)) (θ : RC F (OE E')) (R : Finset (Pl F))
  (N₁ N₂ : Fld), WeightZeroPiece ι ρb c w₀ X N₁ N₂ → Base c X θ R → TwistWithUnramifiedPrime N₁ ρb X θ R → AdmissibleGenericity c X θ R
def NoncongruentPrimeExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E E' : Cf l) (F : Fld) [NumberField F] [IsCMField F]
  (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (c : Pc D E') (w₀ : Pl F) (X : Finset (Pl F)) (θ : RC F (OE E')) (R : Finset (Pl F))
  (N₁ N₂ : Fld), WeightZeroPiece ι ρb c w₀ X N₁ N₂ → Base c X θ R → NoncongruenceProperty c X θ R
end DerivedPatching.W
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField MvPolynomial PolarisedDeformation PolarisedDeformation.th1

noncomputable section
namespace DerivedPatching.U
section
open DerivedPatching.CohomologyModuloIdeal Filter

theorem B.eigensystem_of_pglTwoSystemExists (h2 : A1b) (hS : PGLTwoSystemExists) : B.ClassEigenvaluesIntegral := by
  intro l _ ι F _ D I ϖ Y' u j hb hL hU he
  have fd : FiniteDimensional ℚ_[l] (⊥ : Cf l) := inferInstance
  have := noethO fd
  obtain ⟨Y⟩ := hS F (OE (⊥ : Cf l)) D 1 I ϖ
    ⟨fun w _ => ⟨rfl, fun _ _ _ _ => (mul_one 1).symm, fun _ _ => rfl⟩, hU⟩
  obtain ⟨hf, h3⟩ := h2 l ⊥ F D I ϖ Y Y' ((ι : Ql l →+* ℂ).comp (algebraMap (OE (⊥ : Cf l)) (Ql l))) j fd hb hL
    (ι.injective.comp Subtype.val_injective)
  have hv := (h3 u).1 he
  let v : MvPolynomial I (OE (⊥ : Cf l)) →ₐ[OE (⊥ : Cf l)] Ql l := aeval fun w => ι.symm (u w)
  obtain ⟨E, h4, h5⟩ := eig_field v (fin_range' hf v fun g hg => ι.injective (by
    have e := evI ι (fun w => ι.symm (u w)) g
    simp only [RingEquiv.apply_symm_apply] at e
    rw [map_zero]
    exact e.symm.trans (hv g hg)))
  exact ⟨E, h4, fun w => by simpa [v] using h5 w⟩

theorem B.occurrenceTorsionToComplex_of_hypotheses (h1 : A1f) (h2 : A1b) (hC : B.ComplexProFree) (_hB : B.BCh) : B.OccurrenceTorsionToComplex₂ := by
  intro l _ E ι F _ D I ϖ Y Y' a u j fd hb hL hu
  have := noethO fd
  obtain ⟨π, π0, π1, π2⟩ := unif fd
  obtain ⟨hPF, hHr, -⟩ := hC F (OE E) D 1 I ϖ Y
  have π0' : π ≠ 0 := fun h => π0 (by simp [h])
  have tf : ∀ j (v : Y.cx.X j), (C π : MvPolynomial I (OE E)) • v = 0 → v = 0 := fun j v h => by
    obtain ⟨_, e, he⟩ := hPF j
    have h3 := he π v
    erw [h, map_zero] at h3
    exact e.map_eq_zero_iff.1 ((smul_eq_zero.1 h3.symm).resolve_left π0')
  have tfr : ∀ r j (v : Y.cx.X j), (C π : MvPolynomial I (OE E)) ^ r • v = 0 → v = 0 := fun r j v h =>
    eq_zero_of_pow_smul_eq_zero_of_torsionFree₃ _ (tf j) r v h
  have hE : ∀ r j, Nonempty (Y.cx.H (Ideal.span {(C π : MvPolynomial I (OE E)) ^ r}) j ≃ₗ[MvPolynomial I (OE E)]
      Y.H (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) := fun r j => by
    have hm : (maximalIdealExtension₂ E (OE E) ^ r).map (C : OE E →+* MvPolynomial I (OE E)) = Ideal.span {C π ^ r} := by
      rw [lam_eq π1 π2, Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow]
    have h3 := hHr (maximalIdealExtension₂ E (OE E) ^ r) j
    rwa [hm] at h3
  have hA := fun j => h2 l E F D I ϖ Y Y' ((ι : Ql l →+* ℂ).comp (algebraMap (OE E) (Ql l))) j fd hb hL
    (ι.injective.comp Subtype.val_injective)
  constructor
  · intro hO
    refine ((hA j).2 _).2 fun f hf => ?_
    rw [evI]
    suffices h : aeval u f = 0 by rw [h, map_zero]
    obtain ⟨c, hc⟩ := bdd' (hA (j + 1)).1 π
    replace hc : ∀ r (x : Y.H (OE E) (j + 1)), (C π : MvPolynomial I (OE E)) ^ r • x = 0 →
        (C π : MvPolynomial I (OE E)) ^ c • x = 0 := hc
    obtain ⟨e₀⟩ := cxH Y j
    obtain ⟨e₁⟩ := cxH Y (j + 1)
    have h3 := hO ((C π) ^ c * f) fun r x _ => by
      obtain ⟨e⟩ := hE r j
      have h4 := kill Y.cx (tf _) (r := r) (c := c) (P := C π) (f := f)
        (fun w hw hr => tors_B _ (fun x h5 => e₁.map_eq_zero_iff.1 (by
          rw [map_smul]
          exact hc r _ (by rw [← map_smul, h5, map_zero]))) hw hr)
        (fun v hv => kills_B _ (fun x => e₀.map_eq_zero_iff.1 (by rw [map_smul]; exact hf _)) hv) (e.symm x)
      rw [← map_smul, e.symm.map_eq_zero_iff] at h4
      exact h4
    rw [map_mul, map_pow, aeval_C] at h3
    exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ π0)
  · intro hEig
    have hv : ∀ g : MvPolynomial I (OE E), (∀ x : Y.H (OE E) j, g • x = 0) → aeval u g = 0 := fun g hg => ι.injective (by
      rw [map_zero, ← evI]
      exact ((hA j).2 _).1 hEig g hg)
    refine ⟨‖(π : Ql l)‖, π1, fun r f hf => ?_⟩
    have h𝔪 : residualSystemMaximalIdeal (RingHom.id (OE E)) a ≠ ⊤ := RingHom.ker_ne_top _
    have := fin_lam fd r
    have := (h1 l F (OE E) D 1 I ϖ Y (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j (Fact.out) hb hL inferInstance
      ⟨r, tors_lam r⟩).1
    obtain ⟨s, hs, hP⟩ := exists_not_mem_smul_mem_primaryPart (M := Y.H (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) h𝔪
    obtain ⟨e⟩ := hE r j
    obtain ⟨e₀⟩ := cxH Y j
    have hg : ∀ x : Y.cx.H (Ideal.span {(C π : MvPolynomial I (OE E)) ^ r}) j, (f * s) • x = 0 := fun x =>
      e.map_eq_zero_iff.1 (by
        rw [map_smul, mul_smul]
        exact hf _ (hP _))
    have hl := lift Y.cx (fun v h => tfr r _ v h) hg
    have b := bound' (hA j).1 (aeval u) hv (g := f * s) (a := π ^ r) fun x => by
      obtain ⟨y, hy⟩ := hl (e₀.symm x)
      refine ⟨e₀ y, ?_⟩
      have h3 := congrArg e₀ hy
      rw [map_smul, map_smul, e₀.apply_symm_apply] at h3
      rw [h3, MvPolynomial.algebraMap_eq, map_pow]
    rw [map_mul, norm_mul, unit_norm hu hs, mul_one] at b
    simpa using b
end

namespace UnramifiedLevelComparison
open DerivedPatching.TaylorWilesAugmentation
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q N : ℕ}

theorem chain (hA : A1l) (hS : PGLTwoSystemExists) (hB : B.BCh) {F : Fld} [NumberField F] {D : Finset (TameTaylorWilesSystems.Pl F)}
    {I : Set (TameTaylorWilesSystems.Pl F)} {ϖ} (𝔟 : Ideal (OE E)) (j : ℕ) (fd : FiniteDimensional ℚ_[l] E) (hb : ModularityOverCMFields.IsAdmissibleCMField F)
    (hL : ModularityOverCMFields.LargeUnramifiedSplitPrime 5 l F) (hu : ∀ w, TameTaylorWilesSystems.Unif (ϖ w)) (hf : Finite (OE E ⧸ 𝔟)) (V : Finset I) :
    ∀ (D' : Finset (TameTaylorWilesSystems.Pl F)) (_ : D' = D ∪ V.image Subtype.val) (a₀ a₁ : I → OE E)
      (Y₀ : PGL2IwahoriSystem (OE E) D 1 I ϖ) (Y₁ : PGL2IwahoriSystem (OE E) D' 1 I ϖ),
      (∀ v ∈ V, v.1 ∉ D ∧ (Ideal.absNorm v.1.asIdeal : OE E) - 1 ∈ 𝔟 ∧ ∃ β, rs E (a₁ v) ≠ rs E β ∧
        rs E (a₁ v * β) = 1 ∧ rs E (a₀ v) = rs E (a₁ v + β)) → (∀ w ∉ V, rs E (a₀ w) = rs E (a₁ w)) →
      ∃ e : PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a₁) (Y₁.H (OE E ⧸ 𝔟) j) ≃+ PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a₀) (Y₀.H (OE E ⧸ 𝔟) j),
        ∀ f ∈ supported (OE E) ((V : Set I)ᶜ), ∀ x, e (f • x) = f • e x := by
  induction V using Finset.induction_on with
  | empty =>
    intro D' hD a₀ a₁ Y₀ Y₁ _ h2
    simp only [Finset.image_empty, Finset.union_empty] at hD
    subst hD
    obtain ⟨e, he⟩ := exists_primary_addEquiv_of_comap hB (RingHom.id (OE E)) Function.surjective_id Y₁ Y₀
      (AddEquiv.refl (OE E ⧸ 𝔟)) j (tame_one_of_uniformizer _ hu) (tame_one_of_uniformizer _ hu) (fun _ _ _ _ => rfl) (fun _ _ => rfl)
      (𝔪 := residualSystemMaximalIdeal (RingHom.id _) a₁) (𝔪' := residualSystemMaximalIdeal (RingHom.id _) a₀)
      (by
        rw [residualSystemMaximalIdeal_congr fun w => (h2 w (Finset.notMem_empty w)).symm]
        ext f; simp [Ideal.mem_comap, map_id])
    exact ⟨e, fun f _ x => by simpa [map_id] using he f x⟩
  | insert v V hv ih =>
    intro D' hD a₀ a₁ Y₀ Y₁ h1 h2
    obtain ⟨nD, nq, β, b1, b2, b3⟩ := h1 v (Finset.mem_insert_self _ _)
    have hD' : D' = insert v.1 (D ∪ V.image Subtype.val) := by
      rw [hD, Finset.image_insert, Finset.union_insert]
    subst hD'
    obtain ⟨Y'⟩ := hS F (OE E) (D ∪ V.image Subtype.val) 1 I ϖ (tame_one_of_uniformizer _ hu)
    have ne : ∀ u ∈ V, u ≠ v := fun u hu' e => hv (e ▸ hu')
    obtain ⟨e₁, k₁⟩ := ih _ rfl a₀ (Function.update a₁ v (a₀ v)) Y₀ Y'
      (fun u hu' => by
        obtain ⟨x1, x2, x3⟩ := h1 u (Finset.mem_insert_of_mem hu')
        simpa [Function.update_of_ne (ne u hu')] using (⟨x1, x2, x3⟩ : _ ∧ _ ∧ _))
      (fun w hw => by
        by_cases e : w = v
        · subst e; simp
        · rw [Function.update_of_ne e]
          exact h2 w (by simp [e, hw]))
    obtain ⟨e₂, k₂⟩ := hA l E F _ I ϖ v Y' Y₁ (Function.update a₁ v (a₀ v)) a₁ β 𝔟 j fd hb hL hu
      (by
        simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
        exact ⟨nD, fun u hu' e => ne u hu' (Subtype.ext e)⟩) hf nq
      (fun w hw => Function.update_of_ne hw _ _) b1 b2 (by simpa using b3)
    refine ⟨e₂.trans e₁, fun f hf' x => ?_⟩
    have s1 := supported_mono (R := OE E) (s := ((insert v V : Finset I) : Set I)ᶜ) (t := ({v} : Set I)ᶜ)
      (by simp) hf'
    have s2 := supported_mono (R := OE E) (s := ((insert v V : Finset I) : Set I)ᶜ) (t := (V : Set I)ᶜ)
      (by simp [Set.subset_insert]) hf'
    simp only [AddEquiv.trans_apply, k₂ f s1, k₁ f s2]

theorem weight_zero_primaryPart_equiv_level_lowering (hl : A1l) (hS : PGLTwoSystemExists) (hB : B.BCh) (hC : G.DiscreteLogarithmsExist) {F : Fld} [NumberField F] {D : Finset (TameTaylorWilesSystems.Pl F)}
    {I : Set (TameTaylorWilesSystems.Pl F)} {ϖ} {r : ℕ} {Q : TaylorWilesData F E q} {ρb : Rep 2 (kl l)} {c} {a₀ a : I → OE E}
    (Y₀ : PGL2IwahoriSystem (OE E) D 1 I ϖ) (Y₁ : PGL2IwahoriSystem (OE E) (Q.lev D) 1 I ϖ) (j : ℕ) (fd : FiniteDimensional ℚ_[l] E)
    (hb : ModularityOverCMFields.IsAdmissibleCMField F) (hL : ModularityOverCMFields.LargeUnramifiedSplitPrime 5 l F) (hr : r ≤ N + 1) (hI : ∀ w ∈ I, w ∉ D ∧ ∀ P, TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P)
    (ok : Q.Ok I ρb N) (hu : ∀ w, TameTaylorWilesSystems.Unif (ϖ w)) (ch : Q.Ch N D I ρb 1 c a)
    (hd : ∀ g ∈ Gal F, rs E (integralCyclotomicChar E g) * (ρb g).val.det = 1) (ht : ∀ w : I, Trc ρb w.1 (a₀ w)) :
    ∃ e : PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a) (Y₁.H (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) ≃+
        PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a₀) (Y₀.H (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j),
      ∀ f ∈ supported (OE E) {w : I | w.1 ∈ Q.off I}, ∀ x, e (f • x) = f • e x := by
  obtain ⟨s, hs⟩ := exists_conjugation_of_base hb
  let V : Finset I := Finset.univ.image (fun i => (⟨Q.w i, (ok.mem i).1⟩ : I)) ∪
    Finset.univ.image (fun i => (⟨Q.w' i, (ok.mem i).2⟩ : I))
  have dV : Q.lev D = D ∪ V.image Subtype.val := by
    simp only [TaylorWilesData.lev, V, Finset.image_union, Finset.image_image, Finset.union_assoc]
    rfl
  have hV : ∀ w : I, w ∉ V → w.1 ∈ Q.off I := fun w hw => ⟨w.2, fun i =>
    ⟨fun e => hw (Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, Subtype.ext e.symm⟩)),
     fun e => hw (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, Subtype.ext e.symm⟩))⟩⟩
  have hV' : ∀ w : I, w.1 ∈ Q.off I → w ∉ V := fun w hw hm => by
    rcases Finset.mem_union.1 hm with h | h <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    · exact (hw.2 i).1 rfl
    · exact (hw.2 i).2 rfl
  obtain ⟨e₂, k₂⟩ := chain hl hS hB (maximalIdealExtension₂ E (OE E) ^ r) j fd hb hL hu (fin_lam fd r) V _ dV a₀ a Y₀ Y₁
    (fun v hv => by
      rcases Finset.mem_union.1 hv with h | h <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      · obtain ⟨x1, x2, x3, x4⟩ := place hC hr (ok.ov i) ((hI _ (ok.mem i).1).2 _ (ok.ov i)) (ok.cyc i)
          (ok.reg i) (ht ⟨Q.w i, (ok.mem i).1⟩) hd
        rw [(ch.eig _ i).1 rfl]
        exact ⟨(hI _ (ok.mem i).1).1, x1, Q.β i, x2, x3, x4⟩
      · obtain ⟨x1, x2, x3, x4⟩ := place hC hr (ok.ov' i s hs) ((hI _ (ok.mem i).2).2 _ (ok.ov' i s hs))
          (loc_conj hb.1.1 hs (ok.cyc i)) (ok.reg' i s hs) (ht ⟨Q.w' i, (ok.mem i).2⟩) hd
        rw [(ch.eig _ i).2 rfl]
        exact ⟨(hI _ (ok.mem i).2).1, x1, Q.β' i, x2, x3, x4⟩)
    (fun w hw => by
      obtain ⟨P, hP⟩ := TameTaylorWilesSystems.S1.exists_liesOver₂ w.1
      have := hP.1
      obtain ⟨φ, hφ⟩ := exists_frob F P
      rw [ht w P φ hP hφ, ch.tr w (hV w hw) P φ hP hφ])
  exact ⟨e₂, fun f hf x => k₂ f (supported_mono (R := OE E) (s := {w : I | w.1 ∈ Q.off I}) (t := (V : Set I)ᶜ)
    (fun w hw => hV' w hw) hf) x⟩
set_option maxHeartbeats 1600000 in
theorem weight_zero_primaryPart_equiv_groupRing (hl : A1l) (hS : PGLTwoSystemExists) (hB : B.BCh) (hC : G.DiscreteLogarithmsExist) {F : Fld} [NumberField F] {D : Finset (TameTaylorWilesSystems.Pl F)}
    {I : Set (TameTaylorWilesSystems.Pl F)} {ϖ} {r : ℕ} {Q : TaylorWilesData F E q} {ρb : Rep 2 (kl l)} {c} {a₀ a : I → OE E}
    (Y₀ : PGL2IwahoriSystem (OE E) D 1 I ϖ) (Y : PGL2IwahoriSystem (DiamondGroupRing E q N) (Q.lev D) c I ϖ) (j : ℕ) (fd : FiniteDimensional ℚ_[l] E)
    (hb : ModularityOverCMFields.IsAdmissibleCMField F) (hL : ModularityOverCMFields.LargeUnramifiedSplitPrime 5 l F) (hr : r ≤ N + 1) (hI : ∀ w ∈ I, w ∉ D ∧ ∀ P, TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P)
    (ok : Q.Ok I ρb N) (tm : Tm (Q.lev D) c ϖ) (ch : Q.Ch N D I ρb 1 c a)
    (hd : ∀ g ∈ Gal F, rs E (integralCyclotomicChar E g) * (ρb g).val.det = 1) (ht : ∀ w : I, Trc ρb w.1 (a₀ w)) :
    ∃ e : PrimaryPart (residualSystemMaximalIdeal (aug E q N).toRingHom a) (Y.H (DiamondGroupRing E q N ⧸ (Ideal.span (Set.range fun i => gn E q N i - 1) ⊔
        maximalIdealExtension₂ E (DiamondGroupRing E q N) ^ r)) j) ≃+ PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a₀) (Y₀.H (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j),
      ∀ f ∈ supported (OE E) {w : I | w.1 ∈ Q.off I}, ∀ x, e (map (algebraMap (OE E) (DiamondGroupRing E q N)) f • x) = f • e x := by
  obtain ⟨Y₁⟩ := hS F (OE E) (Q.lev D) 1 I ϖ (tame_one_of_uniformizer _ tm.2)
  obtain ⟨e₁, k₁⟩ := primaryPart_equiv_augmentation hB Y Y₁ j r tm ch
  obtain ⟨e₂, k₂⟩ := weight_zero_primaryPart_equiv_level_lowering hl hS hB hC Y₀ Y₁ j fd hb hL hr hI ok tm.2 ch hd ht
  exact ⟨e₁.trans e₂, fun f hf x => comp_eq e₁ e₂ _ _ k₁ k₂ map_aug f hf x⟩
end UnramifiedLevelComparison

theorem B.weight_zero_level_lowering_holds (hl : A1l) (hS : PGLTwoSystemExists) (hB : B.BCh) (hC : G.DiscreteLogarithmsExist) : B.Low :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y₀ Y j fd hb hL hr hI ok tm ch hd ht =>
    UnramifiedLevelComparison.weight_zero_primaryPart_equiv_groupRing hl hS hB hC Y₀ Y j fd hb hL hr hI ok tm ch hd ht
end DerivedPatching.U

end
end
