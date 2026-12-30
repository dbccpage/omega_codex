import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.UniformisedVarieties
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Hypothesis
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Quotients.FiniteQuotientQuasiProjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Proj.BasicOpenCocycle
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.CocyclePullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Immersions.QuasiProjectiveFromCocycle
section
open CategoryTheory Limits AlgebraicGeometry
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
set_option linter.unusedVariables false
noncomputable section
namespace UniformisedCompactification
structure Cpt {κ : Type} [Field κ] {Z : SmallScheme₂} (h : Z ⟶ Sp κ) {M : ℕ} (U : Fin M → Z.Opens)
    (r : ∀ i, Fin M → Γ(Z, U i)) where
  Zb : SmallScheme₂
  hb : Zb ⟶ Sp κ
  j : Z ⟶ Zb
  [op : IsOpenImmersion j]
  proj : EtaleCohomologyTheory.IsProj hb
  ov : j ≫ hb = h
  Ub : Fin M → Zb.Opens
  aff : ∀ i, IsAffineOpen (Ub i)
  cov : ⨆ i, Ub i = ⊤
  pre : ∀ i, j ⁻¹ᵁ Ub i = U i
  bij : ∀ i, Function.Bijective (j.appLE (Ub i) (U i) (pre i).ge)
  inter : ∀ i i' (t : Γ(Zb, Ub i)), j.appLE (Ub i) (U i) (pre i).ge t = r i i' → Zb.basicOpen t = Ub i ⊓ Ub i'
attribute [instance] Cpt.op
def AllG (P : ∀ (κ : Type) [Field κ] (X Z : SmallScheme₂) (ω : Coc X) (a : Z ⟶ X) (h : Z ⟶ Sp κ) (k M : ℕ)
    (s : Fin M → LocalSectionFamily₂ ω a) (r : ∀ i, Fin M → Γ(Z, ω.nz a (s i))), (∀ i, Finset Γ(Z, ω.nz a (s i))) → Prop) : Prop :=
  ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (X Z : SmallScheme₂) [IsQuasiCompactSeparated Z] (ω : Coc X) (a : Z ⟶ X) [IsAffineHom a] (h : Z ⟶ Sp κ)
    [LocallyOfFiniteType h] (k M : ℕ) (s : Fin M → LocalSectionFamily₂ ω a) (r : ∀ i, Fin M → Γ(Z, ω.nz a (s i)))
    (G : ∀ i, Finset Γ(Z, ω.nz a (s i))), Good ω a h k M s r G → P κ X Z ω a h k M s r G
def ProjectiveNormalisationExists : Prop := AllG fun _ _ _ _ ω a h _ _ s r _ => Nonempty (Cpt h (fun i => ω.nz a (s i)) r)
def SectionRatiosExistUnique : Prop := ∀ (X Z : SmallScheme₂) (ω : Coc X) (a : Z ⟶ X) (k e : ℕ) (s t : LocalSectionFamily₂ ω a), ω.Sec a k s →
  ω.Sec a (k * e) t → (∃! r, IsRat ω a s t e r) ∧ ∀ r, IsRat ω a s t e r → Z.basicOpen r = ω.nz a s ⊓ ω.nz a t
def NonvanishingLocusIsAffine : Prop := AllG fun _ _ _ Z ω a h k _ s r _ => ∀ (C : Cpt h (fun i => ω.nz a (s i)) r) (m : ℕ) (t : LocalSectionFamily₂ ω a),
  0 < m → ω.Sec a m t → ∃ (V : C.Zb.Opens) (η : ∀ i, Γ(Z, ω.nz a (s i))), IsAffineOpen V ∧ C.j ⁻¹ᵁ V = ω.nz a t ∧
    (∀ i, IsRat ω a (s i) (fun c => t c ^ k) m (η i)) ∧
    ∀ i (u : Γ(C.Zb, C.Ub i)), C.j.appLE _ _ (C.pre i).ge u = η i → C.Zb.basicOpen u = V ⊓ C.Ub i
def ATr : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (Z : SmallScheme₂) [IsQuasiCompactSeparated Z] (h : Z ⟶ Sp κ) (n M : ℕ)
  [SmoothOfRelativeDimension n h] (U : Fin M → Z.Opens) (r : ∀ i, Fin M → Γ(Z, U i)) (C : Cpt h U r)
  (V : C.Zb.Opens), EtaleCohomologyTheory.TrLe C.hb V n
def HypCore (l : ℕ) {κ A : Type} [Field κ] [CommRing A] (I : Ideal A) (h : A) (χ : A →+* κ) : Prop :=
  ∃ (a₁ a₂ : A) (B : Type) (_ : CommRing B) (p₂ : A →+* B) (b : B) (p₁ : A →+* Localization.Away b)
    (z : Localization.Away b →+* κ) (Γ : Type) (_ : Group Γ) (_ : Finite Γ) (C : SmallScheme₂) (q : C ⟶ Sp B) (σ : Γ → (C ⟶ C)),
    a₁ ∈ I ∧ a₂ ∈ I ∧ IsSMulRegular A a₁ ∧ IsSMulRegular (A ⧸ Ideal.span {a₁}) a₂ ∧
    p₂.Finite ∧ p₁.Etale ∧ z.comp p₁ = (z.comp (algebraMap B _)).comp p₂ ∧ z.comp p₁ = χ ∧
    (∀ a ∈ I, EtaleDuality.IsIntegralOverIdealPow (I.map p₁) 2 (algebraMap B _ (p₂ a))) ∧
    I.map p₁ ≤ (I.map ((algebraMap B (Localization.Away b)).comp p₂)).radical ∧
    Associated (algebraMap B _ (p₂ h)) (p₁ h) ∧ ¬ l ∣ Nat.card Γ ∧
    Set.range q = (PrimeSpectrum.zeroLocus (I.map p₂))ᶜ ∧ (∀ γ, σ γ ≫ q ≫ specMapOfRingHom₂ p₂ = q ≫ specMapOfRingHom₂ p₂) ∧
    σ 1 = 𝟙 C ∧ (∀ γ γ', σ (γ * γ') = σ γ' ≫ σ γ) ∧
    (∀ (y : GPt C) (y' : Sp y.Ω ⟶ C), y' ≫ q ≫ specMapOfRingHom₂ p₂ = y.x ≫ q ≫ specMapOfRingHom₂ p₂ → ∃! γ, y.x ≫ σ γ = y') ∧
    ∀ W : (Sp A).Opens, (W : Set (Sp A)) = (PrimeSpectrum.zeroLocus I)ᶜ →
      Etale (specMapOfRingHom₂ p₂ ∣_ W) ∧ Etale ((q ≫ specMapOfRingHom₂ p₂) ∣_ W) ∧ IsFinite ((q ≫ specMapOfRingHom₂ p₂) ∣_ W)
def AChart : Prop := AllG fun κ _ _ Z ω a h _ _ s r G => ∀ (l : ℕ) (C : Cpt h (fun i => ω.nz a (s i)) r)
  (V : C.Zb.Opens) (η : ∀ i, Γ(Z, ω.nz a (s i))),
  (∀ i (u : Γ(C.Zb, C.Ub i)), C.j.appLE _ _ (C.pre i).ge u = η i → C.Zb.basicOpen u = V ⊓ C.Ub i) →
  (∀ i (χ : Γ(Z, ω.nz a (s i)) →+* κ), χ.comp (sectionsStructureHom h _) = RingHom.id κ → (∀ g ∈ G i, χ g = 0) →
    ∃ e : ℕ, 0 < e ∧ HypCore l (Ideal.span (G i : Set Γ(Z, ω.nz a (s i)))) (η i ^ e) χ) →
  ∀ x : Sp κ ⟶ C.Zb, x ≫ C.hb = 𝟙 _ → x (IsLocalRing.closedPoint κ) ∉ Set.range C.j →
    EtaleDuality.CorrespondenceFixedPointHypothesis l (Set.range C.j)ᶜ (V : Set C.Zb)ᶜ x
def IsAffineBasicOpenCover {Z : SmallScheme₂} (U : Z.Opens) (G : Finset Γ(Z, U)) : Prop :=
  (∀ g ∈ G, IsAffineOpen (Z.basicOpen g)) ∧ (⨆ g ∈ G, Z.basicOpen g) = U
def GaloisCoverSectionInvariants : Prop := ∀ (Z Y : SmallScheme₂) [IsQuasiCompactSeparated Z] (p : Y ⟶ Z) [IsFinite p] [Etale p] [Surjective p] (Δ : Type) [Group Δ]
  [Finite Δ] (σ : Δ → (Y ⟶ Y)) (hσ : IsGal p σ) (U : Z.Opens), Function.Injective (p.app U) ∧
  (∀ y : Γ(Y, p ⁻¹ᵁ U), (∀ δ, (σ δ).appLE (p ⁻¹ᵁ U) (p ⁻¹ᵁ U) (by rw [← Scheme.Hom.comp_preimage, hσ.ovr]) y = y) →
    ∃ x, p.app U x = y) ∧
  ∀ G : Finset Γ(Z, U), IsAffineBasicOpenCover U G → IsNoetherianRing Γ(Z, U) → (p.app U).hom.Finite
structure IsAct {Δ E : Type} [Group Δ] [CommRing E] (H : Subgroup Δ) (a : Δ → E →+* E) : Prop where
  one : a 1 = RingHom.id E
  mul : ∀ δ ∈ H, ∀ δ' ∈ H, a (δ * δ') = (a δ').comp (a δ)
def invariantSubring₂ {Δ E : Type} [Group Δ] [CommRing E] (H : Subgroup Δ) (a : Δ → E →+* E) : Subring E :=
  ⨅ δ ∈ H, (a δ).eqLocus (RingHom.id E)
def REt : Prop := ∀ (Δ A E κ : Type) [Group Δ] [Finite Δ] [CommRing A] [CommRing E] [Field κ] (H : Subgroup Δ)
  (a : Δ → E →+* E) (p : A →+* E) (p' : A →+* invariantSubring₂ H a) (d : E →+* κ) (k : κ →+* A),
  (d.comp p).comp k = RingHom.id κ → IsAct ⊤ a → Function.Injective p →
  p.range = invariantSubring₂ ⊤ a → (invariantSubring₂ H a).subtype.comp p' = p → (∀ δ, δ ∉ H → d.comp (a δ) ≠ d) →
  ∃ e : invariantSubring₂ H a, d e ≠ 0 ∧ ((algebraMap (invariantSubring₂ H a) (Localization.Away e)).comp p').Etale
def FreeActionEtaleOverInvariants : Prop := ∀ (Δ E : Type) [Group Δ] [Finite Δ] [CommRing E] (H : Subgroup Δ) (a : Δ → E →+* E), IsAct H a →
  (∀ δ ∈ H, δ ≠ 1 → Ideal.span (Set.range fun y => a δ y - y) = ⊤) → (invariantSubring₂ H a).subtype.Etale
def EtaleDescentForRings : Prop := ∀ (A B C : Type) [CommRing A] [CommRing B] [CommRing C] (p : A →+* B) (q : B →+* C),
  p.FinitePresentation → q.Etale → Function.Surjective (PrimeSpectrum.comap q) → (q.comp p).Etale → p.Etale
def InvariantLocalisationRingProperties : Prop := ∀ (Δ A E₁ E₂ C κ : Type) [Group Δ] [Finite Δ] [CommRing A] [CommRing E₁] [CommRing E₂]
  [CommRing C] [Field κ] (H : Subgroup Δ) (a₁ : Δ → E₁ →+* E₁) (a₂ : Δ → E₂ →+* E₂) (aC : Δ → C →+* C)
  (p₁ : A →+* E₁) (p₂ : A →+* E₂) (p₂' : A →+* invariantSubring₂ H a₂) [Algebra E₁ C] [Algebra E₂ C] (b₁ : E₁) (b₂ : E₂)
  [IsLocalization.Away b₁ C] [IsLocalization.Away b₂ C] (d : C →+* κ) (I : Ideal A) (η : A) (β u : C)
  (k : κ →+* A), ((d.comp (algebraMap E₁ C)).comp p₁).comp k = RingHom.id κ → IsAct ⊤ a₁ → IsAct H a₂ → IsAct H aC → b₁ ∈ invariantSubring₂ H a₁ → b₂ ∈ invariantSubring₂ H a₂ →
  (∀ δ ∈ H, (aC δ).comp (algebraMap E₁ C) = (algebraMap E₁ C).comp (a₁ δ)) →
  (∀ δ ∈ H, (aC δ).comp (algebraMap E₂ C) = (algebraMap E₂ C).comp (a₂ δ)) →
  Function.Injective p₁ → p₁.range = invariantSubring₂ ⊤ a₁ → (invariantSubring₂ H a₂).subtype.comp p₂' = p₂ →
  (∀ δ, δ ∉ H → (d.comp (algebraMap E₁ C)).comp (a₁ δ) ≠ d.comp (algebraMap E₁ C)) →
  (d.comp (algebraMap E₁ C)).comp p₁ = (d.comp (algebraMap E₂ C)).comp p₂ → d β ≠ 0 →
  (∀ x ∈ I, EtaleDuality.IsIntegralOverIdealPow (I.map ((algebraMap E₁ C).comp p₁)) 2 (β * algebraMap E₂ C (p₂ x))) →
  I.map ((algebraMap E₁ C).comp p₁) ≤ (I.map ((algebraMap E₂ C).comp p₂)).radical →
  IsUnit u → algebraMap E₁ C (p₁ η) = u * algebraMap E₂ C (p₂ η) →
  ∃ (b : invariantSubring₂ H a₂) (p : A →+* Localization.Away b) (z : Localization.Away b →+* κ), p.Etale ∧
    z.comp p = (z.comp (algebraMap _ _)).comp p₂' ∧ z.comp p = (d.comp (algebraMap E₁ C)).comp p₁ ∧
    (∀ x ∈ I, EtaleDuality.IsIntegralOverIdealPow (I.map p) 2 (algebraMap _ _ (p₂' x))) ∧
    I.map p ≤ (I.map ((algebraMap _ (Localization.Away b)).comp p₂')).radical ∧
    Associated (algebraMap _ _ (p₂' (η ^ Nat.card H))) (p (η ^ Nat.card H))
def actionOnPreimageSections {Y Z : SmallScheme₂} (q : Y ⟶ Z) (U : Z.Opens) {Δ : Type} (σ : Δ → (Y ⟶ Y)) (δ : Δ) :
    Γ(Y, q ⁻¹ᵁ U) →+* Γ(Y, q ⁻¹ᵁ U) :=
  open Classical in if e : q ⁻¹ᵁ U ≤ σ δ ⁻¹ᵁ (q ⁻¹ᵁ U) then ((σ δ).appLE _ _ e).hom else RingHom.id _
def InvariantSectionsSchemeProperties : Prop := ∀ (Z Y Y' : SmallScheme₂) [IsQuasiCompactSeparated Z] (q₁ q₂ : Y ⟶ Z) [IsFinite q₁] [Etale q₁] [Surjective q₁] [IsFinite q₂]
  [Etale q₂] [Surjective q₂] (q : Y' ⟶ Y) [IsFinite q] [Etale q] [Surjective q] (Δ Γ : Type) [Group Δ] [Finite Δ]
  [Group Γ] [Finite Γ] (σ : Δ → (Y ⟶ Y)) (σ' : Γ → (Y' ⟶ Y')) (H : Subgroup Δ) (U : Z.Opens) (G : Finset Γ(Z, U))
  (p : Γ(Z, U) →+* invariantSubring₂ H (actionOnPreimageSections q₂ U σ)), IsGal q₁ σ → IsGal (q ≫ q₂) σ' → (∀ δ ∈ H, σ δ ≫ q₂ = q₂) → IsAffineBasicOpenCover U G →
  IsNoetherianRing Γ(Z, U) → (invariantSubring₂ H (actionOnPreimageSections q₂ U σ)).subtype.comp p = (q₂.app U).hom →
  p.Finite ∧ ∃ (C : SmallScheme₂) (Q : C ⟶ Sp (invariantSubring₂ H (actionOnPreimageSections q₂ U σ))) (τ : Γ → (C ⟶ C)),
    Set.range Q = (PrimeSpectrum.zeroLocus ((Ideal.span (G : Set Γ(Z, U))).map p))ᶜ ∧
    (∀ γ, τ γ ≫ Q ≫ specMapOfRingHom₂ p = Q ≫ specMapOfRingHom₂ p) ∧ τ 1 = 𝟙 C ∧ (∀ γ γ', τ (γ * γ') = τ γ' ≫ τ γ) ∧
    (∀ (y : GPt C) (y' : Sp y.Ω ⟶ C), y' ≫ Q ≫ specMapOfRingHom₂ p = y.x ≫ Q ≫ specMapOfRingHom₂ p → ∃! γ, y.x ≫ τ γ = y') ∧
    ∀ W : (Sp Γ(Z, U)).Opens, (W : Set (Sp Γ(Z, U))) = (PrimeSpectrum.zeroLocus (Ideal.span (G : Set Γ(Z, U))))ᶜ →
      Etale (specMapOfRingHom₂ p ∣_ W) ∧ Etale ((Q ≫ specMapOfRingHom₂ p) ∣_ W) ∧ IsFinite ((Q ≫ specMapOfRingHom₂ p) ∣_ W)
def GaloisDataBaseChange : Prop := ForAllCorrespondenceData fun _ R _ X f _ _ c => ∀ (x) (A : Type) [CommRing A] (ρ : R →+* A) (Z : SmallScheme₂) (h : Z ⟶ Sp A)
  (a : Z ⟶ X) (y : CorrespondenceBaseChange₃ (c x) ρ h a), IsPullback a h f (specMapOfRingHom₂ ρ) →
  IsPullback y.b y.q₁ (c x).p₁ a ∧ IsPullback y.b y.q₂ (c x).p₂ a ∧ IsGal y.q₁ y.σ ∧
  (∀ δ ∈ (c x).Δ', y.σ δ ≫ y.q₂ = y.q₂) ∧ ∃ (Y' : SmallScheme₂) (q : Y' ⟶ y.Y) (σ' : (c x).Γ → (Y' ⟶ Y')),
    IsFinite q ∧ Etale q ∧ Surjective q ∧ IsGal (q ≫ y.q₂) σ'
def InvariantNeighbourhoodExists : Prop := ∀ (Z Y : SmallScheme₂) [IsQuasiCompactSeparated Y] (q₁ q₂ : Y ⟶ Z) (Δ : Type) [Group Δ] [Finite Δ] (σ : Δ → (Y ⟶ Y))
  (H : Subgroup Δ) (U : Z.Opens) (κ : Type) [Field κ] (V : Y.Opens) (β₁ : Γ(Y, q₁ ⁻¹ᵁ U)) (β₂ : Γ(Y, q₂ ⁻¹ᵁ U))
  (l₁ : V ≤ q₁ ⁻¹ᵁ U) (l₂ : V ≤ q₂ ⁻¹ᵁ U) (χ : Γ(Y, V) →+* κ), IsCompact (q₁ ⁻¹ᵁ U : Set Y) → IsCompact (q₂ ⁻¹ᵁ U : Set Y) →
  σ 1 = 𝟙 Y → (∀ δ δ', σ (δ * δ') = σ δ' ≫ σ δ) → (∀ δ, σ δ ≫ q₁ = q₁) → (∀ δ ∈ H, σ δ ≫ q₂ = q₂) →
  Y.basicOpen β₁ = V → Y.basicOpen β₂ = V →
  ∃ (V' : Y.Opens) (m₁ : V' ≤ q₁ ⁻¹ᵁ U) (m₂ : V' ≤ q₂ ⁻¹ᵁ U) (b₁ : Γ(Y, q₁ ⁻¹ᵁ U)) (b₂ : Γ(Y, q₂ ⁻¹ᵁ U))
    (d : Γ(Y, V') →+* κ), b₁ ∈ invariantSubring₂ H (actionOnPreimageSections q₁ U σ) ∧ b₂ ∈ invariantSubring₂ H (actionOnPreimageSections q₂ U σ) ∧ Y.basicOpen b₁ = V' ∧
    Y.basicOpen b₂ = V' ∧ (∀ t, d (restrictSection₂ m₁ t) = χ (restrictSection₂ l₁ t)) ∧ (∀ t, d (restrictSection₂ m₂ t) = χ (restrictSection₂ l₂ t))
def SAssoc : Prop := ForAllCorrespondenceData fun _ R _ X f ω _ c => ∀ (x) (κ : Type) [Field κ] (ρ : R →+* κ) (Z : SmallScheme₂) (h : Z ⟶ Sp κ)
  (a : Z ⟶ X) (y : CorrespondenceBaseChange₃ (c x) ρ h a) (k m : ℕ) (s t : LocalSectionFamily₂ ω a) (η : Γ(Z, ω.nz a s)) (V : y.Y.Opens)
  (m₁ : V ≤ y.q₁ ⁻¹ᵁ ω.nz a s) (m₂ : V ≤ y.q₂ ⁻¹ᵁ ω.nz a s), IsPullback a h f (specMapOfRingHom₂ ρ) → ω.Sec a k s → ω.Sec a m t →
  (c x).Compat h a m t → IsRat ω a s (fun i => t i ^ k) m η →
  ∃ u : Γ(y.Y, V), IsUnit u ∧ y.q₁.appLE _ V m₁ η = u * y.q₂.appLE _ V m₂ η
def ACore : Prop := ForAllCorrespondenceData fun l R _ X f ω _ c => ∀ (κ : Type) [Field κ] (ρ : R →+* κ) (Z : SmallScheme₂) (h : Z ⟶ Sp κ)
  (a : Z ⟶ X) (k m : ℕ) (s t : LocalSectionFamily₂ ω a) (η : Γ(Z, ω.nz a s)) (G : Finset Γ(Z, ω.nz a s)),
  IsPullback a h f (specMapOfRingHom₂ ρ) → ω.Sec a k s → ω.Sec a m t → (∀ x, (c x).Compat h a m t) →
  IsRat ω a s (fun i => t i ^ k) m η → IsAffineBasicOpenCover _ G → IsNoetherianRing Γ(Z, ω.nz a s) → Contr c ρ h a _ G →
  ∀ χ : Γ(Z, ω.nz a s) →+* κ, χ.comp (sectionsStructureHom h _) = RingHom.id κ → (∀ g ∈ G, χ g = 0) →
    ∃ e : ℕ, 0 < e ∧ HypCore l (Ideal.span (G : Set Γ(Z, ω.nz a s))) (η ^ e) χ
def Cmp : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (X : SmallScheme₂) (f : X ⟶ Sp R), UnitaryShimuraModels.IsFiniteOverQuasiProjective f →
  LocallyOfFiniteType f → ∃ (Xb : SmallScheme₂) (fb : Xb ⟶ Sp R) (j : X ⟶ Xb), IsOpenImmersion j ∧ EtaleCohomologyTheory.IsProj fb ∧ j ≫ fb = f
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace GaloisDataOnFibre
theorem isGal_pull {X Y Z W : SmallScheme₂} {p : Y ⟶ X} {a : Z ⟶ X} {q : W ⟶ Z} {b : W ⟶ Y} (P : IsPullback b q p a)
    {Δ : Type} [Group Δ] {σ : Δ → (Y ⟶ Y)} (hG : IsGal p σ) (τ : Δ → (W ⟶ W))
    (τb : ∀ δ, τ δ ≫ b = b ≫ σ δ) (τq : ∀ δ, τ δ ≫ q = q) : IsGal q τ where
  ovr := τq
  one := P.hom_ext (by rw [τb, hG.one]; simp) (by rw [τq]; simp)
  mul δ δ' := P.hom_ext (by
      rw [τb, hG.mul, Category.assoc, τb, ← Category.assoc (τ δ'), τb, Category.assoc])
    (by rw [τq, Category.assoc, τq, τq])
  tors y y' h := by
    have e : (y' ≫ b) ≫ p = (y.map b).x ≫ p := by
      change (y' ≫ b) ≫ p = (y.x ≫ b) ≫ p
      rw [Category.assoc, Category.assoc, P.w, ← Category.assoc, h, Category.assoc]
    obtain ⟨δ, hδ, hu⟩ := hG.tors (y.map b) (y' ≫ b) e
    have hδ' : (y.x ≫ b) ≫ σ δ = y' ≫ b := hδ
    refine ⟨δ, P.hom_ext ?_ ?_, fun δ' hd => hu δ' ?_⟩
    · rw [Category.assoc, τb, ← Category.assoc, hδ']
    · rw [Category.assoc, τq, h]
    · have hd' : y.x ≫ τ δ' = y' := hd
      change (y.x ≫ b) ≫ σ δ' = y' ≫ b
      rw [← hd', Category.assoc, Category.assoc, τb]
variable {l : ℕ} {R A : Type} [CommRing R] [CommRing A] {X Z : SmallScheme₂} {f : X ⟶ Sp R} {ω : Coc X}
  {c : Cor l f ω} {ρ : R →+* A} {h : Z ⟶ Sp A} {a : Z ⟶ X}
theorem sq_one (y : CorrespondenceBaseChange₃ c ρ h a) (ha : IsPullback a h f (specMapOfRingHom₂ ρ)) : IsPullback y.b y.q₁ c.p₁ a :=
  IsPullback.of_bot (by rw [y.q₁h]; exact y.sq) y.q₁a.symm ha
theorem sq_two (y : CorrespondenceBaseChange₃ c ρ h a) (ha : IsPullback a h f (specMapOfRingHom₂ ρ)) : IsPullback y.b y.q₂ c.p₂ a :=
  IsPullback.of_bot (by rw [y.q₂h, c.ov]; exact y.sq) y.q₂a.symm ha
theorem sig_g (y : CorrespondenceBaseChange₃ c ρ h a) (δ : c.Δ) : y.σ δ ≫ y.g = y.g := by
  rw [← y.q₁h, ← Category.assoc, y.σq]
theorem sig_two (y : CorrespondenceBaseChange₃ c ρ h a) (ha : IsPullback a h f (specMapOfRingHom₂ ρ)) (δ : c.Δ) (hδ : δ ∈ c.Δ') :
    y.σ δ ≫ y.q₂ = y.q₂ :=
  ha.hom_ext (by
      rw [Category.assoc, y.q₂a, ← Category.assoc, y.σb, Category.assoc, c.inv₂ δ hδ])
    (by rw [Category.assoc, y.q₂h, sig_g])
theorem cover_data (y : CorrespondenceBaseChange₃ c ρ h a) (ha : IsPullback a h f (specMapOfRingHom₂ ρ)) :
    ∃ (Y' : SmallScheme₂) (q : Y' ⟶ y.Y) (σ' : c.Γ → (Y' ⟶ Y')),
      IsFinite q ∧ Etale q ∧ Surjective q ∧ IsGal (q ≫ y.q₂) σ' := by
  have Q := IsPullback.of_hasPullback c.q y.b
  have QQ := Q.paste_vert (sq_two y ha)
  have w : ∀ γ, (pullback.fst c.q y.b ≫ c.σ' γ) ≫ c.q ≫ c.p₂ = (pullback.snd c.q y.b ≫ y.q₂) ≫ a := fun γ => by
    rw [Category.assoc, c.gal'.ovr, QQ.w]
  refine ⟨pullback c.q y.b, pullback.snd _ _, fun γ => QQ.lift _ _ (w γ),
    MorphismProperty.of_isPullback (P := @IsFinite) Q c.isFinite_q,
    MorphismProperty.of_isPullback (P := @Etale) Q c.etale_q₂,
    MorphismProperty.of_isPullback (P := @Surjective) Q c.surjective_q₂, ?_⟩
  exact isGal_pull QQ c.gal' _ (fun γ => QQ.lift_fst _ _ _) (fun γ => QQ.lift_snd _ _ _)
theorem specMap_comp_eq₈ {A₁ A₂ A₃ : Type} [CommRing A₁] [CommRing A₂] [CommRing A₃] (u : A₁ →+* A₂) (v : A₂ →+* A₃) :
    specMapOfRingHom₂ (v.comp u) = specMapOfRingHom₂ v ≫ specMapOfRingHom₂ u := Spec.map_comp (CommRingCat.ofHom u) (CommRingCat.ofHom v)
def baseCor (y : CorrespondenceBaseChange₃ c ρ h a) {A' : Type} [CommRing A'] (φ : A →+* A') {Z' : SmallScheme₂} (h' : Z' ⟶ Sp A') (e : Z' ⟶ Z)
    (sq : IsPullback e h' h (specMapOfRingHom₂ φ)) : CorrespondenceBaseChange₃ c (φ.comp ρ) h' (e ≫ a) where
  Y := pullback y.g (specMapOfRingHom₂ φ)
  g := pullback.snd _ _
  b := pullback.fst _ _ ≫ y.b
  sq := by
    rw [specMap_comp_eq₈]
    exact (IsPullback.of_hasPullback y.g (specMapOfRingHom₂ φ)).paste_horiz y.sq
  q₁ := sq.lift (pullback.fst _ _ ≫ y.q₁) (pullback.snd _ _) (by rw [Category.assoc, y.q₁h, pullback.condition])
  q₂ := sq.lift (pullback.fst _ _ ≫ y.q₂) (pullback.snd _ _) (by rw [Category.assoc, y.q₂h, pullback.condition])
  q₁a := by rw [← Category.assoc, sq.lift_fst, Category.assoc, y.q₁a, Category.assoc]
  q₂a := by rw [← Category.assoc, sq.lift_fst, Category.assoc, y.q₂a, Category.assoc]
  q₁h := sq.lift_snd _ _ _
  q₂h := sq.lift_snd _ _ _
  σ δ := pullback.lift (pullback.fst _ _ ≫ y.σ δ) (pullback.snd _ _)
    (by rw [Category.assoc, sig_g, pullback.condition])
  σb δ := by
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, y.σb, Category.assoc]
  σq δ := sq.hom_ext
    (by rw [Category.assoc, sq.lift_fst, ← Category.assoc, pullback.lift_fst, Category.assoc, y.σq])
    (by rw [Category.assoc, sq.lift_snd, pullback.lift_snd])
end GaloisDataOnFibre
open GaloisDataOnFibre in
theorem galoisDataBaseChange_holds : GaloisDataBaseChange := by
  intro l n R _ X _ f _ ω 𝒞 c x A _ ρ Z h a y ha
  exact ⟨sq_one y ha, sq_two y ha, isGal_pull (sq_one y ha) (c x).gal y.σ y.σb y.σq, sig_two y ha, cover_data y ha⟩
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace GaloisDataOnFibre
section pull
variable {X Z Z' : SmallScheme₂} {ω : Coc X} {a : Z ⟶ X}
def pullbackSectionFamily (e : Z' ⟶ Z) (s : LocalSectionFamily₂ ω a) : LocalSectionFamily₂ ω (e ≫ a) := fun j => e.app (a ⁻¹ᵁ ω.U j) (s j)
def IsRatV (ω : Coc X) (a : Z ⟶ X) (V : Z.Opens) (s t : LocalSectionFamily₂ ω a) (n : ℕ) (r : Γ(Z, V)) : Prop := ∀ i,
  restrictSection₂ (inf_le_left : a ⁻¹ᵁ ω.U i ⊓ V ≤ _) (t i) = restrictSection₂ inf_le_right r * restrictSection₂ inf_le_left (s i) ^ n
theorem res_pull (e : Z' ⟶ Z) {U V : Z.Opens} (i : V ≤ U) (x : Γ(Z, U)) :
    restrictSection₂ (e.preimage_mono i) (e.app U x) = e.app V (restrictSection₂ i x) :=
  (ConcreteCategory.congr_hom (e.naturality (homOfLE i).op) x).symm
theorem nz_pull (e : Z' ⟶ Z) (s : LocalSectionFamily₂ ω a) : ω.nz (e ≫ a) (pullbackSectionFamily e s) = e ⁻¹ᵁ ω.nz a s := by
  simp only [Coc.nz, pullbackSectionFamily, Scheme.Hom.preimage_iSup, Scheme.preimage_basicOpen]
  rfl
theorem sec_pull (e : Z' ⟶ Z) {k : ℕ} {s : LocalSectionFamily₂ ω a} (hs : ω.Sec a k s) : ω.Sec (e ≫ a) k (pullbackSectionFamily e s) := by
  intro i j
  have := congrArg (e.app _) (hs i j)
  rw [map_mul, map_pow, ← res_pull e, ← res_pull e] at this
  exact this
theorem rat_pull (e : Z' ⟶ Z) {V : Z.Opens} {s t : LocalSectionFamily₂ ω a} {n : ℕ} {r : Γ(Z, V)} (hr : IsRatV ω a V s t n r) :
    IsRatV ω (e ≫ a) (e ⁻¹ᵁ V) (pullbackSectionFamily e s) (pullbackSectionFamily e t) n (e.app V r) := by
  intro i
  have := congrArg (e.app _) (hr i)
  rw [map_mul, map_pow, ← res_pull e, ← res_pull e, ← res_pull e] at this
  exact this
end pull
variable {l : ℕ} {R : Type} [CommRing R] {X : SmallScheme₂} {f : X ⟶ Sp R} {ω : Coc X} {𝒞 : Type}
theorem fibOK_of_basicOpen_eq (c : 𝒞 → Cor l f ω) {A : Type} [CommRing A] (ρ : R →+* A) {Z : SmallScheme₂} (h : Z ⟶ Sp A) (a : Z ⟶ X)
    (k M : ℕ) (s : Fin M → LocalSectionFamily₂ ω a) (V : Fin M → Z.Opens) (hV : ∀ i, V i = ω.nz a (s i))
    (r : ∀ i, Fin M → Γ(Z, V i)) (G : ∀ i, Finset Γ(Z, V i)) (pos : 0 < k) (sec : ∀ i, ω.Sec a k (s i))
    (rat : ∀ i j, IsRatV ω a (V i) (s i) (s j) 1 (r i j)) (cov : ⨆ i, V i = ⊤)
    (fin : ∀ i, (MvPolynomial.eval₂Hom (sectionsStructureHom h (V i)) (r i)).Finite)
    (aff : ∀ i, ∀ g ∈ G i, IsAffineOpen (Z.basicOpen g)) (sup : ∀ i, ⨆ g ∈ G i, Z.basicOpen g = V i)
    (con : ∀ i, Contr c ρ h a (V i) (G i)) : FibreCompactificationProperty c ρ h a := by
  obtain rfl : V = fun i => ω.nz a (s i) := funext hV
  exact ⟨k, M, s, r, G, ⟨pos, sec, rat, cov, fin, aff, sup⟩, con⟩
variable {c : 𝒞 → Cor l f ω} {S : Type} [CommRing S] {ρ : R →+* S} {Z : SmallScheme₂} {h : Z ⟶ Sp S} {a : Z ⟶ X}
theorem fibreCompactificationProperty_of_fibre {m : FibreModelData c ρ h a} {A : Type} [CommRing A] {φ : S →+* A} {Z' : SmallScheme₂} {h' : Z' ⟶ Sp A} {e : Z' ⟶ Z}
    (F : m.Fib φ h' e) (H : F.BaseChangedFibreProperties) : FibreCompactificationProperty c (φ.comp ρ) h' (e ≫ a) :=
  fibOK_of_basicOpen_eq c _ h' _ m.k m.M (fun i => pullbackSectionFamily e (m.s i)) (fun i => e ⁻¹ᵁ m.U i) (fun i => (nz_pull e _).symm)
    (fun i j => e.app (m.U i) (m.r i j)) (fun i => m.G' e i) m.pos (fun i => sec_pull e (m.sec i))
    (fun i j => rat_pull e (m.rat i j)) H.cov H.fin H.aff H.sup (fun i => by
      obtain ⟨d, hd⟩ := H.loc i
      exact ⟨m.N i, m.fin i, m.x i, F.y i, d, hd.2⟩)
def fibOf (m : FibreModelData c ρ h a) {A : Type} [CommRing A] (φ : S →+* A) {Z' : SmallScheme₂} (h' : Z' ⟶ Sp A) (e : Z' ⟶ Z)
    (sq : IsPullback e h' h (specMapOfRingHom₂ φ)) : m.Fib φ h' e where
  sq := sq
  y i ν := baseCor (m.y i ν) φ h' e sq
  eY _ _ := pullback.fst _ _
  sqY _ _ := IsPullback.of_hasPullback _ _
  fibreIso_comp_base _ _ := rfl
  eY₁ _ _ := (sq.lift_fst _ _ _).symm
  eY₂ _ _ := (sq.lift_fst _ _ _).symm
  eYσ _ _ _ := (pullback.lift_fst _ _ _).symm
end GaloisDataOnFibre
open GaloisDataOnFibre in
theorem spreading_to_fibre_holds : SpreadFibreProperty := by
  intro l n R _ X _ f _ ω 𝒞 c S A _ _ ρ φ Z Z' h a h' e m _ he
  exact ⟨⟨fibOf m φ h' e he⟩, fun F H => fibreCompactificationProperty_of_fibre F H⟩
end UniformisedCompactification
end
end
section
open Polynomial Finset
set_option linter.style.haveILetI false
noncomputable section
namespace UniformisedCompactification.InvariantRingLocalisation
open EtaleDuality EtaleDuality.IntegralClosureOfIdeal EtaleDuality.IntegralDependenceIteration

structure LA {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (r : R) : Prop where
  unit : IsUnit (f r)
  surj : ∀ t : S, ∃ (x : R) (n : ℕ), t * f r ^ n = f x
  ker : ∀ x : R, f x = 0 → ∃ n : ℕ, r ^ n * x = 0

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

theorem LA.of_away [Algebra R S] (r : R) [IsLocalization.Away r S] : LA (algebraMap R S) r := by
  refine ⟨IsLocalization.Away.algebraMap_isUnit r, fun t => ?_, fun x hx => ?_⟩
  · obtain ⟨n, a, h⟩ := IsLocalization.Away.surj r t
    exact ⟨a, n, h⟩
  · obtain ⟨⟨_, n, rfl⟩, h⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers r) S x).1 hx
    exact ⟨n, h⟩

theorem LA.away {f : R →+* S} {r : R} (h : LA f r) : @IsLocalization.Away R _ r S _ f.toAlgebra := by
  letI := f.toAlgebra
  refine IsLocalization.Away.mk r h.unit (fun t => ?_) (fun x y hxy => ?_)
  · obtain ⟨x, n, e⟩ := h.surj t
    exact ⟨n, x, e⟩
  · obtain ⟨n, hn⟩ := h.ker (x - y) (by rw [map_sub, sub_eq_zero]; exact hxy)
    exact ⟨n, by linear_combination hn⟩

theorem LA.comp {f : R →+* S} {g : S →+* T} {r s : R} (hf : LA f r) (hg : LA g (f s)) :
    LA (g.comp f) (r * s) := by
  refine ⟨?_, fun t => ?_, fun x hx => ?_⟩
  · simp only [RingHom.comp_apply, map_mul]
    exact (hf.unit.map g).mul hg.unit
  · obtain ⟨y, n, hy⟩ := hg.surj t
    obtain ⟨x, m, hx⟩ := hf.surj y
    refine ⟨x * s ^ m * r ^ n, n + m, ?_⟩
    simp only [RingHom.comp_apply, map_mul, map_pow, mul_pow, ← hx, ← hy, pow_add]
    ring
  · obtain ⟨n, hn⟩ := hg.ker (f x) hx
    obtain ⟨m, hm⟩ := hf.ker (s ^ n * x) (by simpa using hn)
    exact ⟨n + m, by rw [mul_pow, pow_add, pow_add]; linear_combination (r ^ n * s ^ m) * hm⟩

theorem LA.cancel {f : R →+* S} {g : S →+* T} {r s : R} (hf : LA f r) (hg : LA (g.comp f) (r * s)) :
    LA g (f s) := by
  have hu : IsUnit (f r) := hf.unit
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  refine ⟨?_, fun t => ?_, fun y hy => ?_⟩
  · have := hg.unit
    simp only [RingHom.comp_apply, map_mul] at this
    exact isUnit_of_mul_isUnit_right this
  · obtain ⟨x, n, hx⟩ := hg.surj t
    simp only [RingHom.comp_apply, map_mul, mul_pow] at hx
    refine ⟨f x * v ^ n, n, ?_⟩
    have e : g (f r) ^ n * g v ^ n = 1 := by rw [← mul_pow, ← map_mul, hv, map_one, one_pow]
    rw [map_mul, ← hx, map_pow]
    linear_combination (-(t * g (f s) ^ n)) * e
  · obtain ⟨x, m, hx⟩ := hf.surj y
    have h0 : g (f x) = 0 := by rw [← hx, map_mul, hy, zero_mul]
    obtain ⟨n, hn⟩ := hg.ker x h0
    refine ⟨n, ?_⟩
    have h1 := congrArg f hn
    simp only [map_mul, map_pow, mul_pow, map_zero, ← hx] at h1
    have e : f r ^ (n + m) * v ^ (n + m) = 1 := by rw [← mul_pow, hv, one_pow]
    have e2 : f s ^ n * y = (f s ^ n * y) * (f r ^ (n + m) * v ^ (n + m)) := by rw [e, mul_one]
    rw [e2, pow_add]
    linear_combination (v ^ (n + m)) * h1

theorem LA.mul_unit {g : S →+* T} {w u : S} (h : LA g w) (hu : IsUnit u) : LA g (w * u) := by
  refine ⟨?_, fun t => ?_, fun x hx => ?_⟩
  · rw [map_mul]; exact h.unit.mul (hu.map g)
  · obtain ⟨y, n, hy⟩ := h.surj t
    exact ⟨y * u ^ n, n, by simp only [map_mul, map_pow, mul_pow, ← hy]; ring⟩
  · obtain ⟨n, hn⟩ := h.ker x hx
    exact ⟨n, by rw [mul_pow]; linear_combination (u ^ n) * hn⟩

theorem LA.lift {f : R →+* S} {r : R} (h : LA f r) (k : R →+* T) (hk : IsUnit (k r)) :
    ∃ ψ : S →+* T, ψ.comp f = k := by
  letI := f.toAlgebra
  haveI := h.away
  exact ⟨IsLocalization.Away.lift r hk, IsLocalization.Away.lift_comp r hk⟩

theorem LA.etale {f : R →+* S} {r : R} (h : LA f r) : f.Etale := by
  letI := f.toAlgebra
  haveI := h.away
  exact Algebra.Etale.of_isLocalizationAway r

theorem desc (ι : R →+* S) (hi : Function.Injective ι) (hint : ι.IsIntegral) (J : Ideal R) (M : ℕ) (a : R)
    (h : IsIntegralOverIdealPow (J.map ι) M (ι a)) : IsIntegralOverIdealPow J M a := by
  let ιp : R[X] →+* S[X] := mapRingHom ι
  letI : Algebra (reesAlgebra J) S[X] := (ιp.comp (reesAlgebra J).val.toRingHom).toAlgebra
  have hal : ∀ f : reesAlgebra J, algebraMap (reesAlgebra J) S[X] f = (f : R[X]).map ι := fun _ => rfl
  have hC : ∀ s : S, IsIntegral (reesAlgebra J) (C s : S[X]) := by
    intro s
    obtain ⟨p, hp, e⟩ := hint s
    refine ⟨p.map (algebraMap R (reesAlgebra J)), hp.map _, ?_⟩
    rw [eval₂_map]
    have : (algebraMap (reesAlgebra J) S[X]).comp (algebraMap R (reesAlgebra J)) = C.comp ι := by
      ext r
      simp [hal]
    rw [this, ← hom_eval₂, e, map_zero]
  have hm : ∀ (i : ℕ), ∀ y ∈ (J ^ i).map ι, IsIntegral (reesAlgebra J) (monomial i y : S[X]) := by
    intro i y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      have := isIntegral_algebraMap (R := reesAlgebra J) (A := S[X])
        (x := ⟨monomial i g, reesAlgebra.monomial_mem.2 hg⟩)
      rw [hal] at this
      simpa using this
    | zero => simpa using isIntegral_zero
    | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
    | smul s x _ hx =>
      have := (hC s).mul hx
      rwa [C_mul_monomial] at this
  have key : ∀ f ∈ reesAlgebra (J.map ι), IsIntegral (reesAlgebra J) f := by
    intro f hf
    rw [f.as_sum_support]
    refine IsIntegral.sum _ fun i _ => hm i _ ?_
    rw [Ideal.map_pow]
    exact hf i
  let T' := integralClosure (reesAlgebra J) S[X]
  let E : reesAlgebra (J.map ι) →+* T' :=
    RingHom.codRestrict (reesAlgebra (J.map ι)).val.toRingHom T' fun f => key f.1 f.2
  have h1 : IsIntegral T' (monomial M (ι a) : S[X]) :=
    IsIntegral.map_of_comp_eq E (RingHom.id S[X]) rfl h
  have h2 : IsIntegral (reesAlgebra J) (monomial M (ι a) : S[X]) := isIntegral_trans (A := T') _ h1
  let F : R[X] →ₐ[reesAlgebra J] S[X] := { ιp with commutes' := fun _ => rfl }
  have hF : Function.Injective F := map_injective ι hi
  have e : F (monomial M a) = monomial M (ι a) := by
    change (monomial M a).map ι = _
    simp
  rw [← e] at h2
  exact (isIntegral_algHom_iff F hF).1 h2

theorem rad_desc (ι : R →+* S) (hi : Function.Injective ι) (hint : ι.IsIntegral) (K : Ideal R) (y : R)
    (h : ι y ∈ (K.map ι).radical) : y ∈ K.radical := by
  obtain ⟨n, hn⟩ := h
  have h1 : IsIntegralOverIdealPow (K.map ι) 1 (ι (y ^ n)) := of_mem (by simpa using hn)
  obtain ⟨m, hm⟩ := rad_int K 1 _ one_pos (desc ι hi hint K 1 _ h1)
  exact ⟨n * m, by rwa [pow_mul]⟩

end UniformisedCompactification.InvariantRingLocalisation
end
end
section
open Polynomial Finset
set_option linter.style.haveILetI false
noncomputable section
namespace UniformisedCompactification.InvariantRingLocalisation
open EtaleDuality EtaleDuality.IntegralClosureOfIdeal EtaleDuality.IntegralDependenceIteration

variable {Δ E F κ : Type} [Group Δ] [CommRing E] [CommRing F] [Field κ] {H : Subgroup Δ}
  {a : Δ → E →+* E} {aF : Δ → F →+* F}

theorem mem_invariantSubring {x : E} : x ∈ invariantSubring₂ H a ↔ ∀ δ ∈ H, a δ x = x := by
  simp [invariantSubring₂, Subring.mem_iInf, RingHom.mem_eqLocus]

theorem act_mul (h : IsAct H a) (δ γ : H) (x : E) : a γ (a δ x) = a ((δ * γ : H) : Δ) x := by
  rw [Subgroup.coe_mul, h.mul δ δ.2 γ γ.2]; rfl

def pol (a : Δ → E →+* E) (H : Subgroup Δ) [Fintype H] (x : E) : E[X] := ∏ δ : H, (X - C (a δ x))

theorem pol_monic [Fintype H] (x : E) : (pol a H x).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem pol_degree [Nontrivial E] [Fintype H] (x : E) : (pol a H x).natDegree = Fintype.card H := by
  rw [pol, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

theorem pol_root [Fintype H] (h : IsAct H a) (x : E) : (pol a H x).eval x = 0 := by
  rw [pol, eval_prod]
  refine Finset.prod_eq_zero (mem_univ (1 : H)) ?_
  simp [h.one]

theorem pol_inv [Fintype H] (h : IsAct H a) (x : E) (γ : H) (j : ℕ) :
    a γ ((pol a H x).coeff j) = (pol a H x).coeff j := by
  have : (pol a H x).map (a γ) = pol a H x := by
    simp only [pol, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    refine Fintype.prod_equiv (Equiv.mulRight γ) _ _ fun δ => ?_
    rw [act_mul h]; rfl
  conv_rhs => rw [← this]
  rw [coeff_map]

theorem coeff_mem [Fintype H] (h : IsAct H a) (x : E) (j : ℕ) : (pol a H x).coeff j ∈ invariantSubring₂ H a :=
  mem_invariantSubring.2 fun δ hδ => pol_inv h x ⟨δ, hδ⟩ j

theorem invariantSubring_isIntegral [Finite H] (h : IsAct H a) : (invariantSubring₂ H a).subtype.IsIntegral := by
  cases nonempty_fintype H
  intro x
  have hl : pol a H x ∈ Polynomial.lifts (invariantSubring₂ H a).subtype :=
    (lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, coeff_mem h x n⟩, rfl⟩
  obtain ⟨p, hp, -, hm⟩ := lifts_and_natDegree_eq_and_monic hl (pol_monic x)
  exact ⟨p, hm, by rw [← eval_map, hp, pol_root h]⟩

theorem exists_coeff [Finite H] (h : IsAct H a) (d : E →+* κ) (β : E) (hβ : d β ≠ 0) :
    ∃ c ∈ invariantSubring₂ H a, d c ≠ 0 ∧ c ∈ Ideal.span (Set.range fun δ : H => a δ β) := by
  cases nonempty_fintype H
  haveI : Nontrivial E := d.domain_nontrivial
  by_contra hc
  push Not at hc
  set J := Ideal.span (Set.range fun δ : H => a δ β) with hJ
  have hmap : (pol a H β).map (Ideal.Quotient.mk J) = X ^ Fintype.card H := by
    simp only [pol, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    have : ∀ δ : H, Ideal.Quotient.mk J (a δ β) = 0 := fun δ =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨δ, rfl⟩)
    simp [this]
  have hJc : ∀ j < Fintype.card H, (pol a H β).coeff j ∈ J := by
    intro j hj
    have := congrArg (fun q => q.coeff j) hmap
    simp only [coeff_map, coeff_X_pow, hj.ne, if_false] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this
  have hz : ∀ j < Fintype.card H, d ((pol a H β).coeff j) = 0 := by
    intro j hj
    by_contra hne
    exact hc _ (coeff_mem h β j) hne (hJc j hj)
  have e := congrArg (eval₂ d (d β)) (pol_monic (a := a) (H := H) β).as_sum
  rw [eval₂_at_apply, pol_root h, map_zero, eval₂_add, eval₂_pow, eval₂_X, eval₂_finsetSum,
    Finset.sum_eq_zero, add_zero, pol_degree] at e
  · exact hβ ((pow_eq_zero_iff Fintype.card_ne_zero).1 e.symm)
  · intro j hj
    rw [pol_degree] at hj
    simp [hz j (Finset.mem_range.1 hj)]

theorem int_orbit (K : Ideal E) (β y : E) (hK : ∀ δ : H, K.map (a δ) ≤ K) (hy : ∀ δ : H, a δ y = y)
    (hi : IsIntegralOverIdealPow K 2 (β * y)) (c : E) (hc : c ∈ Ideal.span (Set.range fun δ : H => a δ β)) :
    IsIntegralOverIdealPow K 2 (c * y) := by
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨δ, rfl⟩ := hx
    have := map_int (a δ) K K 2 _ (hK δ) hi
    rwa [map_mul, hy] at this
  | zero => simpa using of_mem (I := K) (M := 2) (a := 0) (Ideal.zero_mem _)
  | add x z _ _ hx hz => rw [add_mul]; exact add_int hx hz
  | smul r x _ hx =>
    have := mul_int (of_mem (I := K) (M := 0) (a := r) (by simp)) hx
    simpa [mul_assoc] using this

theorem unit_inv {x : invariantSubring₂ H a} (hx : IsUnit (x : E)) : IsUnit x := by
  obtain ⟨v, hv⟩ := hx.exists_right_inv
  have hvi : v ∈ invariantSubring₂ H a := by
    refine mem_invariantSubring.2 fun δ hδ => ?_
    have e := congrArg (a δ) hv
    rw [map_mul, mem_invariantSubring.1 x.2 δ hδ, map_one] at e
    calc a δ v = (x * v) * a δ v := by rw [hv, one_mul]
      _ = v * (x * a δ v) := by ring
      _ = v := by rw [e, mul_one]
  exact IsUnit.of_mul_eq_one ⟨v, hvi⟩ (Subtype.ext hv)

def invariantSubringMap (g : E →+* F) (hc : ∀ δ ∈ H, (aF δ).comp g = g.comp (a δ)) : invariantSubring₂ H a →+* invariantSubring₂ H aF :=
  g.restrict _ _ fun x hx => mem_invariantSubring.2 fun δ hδ => by
    have := RingHom.congr_fun (hc δ hδ) x
    simp only [RingHom.comp_apply] at this
    rw [this, mem_invariantSubring.1 hx δ hδ]

@[simp] theorem invariantSubringMap_coe (g : E →+* F) (hc : ∀ δ ∈ H, (aF δ).comp g = g.comp (a δ)) (x : invariantSubring₂ H a) :
    (invariantSubringMap g hc x : F) = g x := rfl

theorem localization_invariantSubringMap [Finite H] (g : E →+* F) (b : E) (hb : b ∈ invariantSubring₂ H a) (hg : LA g b)
    (hc : ∀ δ ∈ H, (aF δ).comp g = g.comp (a δ)) : LA (invariantSubringMap (aF := aF) g hc) ⟨b, hb⟩ := by
  cases nonempty_fintype H
  have hcx : ∀ δ ∈ H, ∀ x, aF δ (g x) = g (a δ x) := fun δ hδ x => RingHom.congr_fun (hc δ hδ) x
  refine ⟨unit_inv hg.unit, fun t => ?_, fun x hx => ?_⟩
  · obtain ⟨y, n, hy⟩ := hg.surj t
    have h0 : ∀ δ : H, ∃ m : ℕ, b ^ m * (a δ y - y) = 0 := by
      intro δ
      refine hg.ker _ ?_
      rw [map_sub, sub_eq_zero, ← hcx δ δ.2, ← hy, map_mul, mem_invariantSubring.1 t.2 δ δ.2, map_pow,
        hcx δ δ.2, mem_invariantSubring.1 hb δ δ.2]
    choose m hm using h0
    set N := Finset.univ.sup m
    have hN : ∀ δ : H, b ^ N * (a δ y - y) = 0 := by
      intro δ
      have : m δ ≤ N := Finset.le_sup (mem_univ δ)
      rw [← Nat.sub_add_cancel this, pow_add, mul_assoc, hm, mul_zero]
    have hyi : b ^ N * y ∈ invariantSubring₂ H a := by
      refine mem_invariantSubring.2 fun δ hδ => ?_
      rw [map_mul, map_pow, mem_invariantSubring.1 hb δ hδ]
      linear_combination hN ⟨δ, hδ⟩
    refine ⟨⟨_, hyi⟩, n + N, Subtype.ext ?_⟩
    simp only [Subring.coe_mul, Subring.coe_pow, invariantSubringMap_coe, map_mul, map_pow, ← hy, pow_add]
    ring
  · have h0 : g x = 0 := by simpa using congrArg Subtype.val hx
    obtain ⟨n, hn⟩ := hg.ker x h0
    exact ⟨n, Subtype.ext (by simpa using hn)⟩

theorem norm_rel [Finite H] (h : IsAct H a) (x y u : E) (hx : x ∈ invariantSubring₂ H a) (hy : y ∈ invariantSubring₂ H a)
    (e : x = u * y) (hu : IsUnit u) :
    ∃ v ∈ invariantSubring₂ H a, IsUnit v ∧ x ^ Nat.card H = v * y ^ Nat.card H := by
  cases nonempty_fintype H
  refine ⟨∏ δ : H, a δ u, mem_invariantSubring.2 fun γ hγ => ?_, ?_, ?_⟩
  · rw [map_prod]
    refine Fintype.prod_equiv (Equiv.mulRight (⟨γ, hγ⟩ : H)) _ _ fun δ => ?_
    exact act_mul h δ ⟨γ, hγ⟩ u
  · exact IsUnit.prod_univ_iff.2 fun δ => hu.map _
  · have : ∀ δ : H, x = a δ u * y := fun δ => by
      have := congrArg (a δ) e
      rwa [mem_invariantSubring.1 hx δ δ.2, map_mul, mem_invariantSubring.1 hy δ δ.2] at this
    rw [Nat.card_eq_fintype_card]
    calc x ^ Fintype.card H = ∏ δ : H, x := by simp
      _ = ∏ δ : H, (a δ u * y) := Finset.prod_congr rfl fun δ _ => this δ
      _ = _ := by rw [Finset.prod_mul_distrib]; simp

end UniformisedCompactification.InvariantRingLocalisation
end
end
section
open Polynomial Finset
set_option linter.style.haveILetI false
noncomputable section
namespace UniformisedCompactification.InvariantRingLocalisation
open EtaleDuality EtaleDuality.IntegralClosureOfIdeal EtaleDuality.IntegralDependenceIteration

theorem core {A B B₁ C' D κ : Type} [CommRing A] [CommRing B] [CommRing B₁] [CommRing C'] [CommRing D] [Field κ]
    (θ₁ : B₁ →+* C') (θ₂ : B →+* C') (b₁ : B₁) (b₂ : B) (l₁ : LA θ₁ b₁) (l₂ : LA θ₂ b₂) (p' : A →+* B₁)
    (e : B₁) (ιD : B₁ →+* D) (lD : LA ιD e) (het : (ιD.comp p').Etale) (dd : C' →+* κ) (c : C')
    (hde : dd (θ₁ e) ≠ 0) (hdc : dd c ≠ 0) :
    ∃ (b : B) (ψ : C' →+* Localization.Away b) (z : Localization.Away b →+* κ),
      ψ.comp θ₂ = algebraMap B _ ∧ z.comp ψ = dd ∧ IsUnit (ψ c) ∧ (ψ.comp (θ₁.comp p')).Etale := by
  obtain ⟨b', n, hb'⟩ := l₂.surj (θ₁ e * c)
  obtain ⟨c', m, hc'⟩ := l₁.surj c
  have lL : LA (algebraMap B (Localization.Away (b₂ * b'))) (b₂ * b') := LA.of_away _
  have hu : IsUnit (algebraMap B (Localization.Away (b₂ * b')) b₂) := by
    have := lL.unit
    rw [map_mul] at this
    exact isUnit_of_mul_isUnit_left this
  obtain ⟨ψ, hψ⟩ := l₂.lift (algebraMap B (Localization.Away (b₂ * b'))) hu
  have h1 : LA ψ (θ₂ b') := LA.cancel l₂ (hψ ▸ lL)
  obtain ⟨v, hv⟩ := (l₂.unit.pow n).exists_right_inv
  have hvu : IsUnit v := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hv)
  have h2 : LA ψ (θ₁ (e * c')) := by
    have e2 : θ₁ (e * c') = θ₂ b' * (v * θ₁ b₁ ^ m) := by
      rw [map_mul, ← hc', ← hb']
      linear_combination (-(θ₁ e * c * θ₁ b₁ ^ m)) * hv
    rw [e2]
    exact h1.mul_unit (hvu.mul (l₁.unit.pow m))
  have h3 : LA (ψ.comp θ₁) (b₁ * (e * c')) := LA.comp l₁ h2
  have hue : IsUnit ((ψ.comp θ₁) e) := by
    have := h3.unit
    rw [show b₁ * (e * c') = e * (b₁ * c') by ring, map_mul] at this
    exact isUnit_of_mul_isUnit_left this
  obtain ⟨r, hr⟩ := lD.lift (ψ.comp θ₁) hue
  have h4 : LA r (ιD (b₁ * c')) := by
    refine LA.cancel lD ?_
    rw [hr, show e * (b₁ * c') = b₁ * (e * c') by ring]
    exact h3
  have hz0 : dd (θ₂ b') ≠ 0 := by
    rw [← hb', map_mul, map_mul, map_pow]
    have hn : dd (θ₂ b₂) ≠ 0 := (l₂.unit.map dd).ne_zero
    exact mul_ne_zero (mul_ne_zero hde hdc) (pow_ne_zero _ hn)
  obtain ⟨z, hz⟩ := h1.lift dd (isUnit_iff_ne_zero.2 hz0)
  refine ⟨b₂ * b', ψ, z, hψ, hz, ?_, ?_⟩
  · have h5 := h1.unit
    rw [← hb', map_mul, map_mul] at h5
    exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h5)
  · have : ψ.comp (θ₁.comp p') = r.comp (ιD.comp p') := by
      rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, hr]
    rw [this]
    exact RingHom.Etale.stableUnderComposition _ _ het h4.etale

end UniformisedCompactification.InvariantRingLocalisation
end
end
section
open Polynomial Finset
set_option linter.style.haveILetI false
noncomputable section
namespace UniformisedCompactification
open EtaleDuality EtaleDuality.IntegralClosureOfIdeal EtaleDuality.IntegralDependenceIteration UniformisedCompactification.InvariantRingLocalisation

theorem ringHypothesis_of_etale (hEt : REt) : InvariantLocalisationRingProperties := by
  intro Δ A E₁ E₂ C κ _ _ _ _ _ _ _ H a₁ a₂ aC p₁ p₂ p₂' _ _ b₁ b₂ _ _ d I η β u k hk act₁ act₂ actC hb₁ hb₂
    c₁ c₂ inj rng fac hstab hfix hβ hint hrad hu hη
  haveI : Finite H := inferInstance
  set g₁ := algebraMap E₁ C with hg₁
  set g₂ := algebraMap E₂ C with hg₂
  have hp₁ : ∀ x, p₁ x ∈ invariantSubring₂ H a₁ := fun x => by
    have h0 : p₁ x ∈ invariantSubring₂ ⊤ a₁ := rng ▸ ⟨x, rfl⟩
    exact mem_invariantSubring.2 fun δ _ => mem_invariantSubring.1 h0 δ trivial
  let p' : A →+* invariantSubring₂ H a₁ := p₁.codRestrict _ hp₁
  obtain ⟨e, hde, het⟩ := hEt Δ A E₁ κ H a₁ p₁ p' (d.comp g₁) k hk act₁ inj rng (by ext; rfl) hstab
  let θ₁ : invariantSubring₂ H a₁ →+* invariantSubring₂ H aC := invariantSubringMap g₁ c₁
  let θ₂ : invariantSubring₂ H a₂ →+* invariantSubring₂ H aC := invariantSubringMap g₂ c₂
  have l₁ : LA θ₁ ⟨b₁, hb₁⟩ := localization_invariantSubringMap g₁ b₁ hb₁ (LA.of_away b₁) c₁
  have l₂ : LA θ₂ ⟨b₂, hb₂⟩ := localization_invariantSubringMap g₂ b₂ hb₂ (LA.of_away b₂) c₂
  let S := (invariantSubring₂ H aC).subtype
  obtain ⟨c, hc, hdc, hcJ⟩ := exists_coeff actC d β hβ
  obtain ⟨b, ψ, z, hψ, hz, huc, hE⟩ := core θ₁ θ₂ _ _ l₁ l₂ p' e (algebraMap _ (Localization.Away e))
    (LA.of_away e) het (d.comp S) ⟨c, hc⟩ hde hdc
  let φ₁ : A →+* invariantSubring₂ H aC := θ₁.comp p'
  let φ₂ : A →+* invariantSubring₂ H aC := θ₂.comp p₂'
  have hS₁ : S.comp φ₁ = g₁.comp p₁ := by ext; rfl
  have hS₂ : S.comp φ₂ = g₂.comp p₂ := by
    rw [← fac]; ext; rfl
  have hSi : Function.Injective S := Subtype.val_injective
  have hSt : S.IsIntegral := invariantSubring_isIntegral actC
  have hal : ∀ x, algebraMap _ (Localization.Away b) (p₂' x) = ψ (φ₂ x) := fun x => by
    rw [← hψ]; rfl
  have hS₁x : ∀ x, g₁ (p₁ x) = S (φ₁ x) := fun x => (RingHom.congr_fun hS₁ x).symm
  have hS₂x : ∀ x, g₂ (p₂ x) = S (φ₂ x) := fun x => (RingHom.congr_fun hS₂ x).symm
  have hzψ : ∀ y, z (ψ y) = d (S y) := fun y => RingHom.congr_fun hz y
  refine ⟨b, ψ.comp φ₁, z, hE, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [RingHom.comp_apply, hal, hzψ]
    rw [← hS₂x, ← hS₁x]
    exact RingHom.congr_fun hfix x
  · ext x
    simp only [RingHom.comp_apply, hzψ]
    rw [← hS₁x]
  · intro x hx
    have h1 : IsIntegralOverIdealPow (I.map (g₁.comp p₁)) 2 ((c : C) * g₂ (p₂ x)) := by
      refine int_orbit (H := H) (a := aC) _ β _ (fun δ => ?_) (fun δ => ?_) (hint x hx) c hcJ
      · rw [Ideal.map_map]
        have e1 : (aC δ).comp (g₁.comp p₁) = g₁.comp p₁ := by
          ext y
          simp only [RingHom.comp_apply]
          rw [hS₁x]
          exact mem_invariantSubring.1 (φ₁ y).2 δ δ.2
        rw [e1]
      · rw [hS₂x]
        exact mem_invariantSubring.1 (φ₂ x).2 δ δ.2
    have h2 : IsIntegralOverIdealPow ((I.map φ₁).map S) 2 (S (⟨c, hc⟩ * φ₂ x)) := by
      rw [Ideal.map_map, hS₁, map_mul, ← hS₂x]
      exact h1
    have h3 := desc S hSi hSt _ 2 _ h2
    have h4 : IsIntegralOverIdealPow (I.map (ψ.comp φ₁)) 2 (ψ (⟨c, hc⟩ * φ₂ x)) :=
      map_int ψ _ _ 2 _ (by rw [Ideal.map_map]) h3
    obtain ⟨v, hv⟩ := huc.exists_right_inv
    have h5 := mul_int (of_mem (I := I.map (ψ.comp φ₁)) (M := 0) (a := v) (by simp)) h4
    rw [hal]
    have e5 : v * ψ (⟨c, hc⟩ * φ₂ x) = ψ (φ₂ x) := by
      rw [map_mul, ← mul_assoc, mul_comm v, hv, one_mul]
    rw [e5] at h5
    simpa using h5
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    have h1 : S (φ₁ x) ∈ ((I.map φ₂).map S).radical := by
      rw [Ideal.map_map, hS₂, ← hS₁x]
      exact hrad (Ideal.mem_map_of_mem _ hx)
    obtain ⟨n, hn⟩ := rad_desc S hSi hSt _ _ h1
    have e2 : (algebraMap _ (Localization.Away b)).comp p₂' = ψ.comp φ₂ := by
      ext y; exact hal y
    rw [Ideal.mem_comap, e2]
    refine ⟨n, ?_⟩
    have := Ideal.mem_map_of_mem ψ hn
    rw [Ideal.map_map, map_pow] at this
    exact this
  · have hin₁ : g₁ (p₁ η) ∈ invariantSubring₂ H aC := by rw [hS₁x]; exact (φ₁ η).2
    have hin₂ : g₂ (p₂ η) ∈ invariantSubring₂ H aC := by rw [hS₂x]; exact (φ₂ η).2
    obtain ⟨v, hv, hvu, hvr⟩ := norm_rel actC _ _ u hin₁ hin₂ hη hu
    have hvu' : IsUnit (⟨v, hv⟩ : invariantSubring₂ H aC) := unit_inv hvu
    have e3 : φ₁ (η ^ Nat.card H) = ⟨v, hv⟩ * φ₂ (η ^ Nat.card H) := by
      apply hSi
      rw [map_mul, map_pow, map_pow, map_pow, map_pow, ← hS₁x, ← hS₂x]
      exact hvr
    rw [hal]
    change Associated (ψ (φ₂ _)) (ψ (φ₁ _))
    rw [e3, map_mul, mul_comm (ψ _)]
    exact associated_mul_unit_right _ _ (hvu'.map ψ)

end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open EtaleCohomologyTheory (SmallScheme₂ Sp)
noncomputable section
namespace UniformisedCompactification
namespace ProjectiveImmersionCover
attribute [local instance] MvPolynomial.gradedAlgebra

theorem compactSpace_of_isImmersion_proj {O : Type} [CommRing O] [IsNoetherianRing O] {M : SmallScheme₂} {n : ℕ}
    (ι : M ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) O)) [IsImmersion ι] : CompactSpace M := by
  let P := Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) O)
  haveI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (ProjSpace.π O n)
  haveI : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace (ProjSpace.π O n)
  haveI : IsNoetherian P := {}
  have hc : IsCompact (Set.range ι) := TopologicalSpace.NoetherianSpace.isCompact _
  rw [← Set.image_univ, ← ι.isEmbedding.isCompact_iff] at hc
  exact ⟨hc⟩

theorem fin_cover {X : SmallScheme₂} [CompactSpace X] (U : X → X.Opens) (hU : ∀ x, x ∈ U x) :
    ∃ (r : ℕ) (c : Fin r → X), (⨆ i, U (c i)) = ⊤ := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X)) (fun x => (U x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hU x⟩)
  refine ⟨t.card, fun i => (t.equivFin.symm i).1, ?_⟩
  apply top_le_iff.mp
  intro y _
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ y))
  obtain ⟨hxt, hyx⟩ := Set.mem_iUnion.mp hx
  exact Opens.mem_iSup.mpr ⟨t.equivFin ⟨x, hxt⟩, by simpa using hyx⟩

theorem cover_cocycle {O : Type} [CommRing O] [IsNoetherianRing O] {M : SmallScheme₂} {n : ℕ}
    (ι : M ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) O)) [IsImmersion ι] :
    ∃ (r : ℕ) (U : Fin r → M.Opens) (w : ∀ i j : Fin r, Γ(M, U i)),
      (∀ i, IsAffineOpen (U i)) ∧ (⨆ i, U i) = ⊤ ∧
      (∀ i, w i i = 1) ∧
      (∀ i j k : Fin r,
        M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (w i k) =
          M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (w i j) *
            M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (w j k)) ∧
      (∀ i j : Fin r, M.basicOpen (w i j) = U i ⊓ U j) := by
  classical
  have : CompactSpace M := compactSpace_of_isImmersion_proj ι
  let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) O
  have hA1 : ∀ x : M, ∃ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) O), F ∈ A d ∧ 0 < d ∧
      x ∈ ι ⁻¹ᵁ Proj.basicOpen A F ∧ IsAffineOpen (ι ⁻¹ᵁ Proj.basicOpen A F) := by
    intro x
    obtain ⟨d, F, hFd, hd, hS, isAffineOpen_coverInter, -⟩ :=
      AlgebraicGeometry.exists_mem_isAffineOpen_isClosedImmersion_morphismRestrict_basicOpen_of_isImmersion_proj A ι {x}
    exact ⟨d, F, hFd, hd, hS x (Finset.mem_singleton_self x), isAffineOpen_coverInter⟩
  choose d F hFd hd hmem isAffineOpen_coverInter using hA1
  obtain ⟨r, c, hcov⟩ := fin_cover (fun x => ι ⁻¹ᵁ Proj.basicOpen A (F x)) hmem
  let D : ℕ := ∏ i : Fin r, d (c i)
  have hDpos : 0 < D := Finset.prod_pos fun i _ => hd (c i)
  have hdvd : ∀ i : Fin r, d (c i) ∣ D := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  let e : Fin r → ℕ := fun i => D / d (c i)
  have he : ∀ i, e i * d (c i) = D := fun i => Nat.div_mul_cancel (hdvd i)
  have hepos : ∀ i, 0 < e i := fun i => Nat.div_pos (Nat.le_of_dvd hDpos (hdvd i)) (hd (c i))
  let G : Fin r → MvPolynomial (Fin (n + 1)) O := fun i => F (c i) ^ e i
  have hG : ∀ i, G i ∈ A D := by
    intro i
    have := SetLike.pow_mem_graded (e i) (hFd (c i))
    rwa [smul_eq_mul, he i] at this
  have hGF : ∀ i, Proj.basicOpen A (G i) = Proj.basicOpen A (F (c i)) := fun i =>
    Proj.basicOpen_pow A _ _ (hepos i)
  obtain ⟨v, -, hv1, hv2, hv3⟩ :=
    AlgebraicGeometry.Proj.exists_cocycle_basicOpen_eq_inf_of_mem_of_pos A hDpos G hG
  obtain ⟨hu1, hu2, hu3⟩ :=
    AlgebraicGeometry.Scheme.Hom.app_cocycle_and_basicOpen_app_eq_inf_of_basicOpen_eq_inf ι
      (fun i => Proj.basicOpen A (G i)) v hv1 hv2 hv3
  refine ⟨r, fun i => ι ⁻¹ᵁ Proj.basicOpen A (G i), fun i j => ι.app _ (v i j), ?_, ?_, hu1, hu2, hu3⟩
  · intro i
    show IsAffineOpen (ι ⁻¹ᵁ Proj.basicOpen A (G i))
    rw [hGF i]
    exact isAffineOpen_coverInter (c i)
  · show (⨆ i, ι ⁻¹ᵁ Proj.basicOpen A (G i)) = ⊤
    rw [show (⨆ i, ι ⁻¹ᵁ Proj.basicOpen A (G i)) = ⨆ i, ι ⁻¹ᵁ Proj.basicOpen A (F (c i)) from
      iSup_congr fun i => by rw [hGF i]]
    exact hcov

theorem exists_isImmersion_proj_of_finite {O : Type} [CommRing O] [IsNoetherianRing O] {Z M : SmallScheme₂} {n : ℕ}
    (ι : M ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) O)) [IsImmersion ι] (ζ : Z ⟶ M) [IsFinite ζ] :
    ∃ (N : ℕ) (κ : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) O)),
      IsImmersion κ ∧ κ ≫ ProjSpace.π O N = ζ ≫ ι ≫ ProjSpace.π O n := by
  classical
  obtain ⟨r, U, w, hUaff, hUcov, hw1, hw2, hw3⟩ := cover_cocycle ι
  obtain ⟨hw1', hw2', hw3'⟩ :=
    AlgebraicGeometry.Scheme.Hom.app_cocycle_and_basicOpen_app_eq_inf_of_basicOpen_eq_inf ζ U w hw1 hw2 hw3
  haveI : LocallyOfFiniteType (ζ ≫ ι ≫ ProjSpace.π O n) := inferInstance
  have hVaff : ∀ i : Fin r, IsAffineOpen (ζ ⁻¹ᵁ U i) := fun i => (hUaff i).preimage ζ
  have hVcov : (⨆ i, ζ ⁻¹ᵁ U i) = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hUcov, Scheme.Hom.preimage_top]
  exact AlgebraicGeometry.Scheme.exists_isImmersion_proj_of_affineCover_cocycle_basicOpen_eq_of_locallyOfFiniteType
    O Z (ζ ≫ ι ≫ ProjSpace.π O n) r (fun i => ζ ⁻¹ᵁ U i) hVaff hVcov (fun i j => ζ.app (U i) (w i j)) hw1' hw2' hw3'
end ProjectiveImmersionCover

theorem quasiProjective_open_immersion_finite_holds : Cmp := by
  intro R _ _ X f hq _
  obtain ⟨m, M, h, j, hh, hj, hjq, e⟩ := hq
  obtain ⟨N, κ, hκ, hκπ⟩ := ProjectiveImmersionCover.exists_isImmersion_proj_of_finite j h
  have hc : CompactSpace X := ProjectiveImmersionCover.compactSpace_of_isImmersion_proj κ
  have h1 : IsLocallyNoetherian (UnitaryShimuraModels.PP R N) := LocallyOfFiniteType.isLocallyNoetherian (ProjSpace.π R N)
  have h2 : CompactSpace (UnitaryShimuraModels.PP R N) := QuasiCompact.compactSpace_of_compactSpace (ProjSpace.π R N)
  have h3 : IsNoetherian (UnitaryShimuraModels.PP R N) := {}
  have hκq : QuasiCompact κ := quasiCompact_of_compactSpace κ
  refine ⟨κ.image, κ.imageι ≫ ProjSpace.π R N, κ.toImage, inferInstance, ⟨N, κ.imageι, inferInstance, rfl⟩, ?_⟩
  rw [← Category.assoc, κ.toImage_imageι, hκπ, e]
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification.QuasiAffineCovers

variable {X : SmallScheme₂} {U : X.Opens} {G : Finset Γ(X, U)}

theorem exists_mem_basicOpen_of_affineCover (h : IsAffineBasicOpenCover U G) {x : X} (hx : x ∈ U) : ∃ g ∈ G, x ∈ X.basicOpen g := by
  rw [← h.2] at hx
  simpa using hx

theorem quasiAffine_cpt (h : IsAffineBasicOpenCover U G) : IsCompact (U : Set X) := by
  have : (U : Set X) = ⋃ g ∈ G, (X.basicOpen g : Set X) := by
    ext x; constructor
    · intro hx; obtain ⟨g, hg, hx⟩ := exists_mem_basicOpen_of_affineCover h hx; exact Set.mem_biUnion hg hx
    · intro hx; obtain ⟨g, -, hx⟩ := Set.mem_iUnion₂.mp hx; exact X.basicOpen_le g hx
  rw [this]
  exact G.isCompact_biUnion fun g hg => (h.1 g hg).isCompact

theorem isQuasiAffine_of_qAff (h : IsAffineBasicOpenCover U G) : U.toScheme.IsQuasiAffine := by
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp (quasiAffine_cpt h)
  refine Scheme.IsQuasiAffine.of_forall_exists_mem_basicOpen _ fun x => ?_
  obtain ⟨g, hg, hx⟩ := exists_mem_basicOpen_of_affineCover h x.2
  refine ⟨U.topIso.inv g, ?_, ?_⟩
  · rw [← U.ι.isAffineOpen_iff_of_isOpenImmersion, Scheme.Opens.ι_image_basicOpen_topIso_inv]
    exact h.1 g hg
  · have e := Scheme.Opens.ι_image_basicOpen_topIso_inv (U := U) g
    rw [← U.ι.preimage_image_eq (U.toScheme.basicOpen (U.topIso.inv g)), e]
    exact hx

theorem isOpenImmersion_toSpec_of_qAff (h : IsAffineBasicOpenCover U G) : IsOpenImmersion U.toSpecΓ := by
  have := isQuasiAffine_of_qAff h
  delta Scheme.Opens.toSpecΓ
  infer_instance

theorem range_toSpec_of_affineCover (h : IsAffineBasicOpenCover U G) (hq : IsQuasiSeparated (U : Set X)) :
    Set.range U.toSpecΓ = (PrimeSpectrum.zeroLocus (G : Set Γ(X, U)))ᶜ := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩ hz
    obtain ⟨g, hg, hy⟩ := exists_mem_basicOpen_of_affineCover h y.2
    have : y ∈ U.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen g := by
      rw [Scheme.Opens.toSpecΓ_preimage_basicOpen]; exact hy
    exact this (hz hg)
  · intro hx
    obtain ⟨g, hg, hgx⟩ : ∃ g ∈ G, g ∉ x.asIdeal := by
      by_contra hc; push Not at hc; exact hx hc
    have := isLocalization_basicOpen_of_qcqs (quasiAffine_cpt h) hq g
    have hr := PrimeSpectrum.localization_away_comap_range (Γ(X, X.basicOpen g)) g
    have hx' : x ∈ Set.range (PrimeSpectrum.comap (algebraMap Γ(X, U) Γ(X, X.basicOpen g))) := by
      rw [hr]; exact hgx
    obtain ⟨y, hy⟩ : ∃ y : Spec Γ(X, X.basicOpen g),
      PrimeSpectrum.comap (algebraMap Γ(X, U) Γ(X, X.basicOpen g)) y = x := hx'
    have e := Scheme.Opens.toSpecΓ_SpecMap_presheaf_map (X.basicOpen g) U (X.basicOpen_le g)
    have ha := h.1 g hg
    refine ⟨X.homOfLE (X.basicOpen_le g) (ha.isoSpec.inv y), ?_⟩
    rw [← Scheme.Hom.comp_apply, ← e, ← ha.isoSpec_hom, Scheme.Hom.comp_apply]
    have hh : ∀ z : Spec Γ(X, X.basicOpen g), ha.isoSpec.hom (ha.isoSpec.inv z) = z := fun z => by
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
    rw [hh]; exact hy

end UniformisedCompactification.QuasiAffineCovers
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification.QuasiAffineCovers

variable {Z Y Y' : SmallScheme₂} {q₂ : Y ⟶ Z} {q : Y' ⟶ Y} {U : Z.Opens}

theorem pre_inv {Γ : Type} {σ' : Γ → (Y' ⟶ Y')} (hσ : ∀ γ, σ' γ ≫ q ≫ q₂ = q ≫ q₂) (γ : Γ) :
    σ' γ ⁻¹ᵁ (q ⁻¹ᵁ (q₂ ⁻¹ᵁ U)) = q ⁻¹ᵁ (q₂ ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
    Category.assoc, hσ]

def restrictedActionOnPreimage (q₂ : Y ⟶ Z) (q : Y' ⟶ Y) (U : Z.Opens) {Γ : Type} (σ' : Γ → (Y' ⟶ Y'))
    (hσ : ∀ γ, σ' γ ≫ q ≫ q₂ = q ≫ q₂) (γ : Γ) :
    (q ⁻¹ᵁ (q₂ ⁻¹ᵁ U)).toScheme ⟶ (q ⁻¹ᵁ (q₂ ⁻¹ᵁ U)).toScheme :=
  (σ' γ).resLE _ _ (pre_inv hσ γ).ge

theorem restrictedActionOnPreimage_comp_incl {Γ : Type} {σ' : Γ → (Y' ⟶ Y')} (hσ : ∀ γ, σ' γ ≫ q ≫ q₂ = q ≫ q₂) (γ : Γ) :
    restrictedActionOnPreimage q₂ q U σ' hσ γ ≫ (q ⁻¹ᵁ (q₂ ⁻¹ᵁ U)).ι = (q ⁻¹ᵁ (q₂ ⁻¹ᵁ U)).ι ≫ σ' γ :=
  Scheme.Hom.resLE_comp_ι _ _

theorem restr_ι : (q ∣_ (q₂ ⁻¹ᵁ U) ≫ q₂ ∣_ U) ≫ U.ι = (q ⁻¹ᵁ (q₂ ⁻¹ᵁ U)).ι ≫ q ≫ q₂ := by
  rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, morphismRestrict_ι, Category.assoc]

theorem restrict_toSpec_comp_specMap_eq {B : Subring Γ(Y, q₂ ⁻¹ᵁ U)} {p : Γ(Z, U) →+* B} (hp : B.subtype.comp p = (q₂.app U).hom) :
    (q ∣_ (q₂ ⁻¹ᵁ U) ≫ (q₂ ⁻¹ᵁ U).toSpecΓ ≫ specMapOfRingHom₂ B.subtype) ≫ specMapOfRingHom₂ p =
      (q ∣_ (q₂ ⁻¹ᵁ U) ≫ q₂ ∣_ U) ≫ U.toSpecΓ := by
  have : specMapOfRingHom₂ B.subtype ≫ specMapOfRingHom₂ p = Spec.map (q₂.app U) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hp]; rfl
  rw [Category.assoc, Category.assoc, this, Scheme.Opens.toSpecΓ_naturality, Category.assoc]

end UniformisedCompactification.QuasiAffineCovers
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification.QuasiAffineCovers

set_option linter.unusedSectionVars false
section
variable {C Y' X T P : SmallScheme₂} (ι : C ⟶ Y') [Mono ι] {F : Y' ⟶ X} {R : C ⟶ T} {j : T ⟶ X} [Mono j]
  {Γ : Type} {σ' : Γ → (Y' ⟶ Y')} {τ : Γ → (C ⟶ C)}

theorem tors_of (K : T ⟶ P) [Mono K] (hR : R ≫ j = ι ≫ F) [Group Γ] (hτ : ∀ γ, τ γ ≫ ι = ι ≫ σ' γ)
    (hg : IsGal F σ') (y : GPt C) (y' : Sp y.Ω ⟶ C) (h : y' ≫ R ≫ K = y.x ≫ R ≫ K) :
    ∃! γ, y.x ≫ τ γ = y' := by
  have h1 : y' ≫ R = y.x ≫ R := by
    rw [← Category.assoc, ← Category.assoc] at h; exact cancel_mono K |>.mp h
  have h2 : y' ≫ ι ≫ F = (y.x ≫ ι) ≫ F := by
    rw [← hR, ← Category.assoc, h1, Category.assoc, Category.assoc, hR]
  obtain ⟨γ, hγ, hu⟩ := hg.tors ⟨y.Ω, y.x ≫ ι⟩ (y' ≫ ι) (by simpa [Category.assoc] using h2)
  refine ⟨γ, ?_, fun γ' hγ' => hu γ' ?_⟩
  · apply cancel_mono ι |>.mp
    simp only [Category.assoc, hτ]
    simpa [Category.assoc] using hγ
  · show (y.x ≫ ι) ≫ σ' γ' = y' ≫ ι
    rw [Category.assoc, ← hτ, ← Category.assoc, hγ']

theorem tau_inv (K : T ⟶ P) (hR : R ≫ j = ι ≫ F) (hτ : ∀ γ, τ γ ≫ ι = ι ≫ σ' γ)
    (hov : ∀ γ, σ' γ ≫ F = F) (γ : Γ) : τ γ ≫ R ≫ K = R ≫ K := by
  have : τ γ ≫ R = R := by
    apply cancel_mono j |>.mp
    rw [Category.assoc, hR, ← Category.assoc, hτ, Category.assoc, hov]
  rw [← Category.assoc, this]

theorem tau_one [Group Γ] (hτ : ∀ γ, τ γ ≫ ι = ι ≫ σ' γ) (h1 : σ' 1 = 𝟙 _) : τ 1 = 𝟙 C := by
  apply cancel_mono ι |>.mp
  rw [hτ, h1]; simp

theorem tau_mul [Group Γ] (hτ : ∀ γ, τ γ ≫ ι = ι ≫ σ' γ) (hm : ∀ γ γ', σ' (γ * γ') = σ' γ' ≫ σ' γ)
    (γ γ' : Γ) : τ (γ * γ') = τ γ' ≫ τ γ := by
  have hτ' : ∀ γ {V : SmallScheme₂} (h : Y' ⟶ V), τ γ ≫ ι ≫ h = ι ≫ σ' γ ≫ h := by
    intro γ V h; rw [← Category.assoc, hτ, Category.assoc]
  apply cancel_mono ι |>.mp
  simp only [Category.assoc, hτ, hτ', hm]
end

theorem fin_comp_iso {S T P : SmallScheme₂} (R : S ⟶ T) [IsFinite R] (K : T ⟶ P) (W : P.Opens) [IsIso (K ∣_ W)] :
    IsFinite (R ∣_ (K ⁻¹ᵁ W) ≫ K ∣_ W) := inferInstance

theorem fin_restr {S T P : SmallScheme₂} (R : S ⟶ T) [IsFinite R] [Etale R] (K : T ⟶ P) [IsOpenImmersion K]
    (W : P.Opens) (hW : (W : Set P) = Set.range K) : Etale ((R ≫ K) ∣_ W) ∧ IsFinite ((R ≫ K) ∣_ W) := by
  refine ⟨inferInstance, ?_⟩
  rw [morphismRestrict_comp]
  have : IsOpenImmersion (K ∣_ W) := inferInstance
  have : IsIso (K ∣_ W) := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨this, ⟨fun w => ?_⟩⟩
    have hw : w.1 ∈ Set.range K := hW ▸ w.2
    obtain ⟨x, hx⟩ := hw
    have hx' : x ∈ K ⁻¹ᵁ W := by show K x ∈ W; rw [hx]; exact w.2
    refine ⟨⟨x, hx'⟩, ?_⟩
    apply W.ι.isOpenEmbedding.injective
    change ((K ∣_ W) ≫ W.ι) ⟨x, hx'⟩ = _
    rw [morphismRestrict_ι]
    exact hx
  exact fin_comp_iso R K W

end UniformisedCompactification.QuasiAffineCovers
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification.QuasiAffineCovers

theorem inj_app_aff {X Y : SmallScheme₂} (q : X ⟶ Y) [IsAffineHom q] [Flat q] [Surjective q] (V : Y.Opens)
    (hV : IsAffineOpen V) : Function.Injective (q.app V) := by
  have hV' : IsAffineOpen (q ⁻¹ᵁ V) := hV.preimage q
  have hfl := HasRingHomProperty.appLE @Flat q inferInstance ⟨V, hV⟩ ⟨q ⁻¹ᵁ V, hV'⟩ le_rfl
  have hs : Function.Surjective (PrimeSpectrum.comap (q.appLE V (q ⁻¹ᵁ V) le_rfl).hom) := by
    intro P
    let P' : Spec Γ(Y, V) := P
    obtain ⟨x, hx⟩ := q.surjective (hV.fromSpec P')
    have h1 : hV.fromSpec P' ∈ (V : Set Y) := by rw [← hV.range_fromSpec]; exact ⟨P', rfl⟩
    have hxV : x ∈ Set.range hV'.fromSpec := by
      rw [hV'.range_fromSpec]; show q x ∈ (V : Set Y); rw [hx]; exact h1
    obtain ⟨Q, hQ⟩ := hxV
    refine ⟨Q, ?_⟩
    apply hV.fromSpec.isOpenEmbedding.injective
    have e := IsAffineOpen.SpecMap_appLE_fromSpec q hV hV' le_rfl
    have := congrArg (fun f => f Q) e
    simp only [Scheme.Hom.comp_apply] at this
    rw [← hx, ← hQ, ← this]
    rfl
  have hff : (q.appLE V (q ⁻¹ᵁ V) le_rfl).hom.FaithfullyFlat :=
    RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr ⟨hfl, hs⟩
  rw [Scheme.Hom.app_eq_appLE]
  exact hff.injective

theorem inj_app {X Y : SmallScheme₂} (q : X ⟶ Y) [IsAffineHom q] [Flat q] [Surjective q] (V : Y.Opens) :
    Function.Injective (q.app V) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  refine Y.IsSheaf.section_ext fun x hx => ?_
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV : W ≤ V⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hx V.isOpen
  refine ⟨W, hWV, hxW, inj_app_aff q W hW ?_⟩
  rw [← ConcreteCategory.comp_apply, q.naturality]
  simp [hs]

theorem fin_of_comp {A E E' : Type} [CommRing A] [CommRing E] [CommRing E'] [IsNoetherianRing A]
    (f : A →+* E) (g : E →+* E') (hg : Function.Injective g) (hc : (g.comp f).Finite) : f.Finite := by
  let _ := f.toAlgebra
  let _ := (g.comp f).toAlgebra
  have : Module.Finite A E' := hc
  have : IsNoetherian A E' := isNoetherian_of_isNoetherianRing_of_finite A E'
  let l : E →ₗ[A] E' :=
    { toFun := g, map_add' := g.map_add
      map_smul' := fun a x => by
        simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul, RingHom.comp_apply,
          RingHom.id_apply] }
  exact Module.Finite.of_injective l hg

theorem fins {A E E' : Type} [CommRing A] [CommRing E] [CommRing E'] [IsNoetherianRing A]
    (B : Subring E) (p : A →+* B) (g : E →+* E') (hg : Function.Injective g)
    (hc : (g.comp (B.subtype.comp p)).Finite) :
    p.Finite ∧ (B.subtype.comp p).Finite ∧ B.subtype.Finite := by
  have h1 : p.Finite := fin_of_comp p (g.comp B.subtype) (hg.comp Subtype.val_injective)
    (by rwa [RingHom.comp_assoc])
  have h2 : (B.subtype.comp p).Finite := fin_of_comp _ g hg hc
  exact ⟨h1, h2, RingHom.Finite.of_comp_finite h2⟩

theorem rangeQ {C T : SmallScheme₂} {A E : Type} [CommRing A] [CommRing E] (a : C ⟶ T) [Surjective a]
    (b : T ⟶ Sp E) (B : Subring E) (p : A →+* B) (G : Set A)
    (hb : Set.range b = (PrimeSpectrum.zeroLocus ((B.subtype.comp p) '' G))ᶜ)
    (hint : Function.Surjective (PrimeSpectrum.comap B.subtype)) :
    Set.range (a ≫ b ≫ specMapOfRingHom₂ B.subtype) = (PrimeSpectrum.zeroLocus ((Ideal.span G).map p : Set B))ᶜ := by
  ext P
  constructor
  · rintro ⟨c, rfl⟩ hz
    have hc : b (a c) ∈ Set.range b := ⟨_, rfl⟩
    rw [hb] at hc
    apply hc
    rintro e ⟨g, hg, rfl⟩
    exact hz (Ideal.mem_map_of_mem p (Ideal.subset_span hg))
  · intro hP
    obtain ⟨Q, hQ⟩ := hint P
    have hQ' : Q ∈ Set.range b := by
      rw [hb]; intro hz; apply hP
      rw [← hQ]
      show ((Ideal.span G).map p : Set B) ⊆ (Ideal.comap B.subtype Q.asIdeal : Set B)
      rw [SetLike.coe_subset_coe, Ideal.map_le_iff_le_comap, Ideal.span_le]
      intro g hg
      exact hz ⟨g, hg, rfl⟩
    obtain ⟨t, rfl⟩ := hQ'
    obtain ⟨c, rfl⟩ := a.surjective t
    exact ⟨c, hQ⟩

end UniformisedCompactification.QuasiAffineCovers
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification.QuasiAffineCovers

variable {Δ E Eg : Type} [Group Δ] [CommRing E] [CommRing Eg]

theorem mem_invariantSubring₂ {H : Subgroup Δ} {a : Δ → E →+* E} {x : E} : x ∈ invariantSubring₂ H a ↔ ∀ δ ∈ H, a δ x = x := by
  simp [invariantSubring₂, Subring.mem_iInf, RingHom.mem_eqLocus]

variable [Algebra E Eg] {H : Subgroup Δ} {a : Δ → E →+* E} {ag : Δ → Eg →+* Eg}

def jInv (hc : ∀ δ ∈ H, (ag δ).comp (algebraMap E Eg) = (algebraMap E Eg).comp (a δ)) :
    invariantSubring₂ H a →+* invariantSubring₂ H ag :=
  ((algebraMap E Eg).comp (invariantSubring₂ H a).subtype).codRestrict (invariantSubring₂ H ag) fun x => by
    rw [mem_invariantSubring₂]; intro δ hδ
    have := congrArg (fun f => f x.1) (hc δ hδ)
    simp only [RingHom.comp_apply] at this
    simp only [RingHom.comp_apply, Subring.coe_subtype, this, mem_invariantSubring₂.mp x.2 δ hδ]

theorem jInv_val (hc : ∀ δ ∈ H, (ag δ).comp (algebraMap E Eg) = (algebraMap E Eg).comp (a δ))
    (x : invariantSubring₂ H a) : (jInv hc x).1 = algebraMap E Eg x.1 := rfl

theorem inv_unit (hc : ∀ δ ∈ H, (ag δ).comp (algebraMap E Eg) = (algebraMap E Eg).comp (a δ))
    (b : invariantSubring₂ H a) (hu : IsUnit (algebraMap E Eg b.1)) : IsUnit (jInv hc b) := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hvi : v ∈ invariantSubring₂ H ag := by
    rw [mem_invariantSubring₂]; intro δ hδ
    have h1 : ag δ (algebraMap E Eg b.1) = algebraMap E Eg b.1 := mem_invariantSubring₂.mp (jInv hc b).2 δ hδ
    have h2 : algebraMap E Eg b.1 * ag δ v = 1 := by rw [← h1, ← map_mul, hv, map_one]
    calc ag δ v = (v * algebraMap E Eg b.1) * ag δ v := by rw [mul_comm v, hv, one_mul]
      _ = v := by rw [mul_assoc, h2, mul_one]
  refine isUnit_iff_exists.mpr ⟨⟨v, hvi⟩, Subtype.ext hv, Subtype.ext ?_⟩
  show v * algebraMap E Eg b.1 = 1
  rw [mul_comm, hv]

theorem loc_inv [Finite Δ] (hc : ∀ δ ∈ H, (ag δ).comp (algebraMap E Eg) = (algebraMap E Eg).comp (a δ))
    (e : E) (he : e ∈ invariantSubring₂ H a) [IsLocalization.Away e Eg] :
    letI := (jInv hc).toAlgebra; IsLocalization.Away (⟨e, he⟩ : invariantSubring₂ H a) (invariantSubring₂ H ag) := by
  let _ := (jInv hc).toAlgebra
  have hal : algebraMap (invariantSubring₂ H a) (invariantSubring₂ H ag) = jInv hc := RingHom.algebraMap_toAlgebra _
  have hae : ∀ δ ∈ H, ∀ n : ℕ, a δ (e ^ n) = e ^ n := fun δ hδ n => by
    rw [map_pow, mem_invariantSubring₂.mp he δ hδ]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp hy
    rw [hal, map_pow]
    exact (inv_unit hc _ (IsLocalization.Away.algebraMap_isUnit e)).pow n
  · intro y
    obtain ⟨⟨x', s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers e) y.1
    obtain ⟨n, hn⟩ := s.2
    simp only at hs hn
    have hinv : ∀ δ ∈ H, ∃ m : ℕ, e ^ m * a δ x' = e ^ m * x' := by
      intro δ hδ
      have h1 := congrArg (ag δ) hs
      have h2 : ∀ z : E, ag δ (algebraMap E Eg z) = algebraMap E Eg (a δ z) := fun z =>
        congrArg (fun f => f z) (hc δ hδ)
      rw [map_mul, h2, h2, mem_invariantSubring₂.mp y.2 δ hδ, ← hn, hae δ hδ] at h1
      rw [hn, hs] at h1
      obtain ⟨⟨c, hc'⟩, hcx⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers e) h1.symm
      obtain ⟨m, rfl⟩ := hc'
      exact ⟨m, hcx⟩
    choose! m hm using hinv
    have := Fintype.ofFinite Δ
    set M := ∑ δ, m δ
    have hM : ∀ δ ∈ H, e ^ M * a δ x' = e ^ M * x' := by
      intro δ hδ
      have hle : m δ ≤ M := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ δ)
      rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, mul_assoc, hm δ hδ]
    have hx : e ^ M * x' ∈ invariantSubring₂ H a := by
      rw [mem_invariantSubring₂]; intro δ hδ; rw [map_mul, hae δ hδ, hM δ hδ]
    refine ⟨(⟨e ^ M * x', hx⟩, ⟨⟨e, he⟩ ^ (n + M), n + M, rfl⟩), ?_⟩
    rw [hal]
    apply Subtype.ext
    simp only [Subring.coe_mul, jInv_val, SubmonoidClass.coe_pow, map_mul, map_pow, pow_add]
    rw [← mul_assoc, ← map_pow, hn, hs]
    ring
  · intro x x' h
    rw [hal] at h
    have h' : algebraMap E Eg x.1 = algebraMap E Eg x'.1 := congrArg Subtype.val h
    obtain ⟨⟨c, hc'⟩, hcx⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers e) h'
    obtain ⟨n, rfl⟩ := hc'
    refine ⟨⟨⟨e, he⟩ ^ n, n, rfl⟩, Subtype.ext ?_⟩
    simpa using hcx

end UniformisedCompactification.QuasiAffineCovers
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification.QuasiAffineCovers

set_option linter.unusedSectionVars false
variable {Y : SmallScheme₂} {Δ : Type} [Group Δ]

open Classical in
def actV (σ : Δ → (Y ⟶ Y)) (V : Y.Opens) (δ : Δ) : Γ(Y, V) →+* Γ(Y, V) :=
  if e : V ≤ σ δ ⁻¹ᵁ V then ((σ δ).appLE V V e).hom else RingHom.id _

theorem actionOnOpen_eq_appLE {σ : Δ → (Y ⟶ Y)} {V : Y.Opens} {δ : Δ} (e : V ≤ σ δ ⁻¹ᵁ V) :
    actV σ V δ = ((σ δ).appLE V V e).hom := by
  unfold actV; rw [dif_pos e]

theorem appLE_eq_of {f g : Y ⟶ Y} {V : Y.Opens} (h : f = g) (e : V ≤ f ⁻¹ᵁ V) :
    f.appLE V V e = g.appLE V V (h ▸ e) := by subst h; rfl

theorem isAct_actionOnOpen {σ : Δ → (Y ⟶ Y)} {V : Y.Opens} {H : Subgroup Δ} (h1 : σ 1 = 𝟙 Y)
    (hm : ∀ δ δ', σ (δ * δ') = σ δ' ≫ σ δ) (hH : ∀ δ ∈ H, V ≤ σ δ ⁻¹ᵁ V) : IsAct H (actV σ V) := by
  constructor
  · rw [actionOnOpen_eq_appLE (hH 1 H.one_mem), appLE_eq_of h1]
    ext x; simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
    show (Y.presheaf.map (𝟙 (Opposite.op V))).hom x = x
    simp
  · intro δ hδ δ' hδ'
    rw [actionOnOpen_eq_appLE (hH _ (H.mul_mem hδ hδ')), actionOnOpen_eq_appLE (hH _ hδ), actionOnOpen_eq_appLE (hH _ hδ'), appLE_eq_of (hm δ δ'),
      ← Scheme.Hom.appLE_comp_appLE]
    rfl

theorem actionOnOpen_comp_restrict {σ : Δ → (Y ⟶ Y)} {V W : Y.Opens} (hWV : W ≤ V) {δ : Δ} (eV : V ≤ σ δ ⁻¹ᵁ V)
    (eW : W ≤ σ δ ⁻¹ᵁ W) : (actV σ W δ).comp (Y.presheaf.map (homOfLE hWV).op).hom =
      (Y.presheaf.map (homOfLE hWV).op).hom.comp (actV σ V δ) := by
  rw [actionOnOpen_eq_appLE eV, actionOnOpen_eq_appLE eW, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
  congr 1
  rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

theorem span_top {Z : SmallScheme₂} {q₁ : Y ⟶ Z} {σ : Δ → (Y ⟶ Y)} (hg : IsGal q₁ σ) {V : Y.Opens}
    (hV : IsAffineOpen V) {δ : Δ} (hδ : δ ≠ 1) (e : V ≤ σ δ ⁻¹ᵁ V) :
    Ideal.span (Set.range fun y => actV σ V δ y - y) = ⊤ := by
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  let K := Γ(Y, V) ⧸ m
  let _ : Field K := Ideal.Quotient.field m
  let χ : Γ(Y, V) →+* AlgebraicClosure K :=
    (algebraMap K (AlgebraicClosure K)).comp (Ideal.Quotient.mk m)
  let x : Sp (AlgebraicClosure K) ⟶ Y := specMapOfRingHom₂ χ ≫ hV.fromSpec
  have hχ : ∀ y, χ (actV σ V δ y) = χ y := by
    intro y
    have : actV σ V δ y - y ∈ m := hle (Ideal.subset_span ⟨y, rfl⟩)
    simp only [RingHom.comp_apply, χ]
    rw [Ideal.Quotient.eq.mpr this]
  have hx : x ≫ σ δ = x := by
    simp only [x, Category.assoc]
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec (σ δ) hV hV e, ← Category.assoc]
    congr 1
    rw [← Spec.map_comp]
    congr 1
    ext y
    have := hχ y
    rw [actionOnOpen_eq_appLE e] at this
    exact this
  obtain ⟨δ', -, hu⟩ := hg.tors ⟨AlgebraicClosure K, x⟩ x rfl
  have h1 := hu δ hx
  have h2 := hu 1 (by simp [hg.one])
  exact hδ (h1.trans h2.symm)

end UniformisedCompactification.QuasiAffineCovers
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification.QuasiAffineCovers

theorem src_local {X Y : SmallScheme₂} (f : X ⟶ Y) (U : X.Opens) {ι : Type} (V : ι → X.Opens)
    (hV : ⨆ i, V i = U) (h : ∀ i, Etale ((V i).ι ≫ f)) : Etale (U.ι ≫ f) := by
  have : IsZariskiLocalAtSource @Etale.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale) (Q := RingHom.Etale)
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Etale) (fun i => U.ι ⁻¹ᵁ V i) ?_]
  · intro i
    rw [← Category.assoc, ← Scheme.Hom.resLE_comp_ι U.ι (U := V i) (V := U.ι ⁻¹ᵁ V i) le_rfl,
      Category.assoc]
    have := h i
    infer_instance
  · rw [← Scheme.Hom.preimage_iSup, hV]
    exact U.ι_preimage_self

set_option backward.isDefEq.respectTransparency.types false in
theorem etale_basicOpen {B S : Type} [CommRing B] [CommRing S] [Algebra B S] (r : B)
    [IsLocalization.Away r S] {X : SmallScheme₂} (f : Sp B ⟶ X)
    (h : Etale (Spec.map (CommRingCat.ofHom (algebraMap B S)) ≫ f)) :
    Etale (Scheme.Opens.ι (X := Sp B) (PrimeSpectrum.basicOpen r) ≫ f) := by
  have := IsOpenImmersion.of_isLocalization (S := S) r
  have e : Set.range (Scheme.Opens.ι (X := Sp B) (PrimeSpectrum.basicOpen r)) =
      Set.range (Spec.map (CommRingCat.ofHom (algebraMap B S))) := by
    rw [Scheme.Opens.range_ι]; exact (PrimeSpectrum.localization_away_comap_range S r).symm
  rw [← IsOpenImmersion.isoOfRangeEq_hom_fac _ _ e, Category.assoc]
  exact (MorphismProperty.cancel_left_of_respectsIso @Etale _ _).mpr h

theorem etale_restr {X Y : SmallScheme₂} (f : X ⟶ Y) (W : Y.Opens) (h : Etale ((f ⁻¹ᵁ W).ι ≫ f)) :
    Etale (f ∣_ W) := by
  have : Etale (f ∣_ W ≫ W.ι) := by rw [morphismRestrict_ι]; exact h
  exact Etale.of_comp _ W.ι

set_option backward.isDefEq.respectTransparency.types false in
theorem etale_specMap_restrict {A B : Type} [CommRing A] [CommRing B] (p : A →+* B) (G : Finset A) (W : (Sp A).Opens)
    (hW : (W : Set (Sp A)) = (PrimeSpectrum.zeroLocus (G : Set A))ᶜ)
    (h : ∀ g ∈ G, Etale (Scheme.Opens.ι (X := Sp B) (PrimeSpectrum.basicOpen (p g)) ≫ specMapOfRingHom₂ p)) : Etale (specMapOfRingHom₂ p ∣_ W) := by
  apply etale_restr
  refine src_local _ _ (fun g : G => (PrimeSpectrum.basicOpen (p g) : (Sp B).Opens)) ?_ fun g => h g g.2
  ext x
  rw [SetLike.mem_coe, SetLike.mem_coe]
  erw [TopologicalSpace.Opens.mem_iSup]
  change (∃ g : G, x ∈ PrimeSpectrum.basicOpen (p g)) ↔ specMapOfRingHom₂ p x ∈ (W : Set (Sp A))
  rw [hW]
  constructor
  · rintro ⟨g, hg⟩ hz; exact hg (hz g.2)
  · intro hx
    by_contra hne
    push Not at hne
    apply hx
    intro g hg
    have := hne ⟨g, hg⟩
    by_contra hc
    exact this hc

end UniformisedCompactification.QuasiAffineCovers
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification.QuasiAffineCovers

variable {Δ E Eg : Type} [Group Δ] [CommRing E] [CommRing Eg] [Algebra E Eg] {H : Subgroup Δ}
  {a : Δ → E →+* E} {ag : Δ → Eg →+* Eg}

theorem int_loc (hc : ∀ δ ∈ H, (ag δ).comp (algebraMap E Eg) = (algebraMap E Eg).comp (a δ))
    (e : E) (he : e ∈ invariantSubring₂ H a) [IsLocalization.Away e Eg] (hBi : (invariantSubring₂ H a).subtype.IsIntegral) :
    (invariantSubring₂ H ag).subtype.IsIntegral := by
  intro x
  show IsIntegral (invariantSubring₂ H ag) x
  obtain ⟨⟨x', s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers e) x
  obtain ⟨n, hn⟩ := s.2
  simp only at hs hn
  have hu := inv_unit hc ⟨e, he⟩ (IsLocalization.Away.algebraMap_isUnit e)
  set v : invariantSubring₂ H ag := ↑hu.unit⁻¹
  have hv : algebraMap E Eg e * (v : Eg) = 1 := congrArg Subtype.val hu.mul_val_inv
  have hx : x = algebraMap E Eg x' * (v : Eg) ^ n := by
    rw [← hs, ← hn, map_pow, mul_assoc, ← mul_pow, hv, one_pow, mul_one]
  rw [hx]
  refine IsIntegral.mul ?_ ((isIntegral_algebraMap (R := invariantSubring₂ H ag) (A := Eg) (x := v)).pow n)
  exact IsIntegral.map_of_comp_eq (jInv hc) (algebraMap E Eg) rfl (hBi x')

theorem etale_loc [Finite Δ] (hRF : FreeActionEtaleOverInvariants) (hRE : EtaleDescentForRings) {A : Type} [CommRing A] [IsNoetherianRing A]
    (hc : ∀ δ ∈ H, (ag δ).comp (algebraMap E Eg) = (algebraMap E Eg).comp (a δ))
    (p : A →+* invariantSubring₂ H a) (hpf : p.Finite) (hBi : (invariantSubring₂ H a).subtype.IsIntegral) (g : A)
    [IsLocalization.Away (p g).1 Eg] (hact : IsAct H ag)
    (hspan : ∀ δ ∈ H, δ ≠ 1 → Ideal.span (Set.range fun y => ag δ y - y) = ⊤)
    (het : ((algebraMap E Eg).comp ((invariantSubring₂ H a).subtype.comp p)).Etale) : ((jInv hc).comp p).Etale := by
  let _ := (jInv hc).toAlgebra
  have := loc_inv hc (p g).1 (p g).2
  have hal : algebraMap (invariantSubring₂ H a) (invariantSubring₂ H ag) = jInv hc := RingHom.algebraMap_toAlgebra _
  refine hRE A (invariantSubring₂ H ag) Eg ((jInv hc).comp p) (invariantSubring₂ H ag).subtype ?_ (hRF Δ Eg H ag hact hspan)
    ((int_loc hc (p g).1 (p g).2 hBi).comap_surjective Subtype.val_injective) ?_
  · apply RingHom.FinitePresentation.of_finiteType.mp
    refine RingHom.FiniteType.comp ?_ hpf.finiteType
    have hfp : (algebraMap (invariantSubring₂ H a) (invariantSubring₂ H ag)).FinitePresentation :=
      RingHom.finitePresentation_algebraMap.mpr
        (IsLocalization.Away.finitePresentation (⟨(p g).1, (p g).2⟩ : invariantSubring₂ H a))
    rw [← hal]
    exact RingHom.FiniteType.of_finitePresentation hfp
  · have e : (invariantSubring₂ H ag).subtype.comp ((jInv hc).comp p) =
        (algebraMap E Eg).comp ((invariantSubring₂ H a).subtype.comp p) := by ext x; rfl
    rw [e]; exact het

end UniformisedCompactification.QuasiAffineCovers
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification.QuasiAffineCovers

theorem surj_restr {X Y : SmallScheme₂} (f : X ⟶ Y) [Surjective f] (W : Y.Opens) : Surjective (f ∣_ W) := by
  refine ⟨fun w => ?_⟩
  obtain ⟨x, hx⟩ := f.surjective w.1
  have hx' : x ∈ f ⁻¹ᵁ W := by show f x ∈ W; rw [hx]; exact w.2
  refine ⟨⟨x, hx'⟩, ?_⟩
  apply W.ι.isOpenEmbedding.injective
  change ((f ∣_ W) ≫ W.ι) ⟨x, hx'⟩ = _
  rw [morphismRestrict_ι]
  exact hx

open Classical in
theorem isAffineBasicOpenCover_preimage {Y Z : SmallScheme₂} (f : Y ⟶ Z) [IsAffineHom f] {U : Z.Opens} {G : Finset Γ(Z, U)} (h : IsAffineBasicOpenCover U G) :
    IsAffineBasicOpenCover (f ⁻¹ᵁ U) (G.image (f.app U)) := by
  refine ⟨fun g' hg' => ?_, le_antisymm ?_ ?_⟩
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hg'
    rw [← Scheme.preimage_basicOpen]
    exact (h.1 g hg).preimage f
  · refine iSup₂_le fun g' hg' => ?_
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hg'
    rw [← Scheme.preimage_basicOpen]
    exact fun x hx => Z.basicOpen_le g hx
  · intro x hx
    obtain ⟨g, hg, hgx⟩ := exists_mem_basicOpen_of_affineCover h hx
    have : x ∈ Y.basicOpen (f.app U g) := by rw [← Scheme.preimage_basicOpen]; exact hgx
    simp only [TopologicalSpace.Opens.mem_iSup]
    exact ⟨_, Finset.mem_image_of_mem _ hg, this⟩

theorem pre_stab {Y Z : SmallScheme₂} {q₂ : Y ⟶ Z} {s : Y ⟶ Y} (h : s ≫ q₂ = q₂) (O : Z.Opens) :
    s ⁻¹ᵁ (q₂ ⁻¹ᵁ O) = q₂ ⁻¹ᵁ O := by
  rw [← Scheme.Hom.comp_preimage, h]

end UniformisedCompactification.QuasiAffineCovers
end
end
