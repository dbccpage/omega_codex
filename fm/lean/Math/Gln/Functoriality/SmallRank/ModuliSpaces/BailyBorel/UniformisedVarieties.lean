import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.Defs
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ComplexAnalysis
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Hypothesis
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.IntegralityLocalisation
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
variable (F : Type) [Field F] [NumberField F] [IsCMField F]
abbrev domainDim : ℕ := 4 * Fintype.card (InfinitePlace F)
structure Unif {X Y : SmallScheme₂} (f : Y ⟶ Sp ℂ) (ω : Coc X) (a : Y ⟶ X) where
  J : Type
  [fin : Fintype J]
  Γ : J → Subgroup (GL RankFourIndex F)
  Λ : J → Submodule (𝓞 F) (RankFourIndex → F)
  n : ℕ
  ari : ∀ j, Arith (Γ j) (Λ j) n
  π : J → Frame₃ F → (Sp ℂ ⟶ Y)
  ovr : ∀ j Z, IsNeg Z → π j Z ≫ f = 𝟙 _
  surj : ∀ y : Sp ℂ ⟶ Y, y ≫ f = 𝟙 _ → ∃ j Z, IsNeg Z ∧ π j Z = y
  eq_iff : ∀ j j' Z Z', IsNeg Z → IsNeg Z' →
    (π j Z = π j' Z' ↔ j = j' ∧ ∃ γ ∈ Γ j, ∃ h, detProd h ≠ 0 ∧ Z' = changeFrame₃ (actF γ.val Z) h)
  φ : ω.I → J → Frame₃ F → ℂ
  φ_ne : ∀ i j Z, IsNeg Z → ⊤ ≤ (π j Z ≫ a) ⁻¹ᵁ ω.U i → φ i j Z ≠ 0
  φ_hom : ∀ i j Z h, IsNeg Z → detProd h ≠ 0 → φ i j (changeFrame₃ Z h) = detProd h ^ 2 * φ i j Z
  φ_inv : ∀ i j Z, IsNeg Z → ∀ γ ∈ Γ j, φ i j (actF γ.val Z) = φ i j Z
  φ_chg : ∀ i i' j Z (h : ⊤ ≤ (π j Z ≫ a) ⁻¹ᵁ (ω.U i ⊓ ω.U i')), IsNeg Z →
    φ i j Z = evalAt _ _ h (ω.c i i' : Γ(X, ω.U i ⊓ ω.U i')) * φ i' j Z
  hol : ∀ (i : ω.I) (T : Type) [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (e : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension e ℂ T] (y : Sp T ⟶ Y) (σ₀ : T →ₐ[ℂ] ℂ),
    y ≫ f = specMapOfRingHom₂ (algebraMap ℂ T) → ⊤ ≤ (y ≫ a) ⁻¹ᵁ ω.U i →
    ∃ (c : Chart T e σ₀) (j : J) (v : (Fin e → ℂ) → Frame₃ F), DifferentiableOn ℂ v (Metric.ball 0 c.r) ∧
      DifferentiableOn ℂ (fun z => φ i j (v z)) (Metric.ball 0 c.r) ∧
      ∀ z ∈ Metric.ball 0 c.r, IsNeg (v z) ∧ π j (v z) = specMapOfRingHom₂ (c.σ z).toRingHom ≫ y
  hb : ∀ i, ∃ (c₀ : Γ(Y, a ⁻¹ᵁ ω.U i)) (S : Finset Γ(Y, a ⁻¹ᵁ ω.U i)) (N : ℕ) (C : ℝ),
    c₀ ∈ nonZeroDivisors Γ(Y, a ⁻¹ᵁ ω.U i) ∧ ∀ j Z (h : ⊤ ≤ π j Z ⁻¹ᵁ (a ⁻¹ᵁ ω.U i)), IsNeg Z →
      ‖φ i j Z‖ * ‖evalAt _ _ h c₀‖ ^ N ≤ C * (1 + ∑ s ∈ S, ‖evalAt _ _ h s‖) ^ N * petF Z
attribute [instance] Unif.fin
variable {F}
structure IsGal {X Y : SmallScheme₂} (p : Y ⟶ X) {Δ : Type} [Group Δ] (σ : Δ → (Y ⟶ Y)) : Prop where
  ovr : ∀ δ, σ δ ≫ p = p
  one : σ 1 = 𝟙 Y
  mul : ∀ δ δ', σ (δ * δ') = σ δ' ≫ σ δ
  tors : ∀ (y : GPt Y) (y' : Sp y.Ω ⟶ Y), y' ≫ p = y.x ≫ p → ∃! δ, y.x ≫ σ δ = y'
abbrev restrictSection₂ {X : SmallScheme₂} {U V : X.Opens} (h : V ≤ U) (s : Γ(X, U)) : Γ(X, V) := X.presheaf.map (homOfLE h).op s
structure Cor (l : ℕ) {R : Type} [CommRing R] {X : SmallScheme₂} (f : X ⟶ Sp R) (ω : Coc X) where
  Y : SmallScheme₂
  p₁ : Y ⟶ X
  p₂ : Y ⟶ X
  ov : p₂ ≫ f = p₁ ≫ f
  [fin₁ : IsFinite p₁]
  [et₁ : Etale p₁]
  [fin₂ : IsFinite p₂]
  [et₂ : Etale p₂]
  surjective_fst₂ : Surjective p₁
  surjective_snd : Surjective p₂
  Δ : Type
  [grp : Group Δ]
  [finΔ : Finite Δ]
  σ : Δ → (Y ⟶ Y)
  gal : IsGal p₁ σ
  Δ' : Subgroup Δ
  inv₂ : ∀ δ ∈ Δ', σ δ ≫ p₂ = p₂
  Y' : SmallScheme₂
  q : Y' ⟶ Y
  [isFinite_q : IsFinite q]
  [etale_q₂ : Etale q]
  surjective_q₂ : Surjective q
  Γ : Type
  [grp' : Group Γ]
  [finΓ : Finite Γ]
  σ' : Γ → (Y' ⟶ Y')
  gal' : IsGal (q ≫ p₂) σ'
  ord : ¬ l ∣ Nat.card Γ
  θ : ∀ i i', Γ(Y, p₁ ⁻¹ᵁ ω.U i ⊓ p₂ ⁻¹ᵁ ω.U i')ˣ
  θ₁ : ∀ i i₁ i', restrictSection₂ (inf_le_inf_right _ (p₁.preimage_mono inf_le_left) :
      p₁ ⁻¹ᵁ (ω.U i ⊓ ω.U i₁) ⊓ p₂ ⁻¹ᵁ ω.U i' ≤ _) (θ i i' : Γ(Y, _)) =
    restrictSection₂ inf_le_left (p₁.app _ (ω.c i i₁ : Γ(X, ω.U i ⊓ ω.U i₁))) *
      restrictSection₂ (inf_le_inf_right _ (p₁.preimage_mono inf_le_right)) (θ i₁ i' : Γ(Y, _))
  θ₂ : ∀ i i' i₂, restrictSection₂ (inf_le_inf_left _ (p₂.preimage_mono inf_le_right) :
      p₁ ⁻¹ᵁ ω.U i ⊓ p₂ ⁻¹ᵁ (ω.U i' ⊓ ω.U i₂) ≤ _) (θ i i₂ : Γ(Y, _)) =
    restrictSection₂ (inf_le_inf_left _ (p₂.preimage_mono inf_le_left)) (θ i i' : Γ(Y, _)) *
      restrictSection₂ inf_le_right (p₂.app _ (ω.c i' i₂ : Γ(X, ω.U i' ⊓ ω.U i₂)))
attribute [instance] Cor.fin₁ Cor.et₁ Cor.fin₂ Cor.et₂ Cor.grp Cor.finΔ Cor.isFinite_q Cor.etale_q₂ Cor.grp' Cor.finΓ
def leviElement (g : GL RankFourIndex F) (one : Bool) (T : ℕ) : Matrix RankFourIndex RankFourIndex F :=
  g.val * diagonal (fun i => (T : F) ^ wtW one i) * g⁻¹.val
def Cor.Adapted {l : ℕ} {R : Type} [CommRing R] [Algebra R ℂ] {X XC : SmallScheme₂} {f : X ⟶ Sp R} {ω : Coc X}
    {fC : XC ⟶ Sp ℂ} {b : XC ⟶ X} (c : Cor l f ω) (u : Unif F fC ω b) (j : u.J) (g : GL RankFourIndex F) (one : Bool)
    (T : ℕ) : Prop :=
  ∃ (YC : SmallScheme₂) (gC : YC ⟶ Sp ℂ) (b' : YC ⟶ c.Y) (_ : IsPullback b' gC (c.p₁ ≫ f) (specMapOfRingHom₂ (algebraMap R ℂ)))
    (u' : Unif F gC ω (b' ≫ c.p₁)) (ι : u'.J → u.J) (j' : u'.J) (κ : ℂ), ι j' = j ∧ κ ≠ 0 ∧
    (∀ m, u'.Γ m ≤ u.Γ (ι m) ∧ ∀ Z, IsNeg Z → u'.π m Z ≫ b' ≫ c.p₁ = u.π (ι m) Z ≫ b ∧
      ∀ i, u'.φ i m Z = u.φ i (ι m) Z) ∧
    (∀ Z, IsNeg Z → u'.π j' Z ≫ b' ≫ c.p₂ = u.π j (actF (leviElement g one T) Z) ≫ b) ∧
    (∀ i i' Z (h : ⊤ ≤ (u'.π j' Z ≫ b') ⁻¹ᵁ (c.p₁ ⁻¹ᵁ ω.U i ⊓ c.p₂ ⁻¹ᵁ ω.U i')), IsNeg Z →
      u.φ i j Z = κ * evalAt _ _ h (c.θ i i' : Γ(c.Y, _)) * u.φ i' j (actF (leviElement g one T) Z)) ∧
    ∀ δ : c.Δ, (∃ m, m ≠ j' ∧ ∃ γ : GL RankFourIndex F, IsUni γ ∧
        ∀ Z, IsNeg Z → u'.π j' Z ≫ b' ≫ c.σ δ = u'.π m (actF γ.val Z) ≫ b') ∨
      ∃ γ ∈ u.Γ j, (∀ Z, IsNeg Z → u'.π j' Z ≫ b' ≫ c.σ δ = u'.π j' (actF γ.val Z) ≫ b') ∧
        ((∃ γ' ∈ u'.Γ j', ∀ v, (γ' * γ).val *ᵥ v ∈ cuspSubspace₂ g one ↔ v ∈ cuspSubspace₂ g one) → δ ∈ c.Δ')
def Cor.Compat {l : ℕ} {R : Type} [CommRing R] {X Z : SmallScheme₂} {f : X ⟶ Sp R} {ω : Coc X} (c : Cor l f ω)
    {κ : Type} [Field κ] (h : Z ⟶ Sp κ) (b : Z ⟶ X) (m : ℕ) (s : ∀ i, Γ(Z, b ⁻¹ᵁ ω.U i)) : Prop :=
  ∀ (T : Type) [CommRing T] (y : Sp T ⟶ c.Y) (z₁ z₂ : Sp T ⟶ Z), z₁ ≫ b = y ≫ c.p₁ → z₂ ≫ b = y ≫ c.p₂ →
    z₁ ≫ h = z₂ ≫ h →
    ∀ i i' (h₁ : ⊤ ≤ z₁ ⁻¹ᵁ (b ⁻¹ᵁ ω.U i)) (h₂ : ⊤ ≤ z₂ ⁻¹ᵁ (b ⁻¹ᵁ ω.U i'))
      (h₃ : ⊤ ≤ y ⁻¹ᵁ (c.p₁ ⁻¹ᵁ ω.U i ⊓ c.p₂ ⁻¹ᵁ ω.U i')),
      evalAt _ _ h₁ (s i) = evalAt _ _ h₃ (c.θ i i' : Γ(c.Y, _)) ^ m * evalAt _ _ h₂ (s i')
def IsFibreCompactification (l n : ℕ) {κ : Type} [Field κ] {Z : SmallScheme₂} (h : Z ⟶ Sp κ) (U₀ : Z.Opens) : Prop :=
  ∃ (Zb : SmallScheme₂) (hb : Zb ⟶ Sp κ) (j : Z ⟶ Zb) (_ : IsOpenImmersion j) (V : Zb.Opens), EtaleCohomologyTheory.IsProj hb ∧ j ≫ hb = h ∧
    j ⁻¹ᵁ V = U₀ ∧ IsAffineOpen V ∧ EtaleCohomologyTheory.TrLe hb V n ∧
    ∀ x : Sp κ ⟶ Zb, x ≫ hb = 𝟙 _ → x (IsLocalRing.closedPoint κ) ∉ Set.range j →
      x (IsLocalRing.closedPoint κ) ∉ V → EtaleDuality.CorrespondenceFixedPointHypothesis l (Set.range j)ᶜ (V : Set Zb)ᶜ x
def MainAbs : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (l : ℕ) (R : Type) [CommRing R]
  [IsDomain R] [IsNoetherianRing R] [Algebra R ℂ] [FaithfulSMul R ℂ] (X XC : SmallScheme₂) [IsQuasiCompactSeparated X] (f : X ⟶ Sp R)
  [SmoothOfRelativeDimension (domainDim F) f] (ω : Coc X) (fC : XC ⟶ Sp ℂ) (b : XC ⟶ X) (u : Unif F fC ω b)
  (𝒞 : Type) (c : 𝒞 → Cor l f ω), IsPullback b fC f (specMapOfRingHom₂ (algebraMap R ℂ)) →
  (∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∃ G₀ 𝔖, IsSieg Γ G₀ 𝔖) →
  (∀ (j : u.J) (g : GL RankFourIndex F) (one : Bool) (T₀ : ℕ), IsUni g → ∃ (g' : GL RankFourIndex F) (T : ℕ) (x : 𝒞), IsUni g' ∧
    cuspSubspace₂ g' one = cuspSubspace₂ g one ∧ T₀ ≤ T ∧ (c x).Adapted u j g' one T) →
  ∃ r : R, r ≠ 0 ∧ ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (ρ : R →+* κ), ρ r ≠ 0 →
    ∀ (Z : SmallScheme₂) (h : Z ⟶ Sp κ) (a : Z ⟶ X), IsPullback a h f (specMapOfRingHom₂ ρ) →
    ∀ (m : ℕ) (s : ∀ i, Γ(Z, a ⁻¹ᵁ ω.U i)), 0 < m → ω.Sec a m s → (∀ x, (c x).Compat h a m s) →
      IsFibreCompactification l (domainDim F) h (ω.nz a s)
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
def sectionsStructureHom {A : Type} [CommRing A] {Z : SmallScheme₂} (h : Z ⟶ Sp A) (U : Z.Opens) : A →+* Γ(Z, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ h.appLE ⊤ U le_top).hom
def pointEvalRingHom {X : SmallScheme₂} {T : Type} [CommRing T] (x : Sp T ⟶ X) (U : X.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U) : Γ(X, U) →+* T :=
  (x.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of T)).hom).hom
theorem pointEvalRingHom_apply {X : SmallScheme₂} {T : Type} [CommRing T] (x : Sp T ⟶ X) (U : X.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U) (s : Γ(X, U)) :
    pointEvalRingHom x U h s = evalAt x U h s := rfl
section good
variable {X Z : SmallScheme₂} (ω : Coc X) (a : Z ⟶ X)
abbrev LocalSectionFamily₂ : Type := ∀ i, Γ(Z, a ⁻¹ᵁ ω.U i)
def IsRat (s t : LocalSectionFamily₂ ω a) (e : ℕ) (r : Γ(Z, ω.nz a s)) : Prop := ∀ i,
  restrictSection₂ (inf_le_left : a ⁻¹ᵁ ω.U i ⊓ ω.nz a s ≤ _) (t i) = restrictSection₂ inf_le_right r * restrictSection₂ inf_le_left (s i) ^ e
structure Good {A : Type} [CommRing A] (h : Z ⟶ Sp A) (k M : ℕ) (s : Fin M → LocalSectionFamily₂ ω a)
    (r : ∀ i, Fin M → Γ(Z, ω.nz a (s i))) (G : ∀ i, Finset Γ(Z, ω.nz a (s i))) : Prop where
  pos : 0 < k
  sec : ∀ i, ω.Sec a k (s i)
  rat : ∀ i j, IsRat ω a (s i) (s j) 1 (r i j)
  cov : ⨆ i, ω.nz a (s i) = ⊤
  fin : ∀ i, (MvPolynomial.eval₂Hom (sectionsStructureHom h (ω.nz a (s i))) (r i)).Finite
  aff : ∀ i, ∀ g ∈ G i, IsAffineOpen (Z.basicOpen g)
  sup : ∀ i, ⨆ g ∈ G i, Z.basicOpen g = ω.nz a (s i)
end good
structure CorrespondenceBaseChange₃ {l : ℕ} {R A : Type} [CommRing R] [CommRing A] {X Z : SmallScheme₂} {f : X ⟶ Sp R} {ω : Coc X}
    (c : Cor l f ω) (ρ : R →+* A) (h : Z ⟶ Sp A) (a : Z ⟶ X) where
  Y : SmallScheme₂
  g : Y ⟶ Sp A
  b : Y ⟶ c.Y
  sq : IsPullback b g (c.p₁ ≫ f) (specMapOfRingHom₂ ρ)
  q₁ : Y ⟶ Z
  q₂ : Y ⟶ Z
  q₁a : q₁ ≫ a = b ≫ c.p₁
  q₂a : q₂ ≫ a = b ≫ c.p₂
  q₁h : q₁ ≫ h = g
  q₂h : q₂ ≫ h = g
  σ : c.Δ → (Y ⟶ Y)
  σb : ∀ δ, σ δ ≫ b = b ≫ c.σ δ
  σq : ∀ δ, σ δ ≫ q₁ = q₁
structure ChartLocalData {l : ℕ} {R A : Type} [CommRing R] [CommRing A] {X Z : SmallScheme₂} {f : X ⟶ Sp R} {ω : Coc X}
    {c : Cor l f ω} {ρ : R →+* A} {h : Z ⟶ Sp A} {a : Z ⟶ X} (y : CorrespondenceBaseChange₃ c ρ h a) (U : Z.Opens)
    (G : Finset Γ(Z, U)) where
  V : y.Y.Opens
  le₁ : V ≤ y.q₁ ⁻¹ᵁ U
  le₂ : V ≤ y.q₂ ⁻¹ᵁ U
  β₁ : Γ(y.Y, y.q₁ ⁻¹ᵁ U)
  β₂ : Γ(y.Y, y.q₂ ⁻¹ᵁ U)
  e₁ : y.Y.basicOpen β₁ = V
  e₂ : y.Y.basicOpen β₂ = V
  int : ∀ g ∈ G, EtaleDuality.IsIntegralOverIdealPow ((Ideal.span (G : Set Γ(Z, U))).map (y.q₁.appLE U V le₁).hom) 2 (y.q₂.appLE U V le₂ g)
  free : ∀ δ, δ ∉ c.Δ' → ∃ t : Γ(y.Y, y.q₁ ⁻¹ᵁ U), IsUnit (restrictSection₂ le₁
    ((y.σ δ).appLE (y.q₁ ⁻¹ᵁ U) (y.q₁ ⁻¹ᵁ U) (by rw [← Scheme.Hom.comp_preimage, y.σq]) t - t))
def Contr {l : ℕ} {R A : Type} [CommRing R] [CommRing A] {X Z : SmallScheme₂} {f : X ⟶ Sp R} {ω : Coc X} {𝒞 : Type}
    (c : 𝒞 → Cor l f ω) (ρ : R →+* A) (h : Z ⟶ Sp A) (a : Z ⟶ X) (U : Z.Opens) (G : Finset Γ(Z, U)) : Prop :=
  ∃ (N : Type) (_ : Finite N) (x : N → 𝒞) (y : ∀ ν, CorrespondenceBaseChange₃ (c (x ν)) ρ h a) (d : ∀ ν, ChartLocalData (y ν) U G),
    ∀ χ : Γ(Z, U) →+* A, χ.comp (sectionsStructureHom h U) = RingHom.id A → (∀ g ∈ G, χ g = 0) →
      ∃ (ν : N) (χ' : Γ((y ν).Y, (d ν).V) →+* A), χ'.comp ((y ν).q₁.appLE U _ (d ν).le₁).hom = χ ∧
        χ'.comp ((y ν).q₂.appLE U _ (d ν).le₂).hom = χ
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def SiegAll (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∃ G₀ 𝔖, IsSieg Γ G₀ 𝔖
def CoreC : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (l : ℕ) (R : Type) [CommRing R]
  [Algebra R ℂ] (X XC : SmallScheme₂) [IsQuasiCompactSeparated X] (f : X ⟶ Sp R)
  [SmoothOfRelativeDimension (domainDim F) f] (ω : Coc X) (fC : XC ⟶ Sp ℂ) (b : XC ⟶ X) (u : Unif F fC ω b)
  (𝒞 : Type) (c : 𝒞 → Cor l f ω), IsPullback b fC f (specMapOfRingHom₂ (algebraMap R ℂ)) → SiegAll F →
  (∀ (j : u.J) (g : GL RankFourIndex F) (one : Bool) (T₀ : ℕ), IsUni g → ∃ (g' : GL RankFourIndex F) (T : ℕ) (x : 𝒞), IsUni g' ∧
    cuspSubspace₂ g' one = cuspSubspace₂ g one ∧ T₀ ≤ T ∧ (c x).Adapted u j g' one T) →
  ∃ (k M : ℕ) (s : Fin M → LocalSectionFamily₂ ω b) (r : ∀ i, Fin M → Γ(XC, ω.nz b (s i))) (G : ∀ i, Finset Γ(XC, ω.nz b (s i))),
    Good ω b fC k M s r G ∧ ∀ i, Contr c (algebraMap R ℂ) fC b (ω.nz b (s i)) (G i)
def HasBoundaryValues₂ (f : Frame₃ F → ℂ) : Prop := ∀ g : GL RankFourIndex F, IsUni g → ∃ v : BoundaryDatum F → ℂ,
  DifferentiableOn ℂ (fun z => v (some z)) {z | ∀ w, (z w).re < 0} ∧
  ∀ ζ δ, IsStandardSeq ζ δ → Tendsto (fun m => f (actF g.val (standardFrame₂ (ζ m)))) atTop (𝓝 (v δ))
def IsCusp (f : Frame₃ F → ℂ) : Prop := ∀ g : GL RankFourIndex F, IsUni g →
  ∀ ζ δ, IsStandardSeq ζ δ → Tendsto (fun m => f (actF g.val (standardFrame₂ (ζ m)))) atTop (𝓝 0)
def NoLim (Γ : Subgroup (GL RankFourIndex F)) (Z : ℕ → Frame₃ F) : Prop := ∀ (Z₀ : Frame₃ F) (φ : ℕ → ℕ) (γ : ℕ → GL RankFourIndex F)
  (h : ℕ → PlacewiseMatrixTwo F), IsNeg Z₀ → StrictMono φ → (∀ m, γ m ∈ Γ) → (∀ m, detProd (h m) ≠ 0) →
  ¬ Tendsto (fun m => changeFrame₃ (actF (γ m).val (Z (φ m))) (h m)) atTop (𝓝 Z₀)
structure IsFormFamilyWithoutCommonZero (Γ : Subgroup (GL RankFourIndex F)) (k : ℕ) {M : ℕ} (f : Fin M → Frame₃ F → ℂ) : Prop where
  mf : ∀ i, IsHermitianModularForm Γ k (f i)
  mod : ∃ Λ : Submodule (𝓞 F) (RankFourIndex → F), Λ.FG ∧ Submodule.span F (Λ : Set (RankFourIndex → F)) = ⊤ ∧ ∀ i, HasModerateGrowth₂ Λ k (f i)
  bv : ∀ i, HasBoundaryValues₂ (f i)
  int : ∀ Z, IsNeg Z → ∃ i, f i Z ≠ 0
  boundary₂ : ∀ g : GL RankFourIndex F, IsUni g → ∀ ζ δ, IsStandardSeq ζ δ →
    ∃ i, ¬ Tendsto (fun m => f i (actF g.val (standardFrame₂ (ζ m)))) atTop (𝓝 0)
  low : ∃ c : ℝ, 0 < c ∧ ∀ Z, IsNeg Z → ∃ i, c ≤ ‖f i Z‖ ^ 2 * petF Z ^ k
def AllF (P : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], P F
def EisensteinSeriesBoundaryValues : Prop := AllF fun F _ _ _ => SiegAll F → ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n L k, Arith Γ Λ n → IsSemi L → IsWt k →
  IsHermitianModularForm Γ k (poincareEisenstein Γ L k) ∧ HasModerateGrowth₂ Λ k (poincareEisenstein Γ L k) ∧ HasBoundaryValues₂ (poincareEisenstein Γ L k) ∧ ∀ g : GL RankFourIndex F, IsUni g → ∀ ζ δ, IsStandardSeq ζ δ →
    ¬ Tendsto (fun m => poincareEisenstein Γ L k (actF g.val (standardFrame₂ (ζ m)))) atTop (𝓝 0) →
    ∃ γ ∈ Γ, (cuspSubspace₂ g δ.isSome).map γ.val.mulVecLin ≤ planeRadical₂ L
def ExistsAdaptedSeries : Prop := AllF fun F _ _ _ => ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ g : GL RankFourIndex F, IsUni g →
  ∀ ζ δ, IsStandardSeq ζ δ → ∃ L k₀, IsSemi L ∧ planeRadical₂ L = cuspSubspace₂ g δ.isSome ∧ ∀ k, k₀ ≤ k → IsWt k →
    ¬ Tendsto (fun m => poincareEisenstein Γ L k (actF g.val (standardFrame₂ (ζ m)))) atTop (𝓝 0)
def StandardSequenceProperties : Prop := AllF fun F _ _ _ => (∀ ζ : PlacewiseMatrixTwo F, InDom ζ → ∀ g : GL RankFourIndex F, IsUni g → IsNeg (actF g.val (standardFrame₂ ζ))) ∧
  (∀ (Z : Frame₃ F) (g : GL RankFourIndex F), IsUni g → IsNeg Z → IsNeg (actF g.val Z)) ∧
  (∀ (Z : Frame₃ F) (h : PlacewiseMatrixTwo F), detProd h ≠ 0 → IsNeg Z → IsNeg (changeFrame₃ Z h)) ∧
  (∀ (g g' : GL RankFourIndex F) ζ δ, IsUni g → IsUni g' → IsStandardSeq ζ δ → cuspSubspace₂ g' δ.isSome = cuspSubspace₂ g δ.isSome →
    ∃ (ζ' : ℕ → PlacewiseMatrixTwo F) (δ' : BoundaryDatum F) (h : ℕ → PlacewiseMatrixTwo F), δ'.isSome = δ.isSome ∧ IsStandardSeq ζ' δ' ∧
      ∀ m, detProd (h m) ≠ 0 ∧ actF g.val (standardFrame₂ (ζ m)) = changeFrame₃ (actF g'.val (standardFrame₂ (ζ' m))) (h m)) ∧
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n (g : GL RankFourIndex F) ζ δ, Arith Γ Λ n → IsUni g → IsStandardSeq ζ δ →
    NoLim Γ fun m => actF g.val (standardFrame₂ (ζ m))
def familySupNorm₂ {M : ℕ} (f : Fin M → Frame₃ F → ℂ) (Z : Frame₃ F) : ℝ := ⨆ i, ‖f i Z‖
def CuspFormArcDecay : Prop := AllF fun F _ _ _ => SiegAll F → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (Γ Γ' : Subgroup (GL RankFourIndex F)) Λ n Λ' n',
  Arith Γ Λ n → Arith Γ' Λ' n' → Γ' ≤ Γ → ∀ (g : GL RankFourIndex F) (one : Bool) (T : ℕ) (p N : ℝ), IsUni g → 0 < T → 0 < p →
  N * p < c₀ * T ^ 2 → ∀ (k e m M : ℕ) (s : Fin M → Frame₃ F → ℂ) (f : Frame₃ F → ℂ) (L : Matrix RankFourIndex (Fin 2) F),
  IsFormFamilyWithoutCommonZero Γ k s → IsHermitianModularForm Γ (k * e) f → IsCusp f → (∃ C : ℝ, ∀ Z, IsNeg Z → ‖f Z‖ ≤ C * familySupNorm₂ s Z ^ e) →
  (∀ γ ∈ Γ', ∀ Z, IsNeg Z → f (actF (leviElement g one T) (actF γ.val Z)) = f (actF (leviElement g one T) Z)) →
  IsSemi L → planeRadical₂ L = cuspSubspace₂ g one → IsWt (k * m) →
  ∀ (Z : ℂ → Frame₃ F) (γ : GL RankFourIndex F) (x : ℕ → ℂ) (ε B : ℝ), DifferentiableOn ℂ Z {v | 0 < v.im} →
  (∀ v : ℂ, 0 < v.im → IsNeg (Z v)) → γ ∈ Γ →
  (∀ v : ℂ, 0 < v.im → ∃ h, detProd h ≠ 0 ∧ Z (v + p) = changeFrame₃ (actF γ.val (Z v)) h) →
  (∀ i, 0 < (x i).im ∧ |(x i).re| ≤ B) → Tendsto (fun i => (x i).im) atTop atTop → NoLim Γ (fun i => Z (x i)) →
  0 < ε → (∀ i, ε * familySupNorm₂ s (Z (x i)) ^ m ≤ ‖poincareEisenstein Γ' L (k * m) (Z (x i))‖) →
  ∃ C : ℝ, ∀ i, ‖f (actF (leviElement g one T) (Z (x i)))‖ ≤ C * Real.exp (-N * (x i).im) * familySupNorm₂ s (Z (x i)) ^ e
section alg
variable {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X} (u : Unif F f ω a)
def Unif.Rep (m : ℕ) (s : LocalSectionFamily₂ ω a) (φ : u.J → Frame₃ F → ℂ) : Prop :=
  ∀ i j Z (h : ⊤ ≤ u.π j Z ⁻¹ᵁ (a ⁻¹ᵁ ω.U i)), IsNeg Z → evalAt _ _ h (s i) = φ j Z * u.φ i j Z ^ m
structure Unif.Fam (k M : ℕ) (s : Fin M → LocalSectionFamily₂ ω a) (φ : Fin M → u.J → Frame₃ F → ℂ) : Prop where
  pos : 0 < k
  sec : ∀ i, ω.Sec a k (s i)
  rep : ∀ i, u.Rep k (s i) (φ i)
  fam : ∀ j, IsFormFamilyWithoutCommonZero (u.Γ j) (2 * k) fun i => φ i j
  fib : ∀ t : Fin M → ℂ, {y : Sp ℂ ⟶ Y | ∃ j Z, ∃ c : ℂ, IsNeg Z ∧ u.π j Z = y ∧ ∀ i, φ i j Z = c * t i}.Finite
end alg
def ForAllUniformisations (P : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (X Y : SmallScheme₂) (f : Y ⟶ Sp ℂ) (ω : Coc X) (a : Y ⟶ X),
    Unif F f ω a → Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (X Y : SmallScheme₂) [IsQuasiCompactSeparated Y]
  (f : Y ⟶ Sp ℂ) [SmoothOfRelativeDimension (domainDim F) f] (ω : Coc X) (a : Y ⟶ X) [IsAffineHom a] (u : Unif F f ω a),
  P F X Y f ω a u
open Classical in
def EisensteinSeriesAreSections : Prop := ForAllUniformisations fun F _ _ _ _ _ _ ω a u => SiegAll F → ∀ j L m, IsSemi L → IsWt (2 * m) →
  ∃ s, ω.Sec a m s ∧ u.Rep m s fun j' Z => if j' = j then poincareEisenstein (u.Γ j) L (2 * m) Z else 0
def SectionsAreForms : Prop := ForAllUniformisations fun F _ _ _ _ _ _ ω a u => ∀ m s, ω.Sec a m s →
  ∃ φ : u.J → Frame₃ F → ℂ, (∀ j, IsHermitianModularForm (u.Γ j) (2 * m) (φ j)) ∧ u.Rep m s φ
def ExistsSectionFamily : Prop := ForAllUniformisations fun F _ _ _ _ _ _ _ _ u => SiegAll F → ∃ k M s φ, u.Fam k M s φ
def UniformisationContinuousOpen : Prop := ForAllUniformisations fun F _ _ _ _ Y _ _ _ u =>
  (∀ j (Z : ℕ → Frame₃ F) Z₀ (U : Y.Opens) (h₀ : ⊤ ≤ u.π j Z₀ ⁻¹ᵁ U), (∀ m, IsNeg (Z m)) → IsNeg Z₀ →
    Tendsto Z atTop (𝓝 Z₀) → (∀ᶠ m in atTop, ⊤ ≤ u.π j (Z m) ⁻¹ᵁ U) ∧ ∀ (h : ∀ m, ⊤ ≤ u.π j (Z m) ⁻¹ᵁ U) (t : Γ(Y, U)),
      Tendsto (fun m => evalAt _ _ (h m) t) atTop (𝓝 (evalAt _ _ h₀ t))) ∧
  ∀ j j₀ (Z : ℕ → Frame₃ F) Z₀ (U : Y.Opens) (h₀ : ⊤ ≤ u.π j₀ Z₀ ⁻¹ᵁ U) (h : ∀ m, ⊤ ≤ u.π j (Z m) ⁻¹ᵁ U),
    IsAffineOpen U → (∀ m, IsNeg (Z m)) → IsNeg Z₀ →
    (∀ t : Γ(Y, U), Tendsto (fun m => evalAt _ _ (h m) t) atTop (𝓝 (evalAt _ _ h₀ t))) → ¬ NoLim (u.Γ j) Z
def BranchLiftsWithMonodromy : Prop := ForAllUniformisations fun F _ _ _ _ Y f _ _ u => ∀ (e D : ℕ) (T : Type) [CommRing T] [Algebra ℂ T]
  (P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] T) (η : MvPolynomial (Fin (e + 1)) ℂ) (hη : IsUnit (P η)) (y : Sp T ⟶ Y),
  y ≫ f = specMapOfRingHom₂ (algebraMap ℂ T) →
  (IsLocalization.Away.lift (S := Localization.Away η) η (g := P.toRingHom) hη).Finite →
  (IsLocalization.Away.lift (S := Localization.Away η) η (g := P.toRingHom) hη).Etale →
  (∀ c : Fin (e + 1) → ℂ, {χ : T →ₐ[ℂ] ℂ | ∀ i, χ (P (MvPolynomial.X i)) = c i}.ncard ≤ D) →
  ∀ (c : Fin (e + 1) → ℂ) (ε : ℝ), 0 < ε →
  (∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → MvPolynomial.eval (c + Pi.single 0 s) η ≠ 0) →
  ∃ (B : Type) (_ : Finite B) (j : B → u.J) (Z : B → ℂ → Frame₃ F) (γ : B → GL RankFourIndex F),
    (∀ β, DifferentiableOn ℂ (Z β) {v | 0 < v.im} ∧ γ β ∈ u.Γ (j β) ∧ ∀ v : ℂ, 0 < v.im → IsNeg (Z β v) ∧
      ∃ h, detProd h ≠ 0 ∧ Z β (v + (D.factorial : ℝ)) = changeFrame₃ (actF (γ β).val (Z β v)) h) ∧
    ∀ (χ : T →ₐ[ℂ] ℂ) (v : ℂ), 0 < v.im →
      (∀ i, χ (P (MvPolynomial.X i)) = (c + Pi.single 0 (ε * Complex.exp (2 * Real.pi * Complex.I * v)) : Fin (e + 1) → ℂ) i) →
      ∃ β, u.π (j β) (Z β v) = specMapOfRingHom₂ χ.toRingHom ≫ y
def IntegralOfBoundedOnLines : Prop := ∀ (e N : ℕ) (B : Type) [CommRing B] [IsDomain B] [Algebra ℂ B]
  (P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] B) (η : MvPolynomial (Fin (e + 1)) ℂ) (g₀ : MvPolynomial (Fin e) ℂ) (G₀ : B),
  Function.Injective P → P.toRingHom.Finite → (MvPolynomial.finSuccEquiv ℂ e η).Monic → g₀ ≠ 0 →
  (∀ (c : Fin e → ℂ) (R : ℝ), MvPolynomial.eval c g₀ ≠ 0 → ∃ C : ℝ, ∀ χ : B →ₐ[ℂ] ℂ,
    (∀ i, χ (P (MvPolynomial.X (Fin.succ i))) = c i) → ‖χ (P (MvPolynomial.X 0))‖ ≤ R → χ (P η) ≠ 0 →
    ‖χ G₀‖ ≤ C * ‖χ (P η)‖ ^ N) →
  ∃ (d : ℕ) (a : ℕ → MvPolynomial (Fin (e + 1)) ℂ),
    G₀ ^ d + ∑ i ∈ Finset.range d, P (a i * η ^ (N * (d - i))) * G₀ ^ i = 0
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
section
variable {l : ℕ} {R : Type} [CommRing R] {X : SmallScheme₂} {f : X ⟶ Sp R} {ω : Coc X} {𝒞 : Type}
def CorrespondenceBaseChange₃.actionOnPreimageFunctions {A : Type} [CommRing A] {Z : SmallScheme₂} {c : Cor l f ω} {ρ : R →+* A} {h : Z ⟶ Sp A} {a : Z ⟶ X}
    (y : CorrespondenceBaseChange₃ c ρ h a) (U : Z.Opens) (δ : c.Δ) : Γ(y.Y, y.q₁ ⁻¹ᵁ U) →+* Γ(y.Y, y.q₁ ⁻¹ᵁ U) :=
  ((y.σ δ).appLE (y.q₁ ⁻¹ᵁ U) (y.q₁ ⁻¹ᵁ U) (by rw [← Scheme.Hom.comp_preimage, y.σq])).hom
def FibreCompactificationProperty (c : 𝒞 → Cor l f ω) {A : Type} [CommRing A] (ρ : R →+* A) {Z : SmallScheme₂} (h : Z ⟶ Sp A) (a : Z ⟶ X) : Prop :=
  ∃ (k M : ℕ) (s : Fin M → LocalSectionFamily₂ ω a) (r : ∀ i, Fin M → Γ(Z, ω.nz a (s i))) (G : ∀ i, Finset Γ(Z, ω.nz a (s i))),
    Good ω a h k M s r G ∧ ∀ i, Contr c ρ h a (ω.nz a (s i)) (G i)
structure FibreModelData (c : 𝒞 → Cor l f ω) {S : Type} [CommRing S] (ρ : R →+* S) {Z : SmallScheme₂} (h : Z ⟶ Sp S) (a : Z ⟶ X) where
  k : ℕ
  M : ℕ
  s : Fin M → LocalSectionFamily₂ ω a
  r : ∀ i, Fin M → Γ(Z, ω.nz a (s i))
  G : ∀ i, Finset Γ(Z, ω.nz a (s i))
  pos : 0 < k
  sec : ∀ i, ω.Sec a k (s i)
  rat : ∀ i j, IsRat ω a (s i) (s j) 1 (r i j)
  N : Fin M → Type
  fin : ∀ i, Finite (N i)
  x : ∀ i, N i → 𝒞
  y : ∀ i ν, CorrespondenceBaseChange₃ (c (x i ν)) ρ h a
  β₁ : ∀ i ν, Γ((y i ν).Y, (y i ν).q₁ ⁻¹ᵁ ω.nz a (s i))
  β₂ : ∀ i ν, Γ((y i ν).Y, (y i ν).q₂ ⁻¹ᵁ ω.nz a (s i))
  t : ∀ i ν, (c (x i ν)).Δ → Γ((y i ν).Y, (y i ν).q₁ ⁻¹ᵁ ω.nz a (s i))
variable {c : 𝒞 → Cor l f ω} {S : Type} [CommRing S] {ρ : R →+* S} {Z : SmallScheme₂} {h : Z ⟶ Sp S} {a : Z ⟶ X}
abbrev FibreModelData.U (m : FibreModelData c ρ h a) (i : Fin m.M) : Z.Opens := ω.nz a (m.s i)
structure FibreModelData.Fib (m : FibreModelData c ρ h a) {A : Type} [CommRing A] (φ : S →+* A) {Z' : SmallScheme₂} (h' : Z' ⟶ Sp A)
    (e : Z' ⟶ Z) where
  sq : IsPullback e h' h (specMapOfRingHom₂ φ)
  y : ∀ i ν, CorrespondenceBaseChange₃ (c (m.x i ν)) (φ.comp ρ) h' (e ≫ a)
  eY : ∀ i ν, (y i ν).Y ⟶ (m.y i ν).Y
  sqY : ∀ i ν, IsPullback (eY i ν) (y i ν).g (m.y i ν).g (specMapOfRingHom₂ φ)
  fibreIso_comp_base : ∀ i ν, eY i ν ≫ (m.y i ν).b = (y i ν).b
  eY₁ : ∀ i ν, eY i ν ≫ (m.y i ν).q₁ = (y i ν).q₁ ≫ e
  eY₂ : ∀ i ν, eY i ν ≫ (m.y i ν).q₂ = (y i ν).q₂ ≫ e
  eYσ : ∀ i ν δ, eY i ν ≫ (m.y i ν).σ δ = (y i ν).σ δ ≫ eY i ν
open Classical in
def FibreModelData.G' (m : FibreModelData c ρ h a) {Z' : SmallScheme₂} (e : Z' ⟶ Z) (i : Fin m.M) : Finset Γ(Z', e ⁻¹ᵁ m.U i) :=
  (m.G i).image (e.app (m.U i))
structure FibreModelData.Fib.BaseChangedFibreProperties {m : FibreModelData c ρ h a} {A : Type} [CommRing A] {φ : S →+* A} {Z' : SmallScheme₂} {h' : Z' ⟶ Sp A}
    {e : Z' ⟶ Z} (F : m.Fib φ h' e) : Prop where
  cov : ⨆ i, e ⁻¹ᵁ m.U i = ⊤
  fin : ∀ i, (MvPolynomial.eval₂Hom (sectionsStructureHom h' (e ⁻¹ᵁ m.U i)) fun j => e.app (m.U i) (m.r i j)).Finite
  aff : ∀ i, ∀ g ∈ m.G' e i, IsAffineOpen (Z'.basicOpen g)
  sup : ∀ i, ⨆ g ∈ m.G' e i, Z'.basicOpen g = e ⁻¹ᵁ m.U i
  loc : ∀ i, ∃ d : ∀ ν, ChartLocalData (F.y i ν) (e ⁻¹ᵁ m.U i) (m.G' e i),
    (∀ ν, (d ν).β₁ = (F.eY i ν).appLE _ _ (by
        rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, F.eY₁]) (m.β₁ i ν) ∧
      (d ν).β₂ = (F.eY i ν).appLE _ _ (by
        rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, F.eY₂]) (m.β₂ i ν) ∧
      ∀ δ, δ ∉ (c (m.x i ν)).Δ' → ∀ t' : Γ((F.y i ν).Y, (F.y i ν).q₁ ⁻¹ᵁ (e ⁻¹ᵁ m.U i)),
        t' = (F.eY i ν).appLE _ _ (by
          rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, F.eY₁]) (m.t i ν δ) →
        IsUnit (restrictSection₂ (d ν).le₁ ((F.y i ν).actionOnPreimageFunctions (e ⁻¹ᵁ m.U i) δ t' - t'))) ∧
    ∀ χ : Γ(Z', e ⁻¹ᵁ m.U i) →+* A, χ.comp (sectionsStructureHom h' _) = RingHom.id A → (∀ g ∈ m.G' e i, χ g = 0) →
      ∃ (ν : m.N i) (χ' : Γ((F.y i ν).Y, (d ν).V) →+* A),
        χ'.comp ((F.y i ν).q₁.appLE _ _ (d ν).le₁).hom = χ ∧ χ'.comp ((F.y i ν).q₂.appLE _ _ (d ν).le₂).hom = χ
end
def ForAllCorrespondenceData (P : ∀ (l : ℕ) (R : Type) [CommRing R] (X : SmallScheme₂) (f : X ⟶ Sp R) (ω : Coc X) (𝒞 : Type),
    (𝒞 → Cor l f ω) → Prop) : Prop := ∀ (l n : ℕ) (R : Type) [CommRing R] (X : SmallScheme₂) [IsQuasiCompactSeparated X] (f : X ⟶ Sp R)
  [SmoothOfRelativeDimension n f] (ω : Coc X) (𝒞 : Type) (c : 𝒞 → Cor l f ω), P l R X f ω 𝒞 c
def DescendsToFgSubring : Prop := ForAllCorrespondenceData fun _ R _ X f _ _ c => ∀ [IsDomain R] [Algebra R ℂ] [FaithfulSMul R ℂ] (XC : SmallScheme₂)
  (fC : XC ⟶ Sp ℂ) (b : XC ⟶ X), IsPullback b fC f (specMapOfRingHom₂ (algebraMap R ℂ)) → FibreCompactificationProperty c (algebraMap R ℂ) fC b →
  ∃ (S : Subalgebra R ℂ) (Z : SmallScheme₂) (h : Z ⟶ Sp S) (a : Z ⟶ X) (m : FibreModelData c (algebraMap R S) h a) (e : XC ⟶ Z)
    (F : m.Fib (algebraMap S ℂ) fC e), S.FG ∧ IsPullback a h f (specMapOfRingHom₂ (algebraMap R S)) ∧ F.BaseChangedFibreProperties
def SpreadFibreProperty : Prop := ForAllCorrespondenceData fun _ R _ X f _ _ c => ∀ (S A : Type) [CommRing S] [CommRing A] (ρ : R →+* S) (φ : S →+* A)
  (Z Z' : SmallScheme₂) (h : Z ⟶ Sp S) (a : Z ⟶ X) (h' : Z' ⟶ Sp A) (e : Z' ⟶ Z) (m : FibreModelData c ρ h a),
  IsPullback a h f (specMapOfRingHom₂ ρ) → IsPullback e h' h (specMapOfRingHom₂ φ) →
  Nonempty (m.Fib φ h' e) ∧ ∀ F : m.Fib φ h' e, F.BaseChangedFibreProperties → FibreCompactificationProperty c (φ.comp ρ) h' (e ≫ a)
def FibreConditionIsGeneric : Prop := ForAllCorrespondenceData fun _ R _ X f _ _ c => ∀ (S : Type) [CommRing S] [IsDomain S] [IsNoetherianRing S]
  [Algebra S ℂ] [FaithfulSMul S ℂ] (ρ : R →+* S) (Z ZC : SmallScheme₂) (h : Z ⟶ Sp S) (a : Z ⟶ X) (hC : ZC ⟶ Sp ℂ)
  (eC : ZC ⟶ Z) (m : FibreModelData c ρ h a) (FC : m.Fib (algebraMap S ℂ) hC eC), IsPullback a h f (specMapOfRingHom₂ ρ) → FC.BaseChangedFibreProperties →
  ∃ s : S, s ≠ 0 ∧ ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (φ : S →+* κ), φ s ≠ 0 →
    ∀ (Z' : SmallScheme₂) (h' : Z' ⟶ Sp κ) (e : Z' ⟶ Z) (F : m.Fib φ h' e), F.BaseChangedFibreProperties
def ChevalleyPointsOverGenericPoints : Prop := ∀ (R S : Type) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S]
  [FaithfulSMul R S] [Algebra.FiniteType R S] (s : S), s ≠ 0 → ∃ r : R, r ≠ 0 ∧ ∀ (κ : Type) [Field κ]
  [IsAlgClosed κ] (ρ : R →+* κ), ρ r ≠ 0 → ∃ φ : S →+* κ, φ s ≠ 0 ∧ φ.comp (algebraMap R S) = ρ
def Spread : Prop := ForAllCorrespondenceData fun _ R _ X f _ _ c => ∀ [IsDomain R] [IsNoetherianRing R] [Algebra R ℂ]
  [FaithfulSMul R ℂ] (XC : SmallScheme₂) (fC : XC ⟶ Sp ℂ) (b : XC ⟶ X), IsPullback b fC f (specMapOfRingHom₂ (algebraMap R ℂ)) →
  FibreCompactificationProperty c (algebraMap R ℂ) fC b → ∃ r : R, r ≠ 0 ∧ ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (ρ : R →+* κ),
    ρ r ≠ 0 → ∀ (Z : SmallScheme₂) (h : Z ⟶ Sp κ) (a : Z ⟶ X), IsPullback a h f (specMapOfRingHom₂ ρ) → FibreCompactificationProperty c ρ h a
def Assemble : Prop := ∀ (l n : ℕ) (R : Type) [CommRing R] (X : SmallScheme₂) [IsQuasiCompactSeparated X] (f : X ⟶ Sp R)
  [SmoothOfRelativeDimension n f] (ω : Coc X) (𝒞 : Type) (c : 𝒞 → Cor l f ω) (κ : Type) [Field κ] [IsAlgClosed κ]
  (ρ : R →+* κ) (Z : SmallScheme₂) (h : Z ⟶ Sp κ) (a : Z ⟶ X), IsPullback a h f (specMapOfRingHom₂ ρ) → FibreCompactificationProperty c ρ h a →
  ∀ (m : ℕ) (s : LocalSectionFamily₂ ω a), 0 < m → ω.Sec a m s → (∀ x, (c x).Compat h a m s) → IsFibreCompactification l n h (ω.nz a s)
theorem mainAbs_of (h₁ : CoreC) (h₂ : Spread) (h₃ : Assemble) : MainAbs := by
  intro F _ _ _ l R _ _ _ _ _ X XC _ f _ ω fC b u 𝒞 c hb hS hA
  obtain ⟨r, hr, H⟩ := h₂ l (domainDim F) R X f ω 𝒞 c XC fC b hb (h₁ F l R X XC f ω fC b u 𝒞 c hb hS hA)
  exact ⟨r, hr, fun κ _ _ ρ hρ Z h a ha m s hm hs hc =>
    h₃ l (domainDim F) R X f ω 𝒞 c κ ρ Z h a ha (H κ ρ hρ Z h a ha) m s hm hs hc⟩
def IsRingBaseChange {S A B C : Type} [CommRing S] [CommRing A] [CommRing B] [CommRing C] (φ : S →+* A) (j : S →+* B)
    (k : A →+* C) (m : B →+* C) : Prop :=
  IsPushout (CommRingCat.ofHom φ) (CommRingCat.ofHom j) (CommRingCat.ofHom k) (CommRingCat.ofHom m)
def HoldsGenericallyOnBase (S : Type) [CommRing S] (P : ∀ (κ : Type) [Field κ], (S →+* κ) → Prop) : Prop :=
  ∃ s : S, s ≠ 0 ∧ ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (φ : S →+* κ), φ s ≠ 0 → P κ φ
def HoldsOnGenericFibres {S : Type} [CommRing S] {Z : SmallScheme₂} (h : Z ⟶ Sp S)
    (P : ∀ (κ : Type) [Field κ] (Z' : SmallScheme₂), (S →+* κ) → (Z' ⟶ Sp κ) → (Z' ⟶ Z) → Prop) : Prop :=
  HoldsGenericallyOnBase S fun κ _ φ => ∀ (Z' : SmallScheme₂) (h' : Z' ⟶ Sp κ) (e : Z' ⟶ Z), IsPullback e h' h (specMapOfRingHom₂ φ) → P κ Z' φ h' e
def ForAllComplexBaseChanges (P : ∀ (S : Type) [CommRing S] [Algebra S ℂ] (Z ZC : SmallScheme₂), (Z ⟶ Sp S) → (ZC ⟶ Sp ℂ) → (ZC ⟶ Z) → Prop) :
    Prop := ∀ (S : Type) [CommRing S] [IsDomain S] [IsNoetherianRing S] [Algebra S ℂ] [FaithfulSMul S ℂ] (Z ZC : SmallScheme₂)
  [IsQuasiCompactSeparated Z] (h : Z ⟶ Sp S) [LocallyOfFiniteType h] (hC : ZC ⟶ Sp ℂ) (eC : ZC ⟶ Z),
  IsPullback eC hC h (specMapOfRingHom₂ (algebraMap S ℂ)) → P S Z ZC h hC eC
def FlatBaseChangeSections : Prop := ForAllComplexBaseChanges fun S _ _ Z _ h hC eC => ∀ U : Z.Opens,
  IsRingBaseChange (algebraMap S ℂ) (sectionsStructureHom h U) (sectionsStructureHom hC (eC ⁻¹ᵁ U)) (eC.app U).hom
def GLe : Prop := ForAllComplexBaseChanges fun _ _ _ Z _ h _ eC => ∀ U W : Z.Opens, eC ⁻¹ᵁ U ≤ eC ⁻¹ᵁ W →
  HoldsOnGenericFibres h fun _ _ _ _ _ e => e ⁻¹ᵁ U ≤ e ⁻¹ᵁ W
def AffineOpenOnGenericFibres : Prop := ForAllComplexBaseChanges fun _ _ _ Z _ h _ eC => ∀ U : Z.Opens, IsAffineOpen (eC ⁻¹ᵁ U) →
  HoldsOnGenericFibres h fun _ _ _ _ _ e => IsAffineOpen (e ⁻¹ᵁ U)
def SectionsCommuteWithGenericBaseChange : Prop := ForAllComplexBaseChanges fun S _ _ Z ZC h hC eC => ∀ (U : Z.Opens) (G T : Finset Γ(Z, U)),
  (∀ g ∈ G, IsAffineOpen (ZC.basicOpen (eC.app U g))) → (⨆ g ∈ G, ZC.basicOpen (eC.app U g)) = eC ⁻¹ᵁ U →
  (sectionsStructureHom hC (eC ⁻¹ᵁ U)).FiniteType →
  ∃ (B : Subring Γ(Z, U)) (j : S →+* B), B.subtype.comp j = sectionsStructureHom h U ∧ j.FiniteType ∧ (∀ t ∈ T, t ∈ B) ∧
    IsRingBaseChange (algebraMap S ℂ) j (sectionsStructureHom hC (eC ⁻¹ᵁ U)) ((eC.app U).hom.comp B.subtype) ∧
    HoldsOnGenericFibres h fun _ _ _ φ h' e => IsRingBaseChange φ j (sectionsStructureHom h' (e ⁻¹ᵁ U)) ((e.app U).hom.comp B.subtype)
def AllR (P : ∀ (S : Type) [CommRing S] [Algebra S ℂ], Prop) : Prop := ∀ (S : Type) [CommRing S] [IsDomain S]
  [IsNoetherianRing S] [Algebra S ℂ] [FaithfulSMul S ℂ], P S
def RegularElementsStayRegular : Prop := ∀ (S B : Type) [CommRing S] [IsDomain S] [IsNoetherianRing S] [CommRing B] (j : S →+* B) (a : B),
  j.FiniteType → (∀ y, a * y = 0 → ∃ s, s ≠ 0 ∧ j s * y = 0) → HoldsGenericallyOnBase S fun κ _ φ =>
    ∀ (C : Type) [CommRing C] (k : κ →+* C) (m : B →+* C), IsRingBaseChange φ j k m → IsSMulRegular C (m a)
def IntegralityDescendsFromComplex : Prop := AllR fun S _ _ => ∀ (B BC : Type) [CommRing B] [CommRing BC] (j : S →+* B) (kC : ℂ →+* BC)
  (mC : B →+* BC), IsRingBaseChange (algebraMap S ℂ) j kC mC →
  (∀ (I : Ideal B) (M : ℕ) (a : B), EtaleDuality.IsIntegralOverIdealPow (I.map mC) M (mC a) → HoldsGenericallyOnBase S fun κ _ φ =>
    ∀ (C : Type) [CommRing C] (k : κ →+* C) (m : B →+* C), m.comp j = k.comp φ → EtaleDuality.IsIntegralOverIdealPow (I.map m) M (m a)) ∧
  ∀ (M : ℕ) (r : Fin M → B), j.FiniteType → (MvPolynomial.eval₂Hom kC fun i => mC (r i)).Finite → HoldsGenericallyOnBase S fun κ _ φ =>
    ∀ (C : Type) [CommRing C] (k : κ →+* C) (m : B →+* C), IsRingBaseChange φ j k m →
      (MvPolynomial.eval₂Hom k fun i => m (r i)).Finite
def ChevalleyFixedPointsOverBoundary : Prop := AllR fun S _ _ => ∀ (A : Type) [CommRing A] (j : S →+* A) (G : Finset A) (N : Type) [Finite N]
  (C : N → Type) [∀ ν, CommRing (C ν)] (q₁ q₂ : ∀ ν, A →+* C ν), j.FiniteType → (∀ ν, ((q₁ ν).comp j).FiniteType) →
  (∀ ν, (q₂ ν).comp j = (q₁ ν).comp j) →
  (∀ χ : A →+* ℂ, χ.comp j = algebraMap S ℂ → (∀ g ∈ G, χ g = 0) →
    ∃ (ν : N) (χ' : C ν →+* ℂ), χ'.comp (q₁ ν) = χ ∧ χ'.comp (q₂ ν) = χ) →
  HoldsGenericallyOnBase S fun κ _ φ => ∀ χ : A →+* κ, χ.comp j = φ → (∀ g ∈ G, χ g = 0) →
    ∃ (ν : N) (χ' : C ν →+* κ), χ'.comp (q₁ ν) = χ ∧ χ'.comp (q₂ ν) = χ
def RDepth : Prop := ∀ (B : Type) [CommRing B] [IsNoetherianRing B] (I : Ideal B),
  (∀ y, (∀ x ∈ I, x * y = 0) → y = 0) →
  (∀ a ∈ I, IsSMulRegular B a → ∀ y, (∀ x ∈ I, a ∣ x * y) → a ∣ y) →
  ∃ a₁ ∈ I, ∃ a₂ ∈ I, IsSMulRegular B a₁ ∧ IsSMulRegular (B ⧸ Ideal.span {a₁}) a₂
def QuasiAffineHartogs : Prop := (∀ (Z : SmallScheme₂) [IsQuasiCompactSeparated Z] (U : Z.Opens) (G : Finset Γ(Z, U)), (∀ g ∈ G, IsAffineOpen (Z.basicOpen g)) →
    (⨆ g ∈ G, Z.basicOpen g) = U → (∀ y, (∀ x ∈ Ideal.span (G : Set Γ(Z, U)), x * y = 0) → y = 0) ∧
    ∀ a ∈ Ideal.span (G : Set Γ(Z, U)), IsSMulRegular Γ(Z, U) a →
      ∀ y, (∀ x ∈ Ideal.span (G : Set Γ(Z, U)), a ∣ x * y) → a ∣ y) ∧
  ∀ (Z : SmallScheme₂) [IsQuasiCompactSeparated Z] (U : Z.Opens) (B : Type) [CommRing B] (m : B →+* Γ(Z, U)) (G : Finset B) (a₁ a₂ : B),
    (⨆ g ∈ G, Z.basicOpen (m g)) = U →
    (∀ g ∈ G, letI := ((Z.presheaf.map (homOfLE (Z.basicOpen_le (m g))).op).hom.comp m).toAlgebra
      IsLocalization.Away g Γ(Z, Z.basicOpen (m g))) →
    a₁ ∈ Ideal.span (G : Set B) → a₂ ∈ Ideal.span (G : Set B) → IsSMulRegular B a₁ →
    IsSMulRegular (B ⧸ Ideal.span {a₁}) a₂ → Function.Bijective m
end UniformisedCompactification
end
end
section
open Filter Topology MvPolynomial
noncomputable section
namespace UniformisedCompactification
def IdealIntegralDependenceProperties : Prop :=
  (∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (I : Ideal R) (M : ℕ) (a : R),
    EtaleDuality.IsIntegralOverIdealPow I M a → EtaleDuality.IsIntegralOverIdealPow (I.map φ) M (φ a)) ∧
  (∀ (R : Type) [CommRing R] (I : Ideal R) (M : ℕ) (a c : R), EtaleDuality.IsIntegralOverIdealPow I M a → EtaleDuality.IsIntegralOverIdealPow I M (c * a)) ∧
  (∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsReduced R] (I : Ideal R) (M : ℕ) (a : R),
    (∀ q ∈ minimalPrimes R, EtaleDuality.IsIntegralOverIdealPow (I.map (Ideal.Quotient.mk q)) M (Ideal.Quotient.mk q a)) → EtaleDuality.IsIntegralOverIdealPow I M a) ∧
  ∀ (D K : Type) [CommRing D] [IsDomain D] [Field K] [Algebra D K] [IsFractionRing D K] (G : Finset D) (M : ℕ) (a : D),
    (∃ g ∈ G, g ≠ 0) → (∀ g ∈ G, g ≠ 0 → IsIntegral
      (Algebra.adjoin D ((fun x => algebraMap D K x / algebraMap D K g) '' (G : Set D)))
      (algebraMap D K a / algebraMap D K g ^ M)) → EtaleDuality.IsIntegralOverIdealPow (Ideal.span (G : Set D)) M a
def OpenMeetingComponentsIsDense : Prop := ∀ (B : Type) [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B] (G : Set B),
  (∀ p ∈ minimalPrimes B, ∃ g ∈ G, g ∉ p) → ∀ χ : B →ₐ[ℂ] ℂ, ∃ x : ℕ → (B →ₐ[ℂ] ℂ),
    (∀ n, ∃ g ∈ G, x n g ≠ 0) ∧ ∀ b, Tendsto (fun n => x n b) atTop (𝓝 (χ b))
def FiniteMapsAreProper : Prop := ∀ (ι B : Type) [Finite ι] [CommRing B] [Algebra ℂ B] (P : MvPolynomial ι ℂ →ₐ[ℂ] B),
  P.toRingHom.Finite →
  (∀ (b : B) (R : ℝ), ∃ C : ℝ, ∀ χ : B →ₐ[ℂ] ℂ, (∀ i, ‖χ (P (X i))‖ ≤ R) → ‖χ b‖ ≤ C) ∧
  (∀ (x : ℕ → (B →ₐ[ℂ] ℂ)) (R : ℝ), (∀ n i, ‖x n (P (X i))‖ ≤ R) → ∃ (χ : B →ₐ[ℂ] ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
    ∀ b, Tendsto (fun n => x (φ n) b) atTop (𝓝 (χ b))) ∧
  (∀ (x : ℕ → ℝ → (B →ₐ[ℂ] ℂ)) (c : ι → ℂ) (χ₀ χ₁ : B →ₐ[ℂ] ℂ),
    (∀ n b, ContinuousOn (fun t => x n t b) (Set.Icc 0 1)) →
    (∀ t : ℕ → ℝ, (∀ n, t n ∈ Set.Icc (0 : ℝ) 1) → ∀ i, Tendsto (fun n => x n (t n) (P (X i))) atTop (𝓝 (c i))) →
    (∀ b, Tendsto (fun n => x n 0 b) atTop (𝓝 (χ₀ b))) → (∀ b, Tendsto (fun n => x n 1 b) atTop (𝓝 (χ₁ b))) →
    χ₀ = χ₁) ∧
  ∀ b : B, ∃ D : ℕ, 0 < D ∧ ∀ (x : ℕ → (B →ₐ[ℂ] ℂ)) (c : ι → ℂ) (d : ℕ → ℝ),
    (∀ n i, ‖x n (P (X i)) - c i‖ ≤ d n) → Tendsto d atTop (𝓝 0) → Tendsto (fun n => x n b) atTop (𝓝 0) →
    ∃ C : ℝ, ∀ᶠ n in atTop, ‖x n b‖ ^ D ≤ C * d n
def TNoeth : Prop := ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] (g : A), g ≠ 0 →
  IsUnit g ∨ ∃ (e D : ℕ) (P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] A) (η : MvPolynomial (Fin (e + 1)) ℂ),
    Function.Injective P ∧ P.toRingHom.Finite ∧ (finSuccEquiv ℂ e η).Monic ∧ g ∣ P η ∧
    (Localization.awayMap P.toRingHom η).Etale ∧
    ∀ c : Fin (e + 1) → ℂ, {χ : A →ₐ[ℂ] ℂ | ∀ i, χ (P (X i)) = c i}.Finite ∧
      {χ : A →ₐ[ℂ] ℂ | ∀ i, χ (P (X i)) = c i}.ncard ≤ D
def integralClosureAdjoin {Γ : Type} [CommRing Γ] [Algebra ℂ Γ] {M : ℕ} (r : Fin M → Γ) : Subalgebra ℂ Γ :=
  (integralClosure (Algebra.adjoin ℂ (Set.range r)) Γ).restrictScalars ℂ
structure QuasiAffineChartData {Γ : Type} [CommRing Γ] [Algebra ℂ Γ] (n : ℕ) {M : ℕ} (r : Fin M → Γ) (G : Finset Γ) : Prop where
  red : IsReduced Γ
  fin : Module.Finite (Algebra.adjoin ℂ (Set.range r)) (integralClosure (Algebra.adjoin ℂ (Set.range r)) Γ)
  mem : ∀ g ∈ G, g ∈ integralClosureAdjoin r
  loc : ∀ g ∈ G, ∀ y : Γ, ∃ N : ℕ, g ^ N * y ∈ integralClosureAdjoin r
  inj : ∀ y : Γ, (∀ g ∈ G, g * y = 0) → y = 0
  dim : ∀ p ∈ minimalPrimes (integralClosureAdjoin r), (n : Cardinal) ≤ Algebra.trdeg ℂ (integralClosureAdjoin r ⧸ p)
def KoecherPrinciple : Prop := IntegralOfBoundedOnLines → ∀ (Γ : Type) [CommRing Γ] [Algebra ℂ Γ] (n M : ℕ) (r : Fin M → Γ) (G : Finset Γ)
  (ι : Type) [Fintype ι] (N : Type) [Countable N] (O : N → Set (ι → ℂ)) (ψ : N → (ι → ℂ) → Fin M → ℂ),
  QuasiAffineChartData n r G → Fintype.card ι + 2 ≤ n → (∀ ν, IsOpen (O ν) ∧ DifferentiableOn ℂ (ψ ν) (O ν)) →
  (∀ χ : integralClosureAdjoin r →ₐ[ℂ] ℂ, (∀ x : integralClosureAdjoin r, x.1 ∈ G → χ x = 0) → ∃ ν, ∃ z ∈ O ν,
    ∀ (j : Fin M) (x : integralClosureAdjoin r), x.1 = r j → χ x = ψ ν z j) → integralClosureAdjoin r = ⊤
structure BlowupChartEtaleData (B : Type) [CommRing B] [Algebra ℂ B] (G : Finset B) where
  e : ℕ
  D : ℕ
  K : ℕ
  T : Type
  [rng : CommRing T]
  [alg : Algebra ℂ T]
  lam : B →ₐ[ℂ] T
  g : B
  gm : g ∈ G
  gu : IsUnit (lam g)
  P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] T
  η : MvPolynomial (Fin (e + 1)) ℂ
  mon : (finSuccEquiv ℂ e η).Monic
  hη : IsUnit (P η)
  fin : (IsLocalization.Away.lift (S := Localization.Away η) η (g := P.toRingHom) hη).Finite
  et : (IsLocalization.Away.lift (S := Localization.Away η) η (g := P.toRingHom) hη).Etale
  card : ∀ c : Fin (e + 1) → ℂ, {χ : T →ₐ[ℂ] ℂ | ∀ i, χ (P (X i)) = c i}.ncard ≤ D
attribute [instance] BlowupChartEtaleData.rng BlowupChartEtaleData.alg
def BlowupChartEtaleData.Dec {B B' : Type} [CommRing B] [Algebra ℂ B] [CommRing B'] [Algebra ℂ B'] {G : Finset B} (ν : BlowupChartEtaleData B G)
    (φ : B →ₐ[ℂ] B') (b z : B') : Prop :=
  ∀ (x' : ℕ → (B' →ₐ[ℂ] ℂ)) (x : ℕ → (ν.T →ₐ[ℂ] ℂ)) (χ : B' →ₐ[ℂ] ℂ) (c : Fin (ν.e + 1) → ℂ) (s : ℕ → ℂ),
    (∀ n, (x n).comp ν.lam = (x' n).comp φ) →
    (∀ n i, x n (ν.P (X i)) = (c + Pi.single 0 (s n) : Fin (ν.e + 1) → ℂ) i) → (∀ n, s n ≠ 0) →
    Tendsto s atTop (𝓝 0) → (∀ y, Tendsto (fun n => x' n y) atTop (𝓝 (χ y))) → (∀ g ∈ G, χ (φ g) = 0) → χ b ≠ 0 →
    ∃ (C : ℝ) (ψ : ℕ → ℕ), StrictMono ψ ∧ ∀ n, ‖x' (ψ n) z‖ ≤ C * ‖s (ψ n)‖ ^ ν.K
def RingTheoreticFiniteness : Prop := IntegralOfBoundedOnLines → IdealIntegralDependenceProperties → FiniteMapsAreProper → TNoeth → ∀ (B : Type) [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
  (G : Finset B), (∀ p ∈ minimalPrimes B, ∃ g ∈ G, g ∉ p) → ∃ (N : Type) (_ : Finite N) (ν : N → BlowupChartEtaleData B G),
  ∀ (B' : Type) [CommRing B'] [Algebra ℂ B'] [IsReduced B'] (φ : B →ₐ[ℂ] B') (b z : B'), φ.toRingHom.Finite →
    (∀ q ∈ minimalPrimes B', q.comap φ ∈ minimalPrimes B) → (∀ i, (ν i).Dec φ b z) →
    ∃ m : ℕ, EtaleDuality.IsIntegralOverIdealPow ((Ideal.span (G : Set B)).map φ) 2 (b ^ m * z)
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
theorem appLE_structureMap_apply {A : Type} [CommRing A] {Y Z : SmallScheme₂} (q : Y ⟶ Z) (h : Z ⟶ Sp A) (g : Y ⟶ Sp A) (e : q ≫ h = g)
    (U : Z.Opens) (V : Y.Opens) (le : V ≤ q ⁻¹ᵁ U) (c : A) : q.appLE U V le (sectionsStructureHom h U c) = sectionsStructureHom g V c := by
  subst e
  have : h.appLE ⊤ U le_top ≫ q.appLE U V le = (q ≫ h).appLE ⊤ V le_top := Scheme.Hom.appLE_comp_appLE ..
  simp only [sectionsStructureHom, ← this, CommRingCat.hom_comp, RingHom.comp_apply]
def ZariskiMainTheoremChart : Prop := ∀ (Y : SmallScheme₂) [IsQuasiCompactSeparated Y] (f : Y ⟶ Sp ℂ) (n : ℕ) [SmoothOfRelativeDimension n f] (U : Y.Opens) (M : ℕ)
  (r : Fin M → Γ(Y, U)), (∀ t : Fin M → ℂ, {y : Sp ℂ ⟶ Y | y ≫ f = 𝟙 _ ∧
    ∃ h : ⊤ ≤ y ⁻¹ᵁ U, ∀ i, evalAt y U h (r i) = t i}.Finite) →
  letI := (sectionsStructureHom f U).toAlgebra
  ∃ G : Finset Γ(Y, U), QuasiAffineChartData n r G ∧ (∀ g ∈ G, IsAffineOpen (Y.basicOpen g)) ∧ ⨆ g ∈ G, Y.basicOpen g = U
def CharactersAndPoints : Prop := ∀ (Y : SmallScheme₂) [IsQuasiCompactSeparated Y] (f : Y ⟶ Sp ℂ) [LocallyOfFiniteType f] (U : Y.Opens),
  letI := (sectionsStructureHom f U).toAlgebra
  (∀ (y : Sp ℂ ⟶ Y) (h : ⊤ ≤ y ⁻¹ᵁ U), y ≫ f = 𝟙 _ → (∀ c, evalAt y U h (sectionsStructureHom f U c) = c) ∧
    ∀ g : Γ(Y, U), ⊤ ≤ y ⁻¹ᵁ Y.basicOpen g ↔ evalAt y U h g ≠ 0) ∧
  (∀ (S : Subalgebra ℂ Γ(Y, U)) (g : S) (χ : S →ₐ[ℂ] ℂ), IsAffineOpen (Y.basicOpen g.1) →
    (∀ y : Γ(Y, U), ∃ N : ℕ, g.1 ^ N * y ∈ S) → χ g ≠ 0 →
    ∃ (y : Sp ℂ ⟶ Y) (h : ⊤ ≤ y ⁻¹ᵁ U), y ≫ f = 𝟙 _ ∧ ∀ x : S, evalAt y U h x.1 = χ x) ∧
  (∀ (β : Γ(Y, U)) (V : Y.Opens) (le : V ≤ U), Y.basicOpen β = V →
    (∀ χ : Γ(Y, U) →+* ℂ, χ β ≠ 0 → ∃ χ' : Γ(Y, V) →+* ℂ, ∀ x, χ' (restrictSection₂ le x) = χ x) ∧
    (∀ x : Γ(Y, V), ∃ (N : ℕ) (x' : Γ(Y, U)), restrictSection₂ le x' = restrictSection₂ le β ^ N * x) ∧ IsUnit (restrictSection₂ le β)) ∧
  (∀ V : Y.Opens, (∀ y : Sp ℂ ⟶ Y, y ≫ f = 𝟙 _ → ⊤ ≤ y ⁻¹ᵁ U → ⊤ ≤ y ⁻¹ᵁ V) → U ≤ V) ∧
  (IsReduced Y → ∀ x x' : Γ(Y, U), (∀ (y : Sp ℂ ⟶ Y) (h : ⊤ ≤ y ⁻¹ᵁ U), y ≫ f = 𝟙 _ →
    evalAt y U h x = evalAt y U h x') → x = x') ∧
  ∀ (U₂ : Y.Opens) (β₁ : Γ(Y, U)) (u₂ : Γ(Y, U₂)), Y.basicOpen β₁ ≤ Y.basicOpen u₂ → Y.basicOpen u₂ ≤ U →
    ∃ β₂ : Γ(Y, U₂), Y.basicOpen β₂ = Y.basicOpen β₁
def SectionsOfCocyclePowers : Prop := ∀ (X Z : SmallScheme₂) [IsQuasiCompactSeparated Z] [IsLocallyNoetherian Z] (ω : Coc X) (a : Z ⟶ X) [IsAffineHom a] (k : ℕ)
  (s : LocalSectionFamily₂ ω a), ω.Sec a k s →
  (∀ e t, ω.Sec a (k * e) t → ∃ r, IsRat ω a s t e r) ∧
  (∀ r : Γ(Z, ω.nz a s), ∃ e₀, ∀ e, e₀ ≤ e → ∃ t, ω.Sec a (k * e) t ∧ IsRat ω a s t e r) ∧
  (∀ (y : Sp ℂ ⟶ Z), (∃ i, ⊤ ≤ y ⁻¹ᵁ (a ⁻¹ᵁ ω.U i)) ∧ ∀ i (h : ⊤ ≤ y ⁻¹ᵁ (a ⁻¹ᵁ ω.U i)),
    (⊤ ≤ y ⁻¹ᵁ ω.nz a s ↔ evalAt y _ h (s i) ≠ 0) ∧ ∀ t e r (h' : ⊤ ≤ y ⁻¹ᵁ ω.nz a s), IsRat ω a s t e r →
      evalAt y _ h (t i) = evalAt y _ h' r * evalAt y _ h (s i) ^ e) ∧
  (∀ (Y : SmallScheme₂) (q : Y ⟶ Z) (a' : Y ⟶ X), q ≫ a = a' → ∃ s' : LocalSectionFamily₂ ω a', ω.Sec a' k s' ∧ ω.nz a' s' = q ⁻¹ᵁ ω.nz a s ∧
    ∀ (y : Sp ℂ ⟶ Y) i (h : ⊤ ≤ y ⁻¹ᵁ (a' ⁻¹ᵁ ω.U i)) (h' : ⊤ ≤ (y ≫ q) ⁻¹ᵁ (a ⁻¹ᵁ ω.U i)),
      evalAt y _ h (s' i) = evalAt (y ≫ q) _ h' (s i)) ∧
  ∀ (l : ℕ) (R : Type) [CommRing R] (f : X ⟶ Sp R) (c : Cor l f ω) (ρ : R →+* ℂ) (h : Z ⟶ Sp ℂ) (y : CorrespondenceBaseChange₃ c ρ h a),
    ∃ t : LocalSectionFamily₂ ω (y.b ≫ c.p₁), ω.Sec _ k t ∧ ω.nz _ t = y.q₂ ⁻¹ᵁ ω.nz a s ∧
      ∀ (p : Sp ℂ ⟶ y.Y) i i' (h₁ : ⊤ ≤ p ⁻¹ᵁ ((y.b ≫ c.p₁) ⁻¹ᵁ ω.U i)) (h₂ : ⊤ ≤ (p ≫ y.q₂) ⁻¹ᵁ (a ⁻¹ᵁ ω.U i'))
        (h₃ : ⊤ ≤ (p ≫ y.b) ⁻¹ᵁ (c.p₁ ⁻¹ᵁ ω.U i ⊓ c.p₂ ⁻¹ᵁ ω.U i')),
        evalAt p _ h₁ (t i) = evalAt _ _ h₃ (c.θ i i' : Γ(c.Y, _)) ^ k * evalAt _ _ h₂ (s i')
def BoundaryCharactersAreLimits : Prop := ForAllUniformisations fun F _ _ _ _ Y f ω a u => ∀ k M s φ, u.Fam k M s φ → ∀ (G₀ : u.J → Finset (GL RankFourIndex F)) (𝔖 : u.J → Set (PlacewiseMatrixTwo F)),
  (∀ j, IsSieg (u.Γ j) (G₀ j) (𝔖 j)) → ∀ (i : Fin M) (r : Fin M → Γ(Y, ω.nz a (s i))) (G : Finset Γ(Y, ω.nz a (s i))),
  (∀ j, IsRat ω a (s i) (s j) 1 (r j)) → (∀ g ∈ G, IsAffineOpen (Y.basicOpen g)) →
  ⨆ g ∈ G, Y.basicOpen g = ω.nz a (s i) →
  letI := (sectionsStructureHom f (ω.nz a (s i))).toAlgebra
  ∀ S : Subalgebra ℂ Γ(Y, ω.nz a (s i)), Algebra.FiniteType ℂ S → (∀ j, r j ∈ S) → (∀ g ∈ G, g ∈ S) →
  (∀ g ∈ G, ∀ y, ∃ N : ℕ, g ^ N * y ∈ S) → ∀ χ : S →ₐ[ℂ] ℂ, (∀ x : S, x.1 ∈ G → χ x = 0) →
  ∃ j, ∃ g ∈ G₀ j, ∃ (ζ : ℕ → PlacewiseMatrixTwo F) (δ : BoundaryDatum F) (h : ∀ m, ⊤ ≤ u.π j (actF g.val (standardFrame₂ (ζ m))) ⁻¹ᵁ ω.nz a (s i)),
    IsStandardSeq ζ δ ∧ ∀ x : S, Tendsto (fun m => evalAt _ _ (h m) x.1) atTop (𝓝 (χ x))
def UniformisationChartsAreGood : Prop := ForAllUniformisations fun F _ _ _ _ _ f ω a u => SiegAll F → ∀ k M s φ, u.Fam k M s φ →
  ∃ r G, Good ω a f k M s r G
variable (F : Type) [Field F] [NumberField F] [IsCMField F]
structure BaseVarietyData : Type 1 where
  R : Type
  [rng : CommRing R]
  [alg : Algebra R ℂ]
  X : SmallScheme₂
  XC : SmallScheme₂
  [qs : IsQuasiCompactSeparated X]
  f : X ⟶ Sp R
  [sm : SmoothOfRelativeDimension (domainDim F) f]
  ω : Coc X
  fC : XC ⟶ Sp ℂ
  b : XC ⟶ X
  u : Unif F fC ω b
  sq : IsPullback b fC f (specMapOfRingHom₂ (algebraMap R ℂ))
  sieg : SiegAll F
  k : ℕ
  M : ℕ
  s : Fin M → LocalSectionFamily₂ ω b
  φ : Fin M → u.J → Frame₃ F → ℂ
  fam : u.Fam k M s φ
  r : ∀ i, Fin M → Γ(XC, ω.nz b (s i))
  G : ∀ i, Finset Γ(XC, ω.nz b (s i))
  good : Good ω b fC k M s r G
  i : Fin M
attribute [instance] BaseVarietyData.rng BaseVarietyData.alg BaseVarietyData.qs BaseVarietyData.sm
variable {F}
abbrev BaseVarietyData.U (x : BaseVarietyData F) : x.XC.Opens := x.ω.nz x.b (x.s x.i)
def BaseVarietyData.B (x : BaseVarietyData F) : Type := Γ(x.XC, x.U)
instance (x : BaseVarietyData F) : CommRing x.B := inferInstanceAs (CommRing Γ(x.XC, x.U))
instance (x : BaseVarietyData F) : Algebra ℂ x.B := (show ℂ →+* x.B from sectionsStructureHom x.fC x.U).toAlgebra
structure AdaptedCorrespondenceData (x : BaseVarietyData F) {l : ℕ} (c : Cor l x.f x.ω) : Type 1 where
  y : CorrespondenceBaseChange₃ c (algebraMap x.R ℂ) x.fC x.b
  u' : Unif F y.g x.ω (y.b ≫ c.p₁)
  ι : u'.J → x.u.J
  j' : u'.J
  κ : ℂ
  g : GL RankFourIndex F
  one : Bool
  T : ℕ
  uni : IsUni g
  ParameterPos : 0 < T
  κne : κ ≠ 0
  sub : ∀ m, u'.Γ m ≤ x.u.Γ (ι m)
  π₁ : ∀ m Z, IsNeg Z → u'.π m Z ≫ y.q₁ = x.u.π (ι m) Z
  φeq : ∀ m Z, IsNeg Z → ∀ i, u'.φ i m Z = x.u.φ i (ι m) Z
  π₂ : ∀ Z, IsNeg Z → u'.π j' Z ≫ y.q₂ = x.u.π (ι j') (actF (leviElement g one T) Z)
  θeq : ∀ i i' Z (h : ⊤ ≤ (u'.π j' Z ≫ y.b) ⁻¹ᵁ (c.p₁ ⁻¹ᵁ x.ω.U i ⊓ c.p₂ ⁻¹ᵁ x.ω.U i')), IsNeg Z →
    x.u.φ i (ι j') Z = κ * evalAt _ _ h (c.θ i i' : Γ(c.Y, _)) * x.u.φ i' (ι j') (actF (leviElement g one T) Z)
  gal : ∀ δ : c.Δ, (∃ m, m ≠ j' ∧ ∃ γ : GL RankFourIndex F, IsUni γ ∧
      ∀ Z, IsNeg Z → u'.π j' Z ≫ y.σ δ = u'.π m (actF γ.val Z)) ∨
    ∃ γ ∈ x.u.Γ (ι j'), (∀ Z, IsNeg Z → u'.π j' Z ≫ y.σ δ = u'.π j' (actF γ.val Z)) ∧
      ((∃ γ' ∈ u'.Γ j', ∀ v, (γ' * γ).val *ᵥ v ∈ cuspSubspace₂ g one ↔ v ∈ cuspSubspace₂ g one) → δ ∈ c.Δ')
namespace AdaptedCorrespondenceData
variable {x : BaseVarietyData F} {l : ℕ} {c : Cor l x.f x.ω} (y : AdaptedCorrespondenceData x c)
abbrev U₁ : y.y.Y.Opens := y.y.q₁ ⁻¹ᵁ x.U
abbrev U₂ : y.y.Y.Opens := y.y.q₂ ⁻¹ᵁ x.U
abbrev lev : Matrix RankFourIndex RankFourIndex F := leviElement y.g y.one y.T
def B : Type := Γ(y.y.Y, y.U₁)
instance : CommRing y.B := inferInstanceAs (CommRing Γ(y.y.Y, y.U₁))
instance : Algebra ℂ y.B := (show ℂ →+* y.B from sectionsStructureHom y.y.g y.U₁).toAlgebra
def pull : x.B →ₐ[ℂ] y.B where
  toRingHom := (y.y.q₁.appLE x.U y.U₁ le_rfl).hom
  commutes' c := appLE_structureMap_apply y.y.q₁ x.fC y.y.g y.y.q₁h x.U y.U₁ le_rfl c
def sig (δ : c.Δ) : Γ(y.y.Y, y.U₁) → Γ(y.y.Y, y.U₁) :=
  (y.y.σ δ).appLE y.U₁ y.U₁ (by rw [← Scheme.Hom.comp_preimage, y.y.σq])
def IsVal (e : ℕ) (τ : Frame₃ F → ℂ) (z : Γ(y.y.Y, y.U₁)) : Prop := ∀ Z (h : ⊤ ≤ y.u'.π y.j' Z ⁻¹ᵁ y.U₁), IsNeg Z →
  y.κ ^ (x.k * e) * evalAt _ _ h z * x.φ x.i (y.ι y.j') Z ^ e = τ (actF y.lev Z)
def IsSectionRatio₄ (w : Γ(y.y.Y, y.U₁)) : Prop := y.y.Y.basicOpen w = y.U₁ ⊓ y.U₂ ∧ y.IsVal 1 (x.φ x.i (y.ι y.j')) w ∧
  ∃ w₂ : Γ(y.y.Y, y.U₂), y.y.Y.basicOpen w₂ = y.U₁ ⊓ y.U₂
def IsPowMulPullback (w : Γ(y.y.Y, y.U₁)) (e : ℕ) (g : Γ(x.XC, x.U)) (z : Γ(y.y.Y, y.U₁)) : Prop :=
  restrictSection₂ (inf_le_left : y.U₁ ⊓ y.U₂ ≤ _) z = restrictSection₂ inf_le_left w ^ e * y.y.q₂.appLE x.U _ inf_le_right g
open Classical in
def IsSeriesQuotientExtended (L : Matrix RankFourIndex (Fin 2) F) (m : ℕ) (β : Γ(y.y.Y, y.U₁)) : Prop := IsSemi L ∧ planeRadical₂ L = cuspSubspace₂ y.g y.one ∧
  IsWt (2 * x.k * m) ∧ ∀ j Z (h : ⊤ ≤ y.u'.π j Z ⁻¹ᵁ y.U₁), IsNeg Z →
    evalAt _ _ h β * x.φ x.i (y.ι j) Z ^ m = if j = y.j' then poincareEisenstein (y.u'.Γ y.j') L (2 * x.k * m) Z else 0
end AdaptedCorrespondenceData
def AdaptedCorrespondenceDataExists : Prop := AllF fun F _ _ _ => ∀ (x : BaseVarietyData F) (l : ℕ) (c : Cor l x.f x.ω) j g one T, IsUni g → 0 < T →
  c.Adapted x.u j g one T → ∃ y : AdaptedCorrespondenceData x c, y.ι y.j' = j ∧ y.g = g ∧ y.one = one ∧ y.T = T
def BaseVarietyProperties₂ : Prop := AllF fun F _ _ _ => ∀ x : BaseVarietyData F, (IsQuasiCompactSeparated x.XC ∧ SmoothOfRelativeDimension (domainDim F) x.fC ∧
    IsAffineHom x.b ∧ IsLocallyNoetherian x.XC ∧ IsReduced x.XC ∧ Algebra.FiniteType ℂ x.B ∧
    ∀ p ∈ minimalPrimes x.B, ∃ g ∈ x.G x.i, (show x.B from g) ∉ p) ∧
  ∀ (l : ℕ) (c : Cor l x.f x.ω) (y : AdaptedCorrespondenceData x c), IsQuasiCompactSeparated y.y.Y ∧ SmoothOfRelativeDimension (domainDim F) y.y.g ∧ IsAffineHom (y.y.b ≫ c.p₁) ∧
    IsLocallyNoetherian y.y.Y ∧ IsReduced y.y.Y ∧ IsFinite y.y.q₁ ∧ Etale y.y.q₁ ∧
    (∀ q ∈ minimalPrimes y.B, q.comap y.pull ∈ minimalPrimes x.B) ∧ ∀ Z, IsNeg Z → IsNeg (actF y.lev Z)
def AdaptedPullbackIsFinite : Prop := AllF fun F _ _ _ => ∀ (x : BaseVarietyData F) (l : ℕ) (c : Cor l x.f x.ω) (y : AdaptedCorrespondenceData x c), y.pull.toRingHom.Finite
def AdaptedFunctionsExist₂ : Prop := AllF fun F _ _ _ => ∀ (x : BaseVarietyData F) (l : ℕ) (c : Cor l x.f x.ω) (y : AdaptedCorrespondenceData x c), ∃ w, y.IsSectionRatio₄ w ∧
  (∀ e t g (τ : x.u.J → Frame₃ F → ℂ), x.ω.Sec x.b (x.k * e) t → IsRat x.ω x.b (x.s x.i) t e g →
    x.u.Rep (x.k * e) t τ → ∃ z, y.IsPowMulPullback w e g z ∧ y.IsVal e (τ (y.ι y.j')) z ∧
      ∀ γ ∈ y.u'.Γ y.j', ∀ Z, IsNeg Z → τ (y.ι y.j') (actF y.lev (actF γ.val Z)) = τ (y.ι y.j') (actF y.lev Z)) ∧
  ∀ L m, IsSemi L → planeRadical₂ L = cuspSubspace₂ y.g y.one → IsWt (2 * x.k * m) → ∃ β, y.IsSeriesQuotientExtended L m β
def BoundaryPointEstimates : Prop := AllF fun F _ _ _ => ∀ (x : BaseVarietyData F) (l : ℕ) (c : Cor l x.f x.ω) (y : AdaptedCorrespondenceData x c) (ζ : ℕ → PlacewiseMatrixTwo F) (δ : BoundaryDatum F) (χ : x.B →ₐ[ℂ] ℂ)
  (h : ∀ m, ⊤ ≤ x.u.π (y.ι y.j') (actF y.g.val (standardFrame₂ (ζ m))) ⁻¹ᵁ x.U) (w : Γ(y.y.Y, y.U₁)), IsStandardSeq ζ δ →
  δ.isSome = y.one → (∀ t : Γ(x.XC, x.U), Tendsto (fun m => evalAt _ _ (h m) t) atTop (𝓝 (χ t))) → y.IsSectionRatio₄ w →
  ∃ (d : y.B →ₐ[ℂ] ℂ) (L : Matrix RankFourIndex (Fin 2) F) (m : ℕ) (β : Γ(y.y.Y, y.U₁)), d.comp y.pull = χ ∧ d w ≠ 0 ∧
    y.IsSeriesQuotientExtended L m β ∧ d β ≠ 0 ∧ (∀ σ, σ ∉ c.Δ' → ∃ t, d (show Γ(y.y.Y, y.U₁) from y.sig σ t - t) ≠ 0) ∧
    ∀ d' : Γ(y.y.Y, y.U₁ ⊓ y.U₂) →+* ℂ, (∀ t : Γ(y.y.Y, y.U₁), d' (restrictSection₂ inf_le_left t) = d t) →
      ∀ t : Γ(x.XC, x.U), d' (y.y.q₂.appLE x.U _ inf_le_right t) = χ t
def BoundaryEquationsFromCuspForms : Prop := AllF fun F _ _ _ => ∀ (x : BaseVarietyData F), ∀ g ∈ x.G x.i, ∃ (e : ℕ) (t : LocalSectionFamily₂ x.ω x.b)
  (τ : x.u.J → Frame₃ F → ℂ), x.ω.Sec x.b (x.k * e) t ∧ IsRat x.ω x.b (x.s x.i) t e g ∧ x.u.Rep (x.k * e) t τ ∧
  ∀ j, IsHermitianModularForm (x.u.Γ j) (2 * x.k * e) (τ j) ∧ IsCusp (τ j) ∧
    ∃ C : ℝ, ∀ Z, IsNeg Z → ‖τ j Z‖ ≤ C * familySupNorm₂ (fun i => x.φ i j) Z ^ e
def AnalyticBoundaryDecay : Prop := AllF fun F _ _ _ => ∀ (x : BaseVarietyData F) (ν : BlowupChartEtaleData x.B (x.G x.i)), ∃ T₀ : ℕ, ∀ (l : ℕ) (c : Cor l x.f x.ω) (y : AdaptedCorrespondenceData x c), T₀ ≤ y.T →
  ∀ L m β e τ z, y.IsSeriesQuotientExtended L m β → IsHermitianModularForm (x.u.Γ (y.ι y.j')) (2 * x.k * e) τ → IsCusp τ →
  (∃ C : ℝ, ∀ Z, IsNeg Z → ‖τ Z‖ ≤ C * familySupNorm₂ (fun i => x.φ i (y.ι y.j')) Z ^ e) →
  (∀ γ ∈ y.u'.Γ y.j', ∀ Z, IsNeg Z → τ (actF y.lev (actF γ.val Z)) = τ (actF y.lev Z)) →
  y.IsVal e τ z → ν.Dec y.pull β z
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology Opposite
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace SectionRestriction
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem eval_congr {X : SmallScheme₂} {T : Type} [CommRing T] {p p' : Sp T ⟶ X} (e : p = p') (U : X.Opens)
    (h : ⊤ ≤ p ⁻¹ᵁ U) (h' : ⊤ ≤ p' ⁻¹ᵁ U) (s : Γ(X, U)) : evalAt p U h s = evalAt p' U h' s := by
  subst e; rfl

theorem res_res {X : SmallScheme₂} {U V W : X.Opens} (h₁ : W ≤ V) (h₂ : V ≤ U) (s : Γ(X, U)) :
    restrictSection₂ h₁ (restrictSection₂ h₂ s) = restrictSection₂ (h₁.trans h₂) s := by
  have := X.presheaf.map_comp (homOfLE h₂).op (homOfLE h₁).op
  exact (congr($(this).hom s)).symm

theorem res_appLE {Y Z : SmallScheme₂} (q : Y ⟶ Z) {U : Z.Opens} {V V' : Y.Opens} (le : V ≤ q ⁻¹ᵁ U) (h : V' ≤ V)
    (s : Γ(Z, U)) : restrictSection₂ h (q.appLE U V le s) = q.appLE U V' (h.trans le) s := by
  have := Scheme.Hom.appLE_map q le (homOfLE h).op
  exact congr($(this).hom s)

theorem res_mul {X : SmallScheme₂} {U V : X.Opens} (h : V ≤ U) (a b : Γ(X, U)) :
    restrictSection₂ h (a * b) = restrictSection₂ h a * restrictSection₂ h b := map_mul _ _ _

theorem res_pow {X : SmallScheme₂} {U V : X.Opens} (h : V ≤ U) (a : Γ(X, U)) (n : ℕ) :
    restrictSection₂ h (a ^ n) = restrictSection₂ h a ^ n := map_pow _ _ _

theorem int_move (hV : IdealIntegralDependenceProperties) {B B₁ B₂ : Type} [CommRing B] [CommRing B₁] [CommRing B₂] (I : Ideal B)
    (pull : B →+* B₁) (ρ : B₁ →+* B₂) (b z w : B₁) (m e : ℕ) (a : B₂) (hb : IsUnit (ρ b)) (hw : IsUnit (ρ w))
    (hz : ρ z = ρ w ^ e * a) (hI : EtaleDuality.IsIntegralOverIdealPow (I.map pull) 2 (b ^ m * z)) :
    EtaleDuality.IsIntegralOverIdealPow (I.map (ρ.comp pull)) 2 a := by
  have h1 := hV.1 _ _ ρ _ 2 _ hI
  rw [Ideal.map_map] at h1
  obtain ⟨u, hu⟩ := (hb.pow m).mul (hw.pow e)
  have h2 := hV.2.1 _ _ 2 _ (↑u⁻¹ : B₂) h1
  have h3 : (↑u⁻¹ : B₂) * ρ (b ^ m * z) = a := by
    have : ρ (b ^ m * z) = (u : B₂) * a := by
      rw [hu, map_mul, map_pow, hz, mul_assoc]
    rw [this, Units.inv_mul_cancel_left]
  rwa [h3] at h2

variable {x : BaseVarietyData F} {l : ℕ} {c : Cor l x.f x.ω}

theorem exists_chartLocalData (hV : IdealIntegralDependenceProperties) (hT : CharactersAndPoints) (y : AdaptedCorrespondenceData x c) [IsQuasiCompactSeparated y.y.Y] [LocallyOfFiniteType y.y.g]
    (w β β₁ : Γ(y.y.Y, y.U₁)) (hw : y.IsSectionRatio₄ w) (hwd : w ∣ β₁) (hβd : β ∣ β₁)
    (hσ : ∀ δ, δ ∉ c.Δ' → ∃ t, (y.sig δ t - t) ∣ β₁)
    (hz : ∀ g ∈ x.G x.i, ∃ (m e : ℕ) (z : Γ(y.y.Y, y.U₁)), y.IsPowMulPullback w e g z ∧
      EtaleDuality.IsIntegralOverIdealPow ((Ideal.span (x.G x.i : Set Γ(x.XC, x.U))).map (y.y.q₁.appLE x.U y.U₁ le_rfl).hom) 2 (β ^ m * z)) :
    ∃ D : ChartLocalData y.y x.U (x.G x.i), D.β₁ = β₁ := by
  obtain ⟨-, -, h3, -, -, h6⟩ := hT y.y.Y y.y.g y.U₁
  obtain ⟨hw₁, -, w₂, hw₂⟩ := hw
  have le₁ : y.y.Y.basicOpen β₁ ≤ y.U₁ := Scheme.basicOpen_le _ _
  have dv : ∀ a, a ∣ β₁ → y.y.Y.basicOpen β₁ ≤ y.y.Y.basicOpen a := by
    rintro a ⟨b, hb⟩
    rw [hb, Scheme.basicOpen_mul]
    exact inf_le_left
  have leI : y.y.Y.basicOpen β₁ ≤ y.U₁ ⊓ y.U₂ := (dv w hwd).trans hw₁.le
  have le₂ : y.y.Y.basicOpen β₁ ≤ y.U₂ := leI.trans inf_le_right
  have hu : IsUnit (restrictSection₂ le₁ β₁) := (h3 β₁ _ le₁ rfl).2.2
  have un : ∀ a, a ∣ β₁ → IsUnit (restrictSection₂ le₁ a) := fun a h =>
    isUnit_of_dvd_unit (map_dvd (y.y.Y.presheaf.map (homOfLE le₁).op).hom h) hu
  obtain ⟨β₂, hβ₂⟩ := h6 y.U₂ β₁ w₂ (by rw [hw₂]; exact leI) (by rw [hw₂]; exact inf_le_left)
  refine ⟨⟨_, le₁, le₂, β₁, β₂, rfl, hβ₂, ?_, ?_⟩, rfl⟩
  · intro g hg
    obtain ⟨m, e, z, hZ, hI⟩ := hz g hg
    have hcomp : (y.y.Y.presheaf.map (homOfLE le₁).op).hom.comp (y.y.q₁.appLE x.U y.U₁ le_rfl).hom =
        (y.y.q₁.appLE x.U _ le₁).hom := RingHom.ext fun s => res_appLE y.y.q₁ le_rfl le₁ s
    have := int_move hV _ _ (y.y.Y.presheaf.map (homOfLE le₁).op).hom β z w m e
      (y.y.q₂.appLE x.U _ le₂ g) (un β hβd) (un w hwd) ?_ hI
    · rwa [hcomp] at this
    · have h := congrArg (restrictSection₂ leI) hZ
      rw [res_mul, res_pow, res_res, res_res, res_appLE] at h
      exact h
  · intro δ hδ
    obtain ⟨t, ht⟩ := hσ δ hδ
    exact ⟨t, un _ ht⟩

theorem good_of (hV : IdealIntegralDependenceProperties) (hT : CharactersAndPoints) (hA : BoundaryEquationsFromCuspForms) (y : AdaptedCorrespondenceData x c) [IsQuasiCompactSeparated y.y.Y] [LocallyOfFiniteType y.y.g]
    (w : Γ(y.y.Y, y.U₁)) (hw : y.IsSectionRatio₄ w)
    (hzf : ∀ e t g (τ : x.u.J → Frame₃ F → ℂ), x.ω.Sec x.b (x.k * e) t → IsRat x.ω x.b (x.s x.i) t e g →
      x.u.Rep (x.k * e) t τ → ∃ z, y.IsPowMulPullback w e g z ∧ y.IsVal e (τ (y.ι y.j')) z ∧
      ∀ γ ∈ y.u'.Γ y.j', ∀ Z, IsNeg Z → τ (y.ι y.j') (actF y.lev (actF γ.val Z)) = τ (y.ι y.j') (actF y.lev Z))
    (β : Γ(y.y.Y, y.U₁))
    (E : ∀ e τ z, IsHermitianModularForm (x.u.Γ (y.ι y.j')) (2 * x.k * e) τ → IsCusp τ →
      (∃ C : ℝ, ∀ Z, IsNeg Z → ‖τ Z‖ ≤ C * familySupNorm₂ (fun i => x.φ i (y.ι y.j')) Z ^ e) →
      (∀ γ ∈ y.u'.Γ y.j', ∀ Z, IsNeg Z → τ (actF y.lev (actF γ.val Z)) = τ (actF y.lev Z)) →
      y.IsVal e τ z → ∃ m₀ : ℕ,
      EtaleDuality.IsIntegralOverIdealPow ((Ideal.span (x.G x.i : Set Γ(x.XC, x.U))).map (y.y.q₁.appLE x.U y.U₁ le_rfl).hom) 2 (β ^ m₀ * z))
    (d : Γ(y.y.Y, y.U₁) →+* ℂ) (dw : d w ≠ 0) (dβ : d β ≠ 0)
    (dσ : ∀ σ, σ ∉ c.Δ' → ∃ t, d (y.sig σ t - t) ≠ 0) :
    ∃ β₁, (∃ D : ChartLocalData y.y x.U (x.G x.i), D.β₁ = β₁) ∧ d β₁ ≠ 0 := by
  classical
  have : Fintype c.Δ := Fintype.ofFinite _
  choose! t ht using dσ
  let P : Γ(y.y.Y, y.U₁) := ∏ σ ∈ Finset.univ.filter (· ∉ c.Δ'), (y.sig σ (t σ) - t σ)
  refine ⟨w * β * P, exists_chartLocalData hV hT y w β _ hw ⟨β * P, by ring⟩ ⟨w * P, by ring⟩ ?_ ?_, ?_⟩
  · intro δ hδ
    refine ⟨t δ, Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ ?_) _⟩
    simpa using hδ
  · intro g hg
    obtain ⟨e, s, τ, hsec, hrat, hrep, hj⟩ := hA F x g hg
    obtain ⟨z, hZ, hval, hinv⟩ := hzf e s g τ hsec hrat hrep
    obtain ⟨hmf, hc, hb⟩ := hj (y.ι y.j')
    obtain ⟨m₀, h⟩ := E e (τ (y.ι y.j')) z hmf hc hb hinv hval
    exact ⟨m₀, e, z, hZ, h⟩
  · rw [map_mul, map_mul]
    refine mul_ne_zero (mul_ne_zero dw dβ) ?_
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun σ hσ => ht σ ?_
    simpa using hσ
end SectionRestriction
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology Opposite
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace SectionRestriction
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {x : BaseVarietyData F} {l : ℕ}

theorem one_step (hT : CharactersAndPoints) {c : Cor l x.f x.ω} (y : AdaptedCorrespondenceData x c) [IsQuasiCompactSeparated y.y.Y] [LocallyOfFiniteType y.y.g]
    (D : ChartLocalData y.y x.U (x.G x.i)) (χ : Γ(x.XC, x.U) →+* ℂ) (d : Γ(y.y.Y, y.U₁) →+* ℂ)
    (h1 : d.comp (y.y.q₁.appLE x.U y.U₁ le_rfl).hom = χ) (hdb : d D.β₁ ≠ 0)
    (h3 : ∀ d' : Γ(y.y.Y, y.U₁ ⊓ y.U₂) →+* ℂ, (∀ t, d' (restrictSection₂ inf_le_left t) = d t) →
      ∀ t, d' (y.y.q₂.appLE x.U _ inf_le_right t) = χ t) :
    ∃ χ' : Γ(y.y.Y, D.V) →+* ℂ, χ'.comp (y.y.q₁.appLE x.U _ D.le₁).hom = χ ∧
      χ'.comp (y.y.q₂.appLE x.U _ D.le₂).hom = χ := by
  obtain ⟨-, -, h3', -, -, -⟩ := hT y.y.Y y.y.g y.U₁
  obtain ⟨χ', hχ'⟩ := (h3' D.β₁ _ D.le₁ D.e₁).1 d hdb
  refine ⟨χ', ?_, ?_⟩
  · refine RingHom.ext fun t => ?_
    have e1 := res_appLE y.y.q₁ (le_rfl : y.U₁ ≤ _) D.le₁ t
    have e2 := hχ' (y.y.q₁.appLE x.U y.U₁ le_rfl t)
    rw [e1] at e2
    exact e2.trans congr($h1 t)
  · have leI : D.V ≤ y.U₁ ⊓ y.U₂ := le_inf D.le₁ D.le₂
    have e3 := h3 (χ'.comp (y.y.Y.presheaf.map (homOfLE leI).op).hom) (fun t => by
      have e4 := res_res leI (inf_le_left : y.U₁ ⊓ y.U₂ ≤ y.U₁) t
      have e5 := hχ' t
      exact (congrArg χ' e4).trans e5)
    refine RingHom.ext fun t => ?_
    have e6 := res_appLE y.y.q₂ (inf_le_right : y.U₁ ⊓ y.U₂ ≤ _) leI t
    have e7 := e3 t
    exact (congrArg χ' e6.symm).trans e7

theorem contr_pack (hT : CharactersAndPoints) {𝒞 : Type} (c : 𝒞 → Cor l x.f x.ω) {P : Type} [Finite P] (cc : P → 𝒞)
    (y : ∀ p, AdaptedCorrespondenceData x (c (cc p))) [∀ p, IsQuasiCompactSeparated (y p).y.Y] [∀ p, LocallyOfFiniteType (y p).y.g]
    (noeth : ∀ p, IsNoetherianRing Γ((y p).y.Y, (y p).U₁))
    (h : ∀ χ : Γ(x.XC, x.U) →+* ℂ, χ.comp (sectionsStructureHom x.fC x.U) = RingHom.id ℂ → (∀ g ∈ x.G x.i, χ g = 0) →
      ∃ (p : P) (d : Γ((y p).y.Y, (y p).U₁) →+* ℂ),
        d.comp ((y p).y.q₁.appLE x.U (y p).U₁ le_rfl).hom = χ ∧
        (∃ β₁, (∃ D : ChartLocalData (y p).y x.U (x.G x.i), D.β₁ = β₁) ∧ d β₁ ≠ 0) ∧
        ∀ d' : Γ((y p).y.Y, (y p).U₁ ⊓ (y p).U₂) →+* ℂ, (∀ t, d' (restrictSection₂ inf_le_left t) = d t) →
          ∀ t, d' ((y p).y.q₂.appLE x.U _ inf_le_right t) = χ t) :
    Contr c (algebraMap x.R ℂ) x.fC x.b x.U (x.G x.i) := by
  classical
  let S : ∀ p, Set Γ((y p).y.Y, (y p).U₁) := fun p => {β₁ | ∃ D : ChartLocalData (y p).y x.U (x.G x.i), D.β₁ = β₁}
  have fg : ∀ p, ∃ s : Finset Γ((y p).y.Y, (y p).U₁), (s : Set _) ⊆ S p ∧ Ideal.span (S p) = Ideal.span (s : Set _) :=
    fun p => (Submodule.fg_span_iff_fg_span_finset_subset _).1 ((noeth p).noetherian _)
  choose s hs hspan using fg
  have loc : ∀ (p) (b : s p), ∃ D : ChartLocalData (y p).y x.U (x.G x.i), D.β₁ = b.1 := fun p b => hs p b.2
  choose D hD using loc
  refine ⟨Σ p, s p, inferInstance, fun ν => cc ν.1, fun ν => (y ν.1).y, fun ν => D ν.1 ν.2, ?_⟩
  intro χ hχ hG
  obtain ⟨p, d, h1, ⟨β₁, hβ, hd⟩, h3⟩ := h χ hχ hG
  have hex : ∃ b ∈ s p, d b ≠ 0 := by
    by_contra hc
    push Not at hc
    have hle : Ideal.span (s p : Set _) ≤ RingHom.ker d := Ideal.span_le.2 fun b hb => hc b hb
    have hm : β₁ ∈ Ideal.span (S p) := Ideal.subset_span hβ
    rw [hspan] at hm
    exact hd (hle hm)
  obtain ⟨b, hb, hdb⟩ := hex
  have hdD : d (D p ⟨b, hb⟩).β₁ ≠ 0 := by rw [hD]; exact hdb
  obtain ⟨χ', e1, e2⟩ := one_step hT (y p) (D p ⟨b, hb⟩) χ d h1 hdD h3
  exact ⟨⟨p, ⟨b, hb⟩⟩, χ', e1, e2⟩

theorem exists_boundary_sequence_tendsto (hB : BoundaryCharactersAreLimits) (x : BaseVarietyData F) [IsQuasiCompactSeparated x.XC] [SmoothOfRelativeDimension (domainDim F) x.fC] [IsAffineHom x.b]
    (hFT : Algebra.FiniteType ℂ x.B) (G₀ : x.u.J → Finset (GL RankFourIndex F)) (𝔖 : x.u.J → Set (PlacewiseMatrixTwo F))
    (hG₀ : ∀ j, IsSieg (x.u.Γ j) (G₀ j) (𝔖 j)) (χ : Γ(x.XC, x.U) →+* ℂ)
    (hχ : χ.comp (sectionsStructureHom x.fC x.U) = RingHom.id ℂ) (hG : ∀ g ∈ x.G x.i, χ g = 0) :
    ∃ j, ∃ g ∈ G₀ j, ∃ (ζ : ℕ → PlacewiseMatrixTwo F) (δ : BoundaryDatum F) (h : ∀ m, ⊤ ≤ x.u.π j (actF g.val (standardFrame₂ (ζ m))) ⁻¹ᵁ x.U),
      IsStandardSeq ζ δ ∧ ∀ t : Γ(x.XC, x.U), Tendsto (fun m => evalAt _ _ (h m) t) atTop (𝓝 (χ t)) := by
  letI : Algebra ℂ Γ(x.XC, x.U) := (sectionsStructureHom x.fC x.U).toAlgebra
  let χa : Γ(x.XC, x.U) →ₐ[ℂ] ℂ := { χ with commutes' := fun r => congr($hχ r) }
  have hF : Algebra.FiniteType ℂ Γ(x.XC, x.U) := hFT
  have hTop : Algebra.FiniteType ℂ (⊤ : Subalgebra ℂ Γ(x.XC, x.U)) :=
    Algebra.FiniteType.equiv hF Subalgebra.topEquiv.symm
  obtain ⟨j, g, hg, ζ, δ, h, hs, ht⟩ := hB F x.X x.XC x.fC x.ω x.b x.u x.k x.M x.s x.φ x.fam G₀ 𝔖 hG₀ x.i
    (x.r x.i) (x.G x.i) (fun j => x.good.rat x.i j) (x.good.aff x.i) (x.good.sup x.i) ⊤ hTop
    (fun _ => trivial) (fun _ _ => trivial) (fun _ _ _ => ⟨0, trivial⟩) (χa.comp (⊤ : Subalgebra ℂ _).val)
    (fun t ht => hG _ ht)
  exact ⟨j, g, hg, ζ, δ, h, hs, fun t => ht ⟨t, trivial⟩⟩

theorem std_dom {ζ : ℕ → PlacewiseMatrixTwo F} {δ : BoundaryDatum F} (h : IsStandardSeq ζ δ) (m : ℕ) : InDom (ζ m) := by
  cases δ with
  | none => exact IsSiegelStandardSeq.dom h m
  | some z => exact IsKlingenStandardSeq.dom h m

theorem act_unit (Z : Frame₃ F) : actF (1 : GL RankFourIndex F).val Z = Z := by
  funext w
  simp [actF]

theorem move_std (hA : StandardSequenceProperties) (x : BaseVarietyData F) {j j' : x.u.J} (e : j' = j) {g g' : GL RankFourIndex F} (hg : IsUni g)
    (hg' : IsUni g') {ζ : ℕ → PlacewiseMatrixTwo F} {δ : BoundaryDatum F} (h : ∀ m, ⊤ ≤ x.u.π j (actF g.val (standardFrame₂ (ζ m))) ⁻¹ᵁ x.U)
    (hs : IsStandardSeq ζ δ) (hc : cuspSubspace₂ g' δ.isSome = cuspSubspace₂ g δ.isSome) (χ : Γ(x.XC, x.U) → ℂ)
    (ht : ∀ t : Γ(x.XC, x.U), Tendsto (fun m => evalAt _ _ (h m) t) atTop (𝓝 (χ t))) :
    ∃ (ζ' : ℕ → PlacewiseMatrixTwo F) (δ' : BoundaryDatum F) (h' : ∀ m, ⊤ ≤ x.u.π j' (actF g'.val (standardFrame₂ (ζ' m))) ⁻¹ᵁ x.U),
      δ'.isSome = δ.isSome ∧ IsStandardSeq ζ' δ' ∧
      ∀ t : Γ(x.XC, x.U), Tendsto (fun m => evalAt _ _ (h' m) t) atTop (𝓝 (χ t)) := by
  subst e
  obtain ⟨n₁, -, -, n₄, -⟩ := hA F
  obtain ⟨ζ', δ', hh, hsome, hs', hm⟩ := n₄ g g' ζ δ hg hg' hs hc
  have eq : ∀ m, x.u.π j' (actF g'.val (standardFrame₂ (ζ' m))) = x.u.π j' (actF g.val (standardFrame₂ (ζ m))) := fun m =>
    (x.u.eq_iff j' j' _ _ (n₁ _ (std_dom hs' m) g' hg') (n₁ _ (std_dom hs m) g hg)).2
      ⟨rfl, 1, one_mem _, hh m, (hm m).1, by rw [act_unit]; exact (hm m).2⟩
  have h' : ∀ m, ⊤ ≤ x.u.π j' (actF g'.val (standardFrame₂ (ζ' m))) ⁻¹ᵁ x.U := fun m => by
    rw [eq m]; exact h m
  refine ⟨ζ', δ', h', hsome, hs', fun t => ?_⟩
  have := ht t
  refine this.congr fun m => ?_
  exact eval_congr (eq m).symm _ _ _ _
end SectionRestriction
end UniformisedCompactification
end
end
section
open Filter Topology MvPolynomial
noncomputable section
namespace UniformisedCompactification
namespace PolynomialRootBounds

variable {ι B : Type} [CommRing B] [Algebra ℂ B]

theorem alg_eval (P : MvPolynomial ι ℂ →ₐ[ℂ] B) (χ : B →ₐ[ℂ] ℂ) (a : MvPolynomial ι ℂ) :
    χ (P a) = eval (fun i => χ (P (X i))) a := by
  have h : χ.comp P = aeval (fun i => χ (P (X i))) := by
    apply MvPolynomial.algHom_ext; intro i; simp
  have h2 := DFunLike.congr_fun h a
  exact h2.trans (by rw [← MvPolynomial.coe_aeval_eq_eval]; rfl)

theorem root_fib (P : MvPolynomial ι ℂ →ₐ[ℂ] B) (χ : B →ₐ[ℂ] ℂ) (p : Polynomial (MvPolynomial ι ℂ)) (b : B)
    (h : p.eval₂ P.toRingHom b = 0) : (p.map (eval (fun i => χ (P (X i))))).eval (χ b) = 0 := by
  have h1 := congrArg (χ : B →+* ℂ) h
  rw [Polynomial.hom_eval₂, map_zero] at h1
  rw [Polynomial.eval_map]
  have h2 : (χ : B →+* ℂ).comp P.toRingHom = eval (fun i => χ (P (X i))) := by
    apply RingHom.ext; intro a; exact alg_eval P χ a
  rw [← h2]; exact h1

theorem coeff_bdd (a : MvPolynomial ι ℂ) (R : ℝ) : ∃ M : ℝ, ∀ c : ι → ℂ, (∀ i, ‖c i‖ ≤ R) → ‖eval c a‖ ≤ M := by
  have hK : IsCompact (Set.pi Set.univ fun _ : ι => Metric.closedBall (0 : ℂ) R) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun c => eval c a)
    (MvPolynomial.continuous_eval a).continuousOn
  exact ⟨M, fun c hc => hM c (fun i _ => by simpa using hc i)⟩

theorem root_bdd (p : Polynomial (MvPolynomial ι ℂ)) (hp : p.Monic) (R : ℝ) :
    ∃ C : ℝ, ∀ (c : ι → ℂ) (z : ℂ), (∀ i, ‖c i‖ ≤ R) → (p.map (eval c)).eval z = 0 → ‖z‖ ≤ C := by
  choose M hM using fun k => coeff_bdd (p.coeff k) R
  refine ⟨∑ k ∈ Finset.range p.natDegree, |M k| + 1, fun c z hc hz => ?_⟩
  have hm : (p.map (eval c)).Monic := hp.map _
  have h1 := Polynomial.IsRoot.norm_lt_cauchyBound hm.ne_zero hz
  have h1' : ‖z‖ < (Polynomial.cauchyBound (p.map (eval c)) : ℝ) := by exact_mod_cast h1
  refine h1'.le.trans ?_
  rw [Polynomial.cauchyBound, hm.leadingCoeff]
  simp only [nnnorm_one, div_one, NNReal.coe_add, NNReal.coe_one]
  gcongr
  have h0 : (0 : ℝ) ≤ ∑ k ∈ Finset.range p.natDegree, |M k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  lift (∑ k ∈ Finset.range p.natDegree, |M k|) to NNReal using h0 with S hS
  rw [NNReal.coe_le_coe]
  apply Finset.sup_le
  intro k hk
  rw [hp.natDegree_map] at hk
  rw [← NNReal.coe_le_coe, hS, coe_nnnorm, Polynomial.coeff_map]
  exact (hM k c hc).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun k => |M k|) (fun _ _ => abs_nonneg _) hk))

def convergenceSubalgebra (x : ℕ → (B →ₐ[ℂ] ℂ)) : Subalgebra ℂ B where
  carrier := {b | ∃ l, Tendsto (fun n => x n b) atTop (𝓝 l)}
  mul_mem' := by
    rintro a b ⟨l, hl⟩ ⟨m, hm⟩
    exact ⟨l * m, by simpa using hl.mul hm⟩
  add_mem' := by
    rintro a b ⟨l, hl⟩ ⟨m, hm⟩
    exact ⟨l + m, by simpa using hl.add hm⟩
  algebraMap_mem' r := ⟨r, by simp⟩

theorem exists_lim (x : ℕ → (B →ₐ[ℂ] ℂ)) (h : ∀ b, ∃ l, Tendsto (fun n => x n b) atTop (𝓝 l)) :
    ∃ χ : B →ₐ[ℂ] ℂ, ∀ b, Tendsto (fun n => x n b) atTop (𝓝 (χ b)) := by
  choose L hL using h
  refine ⟨{ toFun := L, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_, commutes' := ?_ }, hL⟩
  · exact tendsto_nhds_unique (hL 1) (by simp)
  · intro a b; exact tendsto_nhds_unique (hL _) (by simpa using (hL a).mul (hL b))
  · exact tendsto_nhds_unique (hL 0) (by simp)
  · intro a b; exact tendsto_nhds_unique (hL _) (by simpa using (hL a).add (hL b))
  · intro r; exact tendsto_nhds_unique (hL _) (by simp)

end PolynomialRootBounds
end UniformisedCompactification
end
end
section
open Filter Topology MvPolynomial
noncomputable section
namespace UniformisedCompactification
namespace PolynomialRootBounds

variable {ι B : Type} [CommRing B] [Algebra ℂ B]

theorem monic_of (P : MvPolynomial ι ℂ →ₐ[ℂ] B) (hf : P.toRingHom.Finite) (b : B) :
    ∃ p : Polynomial (MvPolynomial ι ℂ), p.Monic ∧ p.eval₂ P.toRingHom b = 0 :=
  hf.to_isIntegral b

theorem clause_one (P : MvPolynomial ι ℂ →ₐ[ℂ] B) (hf : P.toRingHom.Finite) (b : B) (R : ℝ) :
    ∃ C : ℝ, ∀ χ : B →ₐ[ℂ] ℂ, (∀ i, ‖χ (P (X i))‖ ≤ R) → ‖χ b‖ ≤ C := by
  obtain ⟨p, hp, h⟩ := monic_of P hf b
  obtain ⟨C, hC⟩ := root_bdd p hp R
  exact ⟨C, fun χ hχ => hC _ _ hχ (root_fib P χ p b h)⟩

theorem clause_two [Finite ι] (P : MvPolynomial ι ℂ →ₐ[ℂ] B) (hf : P.toRingHom.Finite) (x : ℕ → (B →ₐ[ℂ] ℂ)) (R : ℝ)
    (hx : ∀ n i, ‖x n (P (X i))‖ ≤ R) : ∃ (χ : B →ₐ[ℂ] ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
    ∀ b, Tendsto (fun n => x (φ n) b) atTop (𝓝 (χ b)) := by
  let _ := P.toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial ι ℂ) B := hf
  obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin (R := MvPolynomial ι ℂ) (M := B)
  let w : ι ⊕ Fin k → B := Sum.elim (fun i => P (X i)) g
  have hb : ∀ e, ∃ C : ℝ, ∀ n, ‖x n (w e)‖ ≤ C := fun e => by
    obtain ⟨C, hC⟩ := clause_one P hf (w e) R
    exact ⟨C, fun n => hC _ (hx n)⟩
  choose C hC using hb
  have hK : IsCompact (Set.pi Set.univ fun e => Metric.closedBall (0 : ℂ) (C e)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨v, -, φ, hφ, hv⟩ := hK.tendsto_subseq (x := fun n e => x n (w e))
    (fun n e _ => by simpa using hC e n)
  have hw : ∀ e, w e ∈ convergenceSubalgebra (fun n => x (φ n)) := fun e => ⟨v e, tendsto_pi_nhds.1 hv e⟩
  have hA : ∀ a, P a ∈ convergenceSubalgebra (fun n => x (φ n)) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C r =>
      have h : P (MvPolynomial.C r) = algebraMap ℂ B r := by rw [← MvPolynomial.algebraMap_eq, P.commutes]
      rw [h]; exact Subalgebra.algebraMap_mem _ r
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (hw (Sum.inl i))
  have hall : ∀ b, b ∈ convergenceSubalgebra (fun n => x (φ n)) := by
    intro b
    have hb : b ∈ Submodule.span (MvPolynomial ι ℂ) (Set.range g) := by rw [hg]; trivial
    induction hb using Submodule.span_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hw (Sum.inr j)
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul a y _ hy => rw [Algebra.smul_def]; exact mul_mem (hA a) hy
  obtain ⟨χ, hχ⟩ := exists_lim (fun n => x (φ n)) hall
  exact ⟨χ, φ, hφ, hχ⟩

theorem clause_three [Finite ι] (P : MvPolynomial ι ℂ →ₐ[ℂ] B) (hf : P.toRingHom.Finite)
    (x : ℕ → ℝ → (B →ₐ[ℂ] ℂ)) (c : ι → ℂ) (χ₀ χ₁ : B →ₐ[ℂ] ℂ)
    (hc : ∀ n b, ContinuousOn (fun t => x n t b) (Set.Icc 0 1))
    (ht : ∀ t : ℕ → ℝ, (∀ n, t n ∈ Set.Icc (0 : ℝ) 1) → ∀ i,
      Tendsto (fun n => x n (t n) (P (X i))) atTop (𝓝 (c i)))
    (h0 : ∀ b, Tendsto (fun n => x n 0 b) atTop (𝓝 (χ₀ b)))
    (h1 : ∀ b, Tendsto (fun n => x n 1 b) atTop (𝓝 (χ₁ b))) : χ₀ = χ₁ := by
  cases nonempty_fintype ι
  apply AlgHom.ext; intro b; by_contra hne
  obtain ⟨p, hp, hpb⟩ := monic_of P hf b
  have hQ : p.map (eval c) ≠ 0 := (hp.map _).ne_zero
  have hd : 0 < ‖χ₁ b - χ₀ b‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
  have hS : ((fun s => ‖s - χ₀ b‖) '' ((p.map (eval c)).roots.toFinset : Set ℂ)).Finite :=
    (Finset.finite_toSet _).image _
  obtain ⟨ρ, hρ, hρS⟩ := ((Set.Ioo_infinite hd).sdiff hS).nonempty
  have e0 : ∀ᶠ n in atTop, ‖x n 0 b - χ₀ b‖ < ρ := by
    have h : Tendsto (fun n => ‖x n 0 b - χ₀ b‖) atTop (𝓝 ‖χ₀ b - χ₀ b‖) := ((h0 b).sub_const _).norm
    rw [sub_self, norm_zero] at h
    exact h.eventually (gt_mem_nhds hρ.1)
  have e1 : ∀ᶠ n in atTop, ρ < ‖x n 1 b - χ₀ b‖ :=
    (((h1 b).sub_const _).norm).eventually (lt_mem_nhds hρ.2)
  have hcross : ∀ n, ∃ t ∈ Set.Icc (0 : ℝ) 1, (‖x n 0 b - χ₀ b‖ < ρ ∧ ρ < ‖x n 1 b - χ₀ b‖) →
      ‖x n t b - χ₀ b‖ = ρ := by
    intro n
    by_cases h : ‖x n 0 b - χ₀ b‖ < ρ ∧ ρ < ‖x n 1 b - χ₀ b‖
    · obtain ⟨t, ht', e⟩ := intermediate_value_Icc zero_le_one (f := fun t => ‖x n t b - χ₀ b‖)
        ((hc n b).sub continuousOn_const).norm ⟨h.1.le, h.2.le⟩
      exact ⟨t, ht', fun _ => e⟩
    · exact ⟨0, by simp, fun h' => absurd h' h⟩
  choose t ht0 hte using hcross
  have hlim := ht t ht0
  choose R hR using fun i => (Metric.isBounded_range_of_tendsto _ (hlim i)).exists_norm_le
  have hbd : ∀ n i, ‖x n (t n) (P (X i))‖ ≤ ∑ j, |R j| := fun n i =>
    (hR i _ ⟨n, rfl⟩).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |R j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  obtain ⟨χ, φ, hφ, hχ⟩ := clause_two P hf (fun n => x n (t n)) _ hbd
  have hcχ : (fun i => χ (P (X i))) = c :=
    funext fun i => tendsto_nhds_unique (hχ _) ((hlim i).comp hφ.tendsto_atTop)
  have hroot : (p.map (eval c)).eval (χ b) = 0 := by
    have h := root_fib P χ p b hpb
    rwa [hcχ] at h
  have hnorm : ‖χ b - χ₀ b‖ = ρ := by
    have h : Tendsto (fun n => ‖x (φ n) (t (φ n)) b - χ₀ b‖) atTop (𝓝 ‖χ b - χ₀ b‖) :=
      ((hχ b).sub_const _).norm
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
    filter_upwards [hφ.tendsto_atTop.eventually (e0.and e1)] with n hn
    exact (hte _ hn).symm
  refine hρS ⟨χ b, ?_, hnorm⟩
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  exact (Polynomial.mem_roots hQ).2 hroot

theorem lip_coeff (a : MvPolynomial ι ℂ) (c : ι → ℂ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (c' : ι → ℂ) (d : ℝ), 0 ≤ d → d ≤ 1 →
    (∀ i, ‖c' i - c i‖ ≤ d) → ‖eval c' a - eval c a‖ ≤ K * d := by
  induction a using MvPolynomial.induction_on with
  | C r => exact ⟨0, le_rfl, fun c' d _ _ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨K, hK, h⟩ := hp
    obtain ⟨L, hL, h'⟩ := hq
    refine ⟨K + L, by positivity, fun c' d h0 h1 hd => ?_⟩
    simp only [map_add]
    calc _ = ‖(eval c' p - eval c p) + (eval c' q - eval c q)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ K * d + L * d := add_le_add (h c' d h0 h1 hd) (h' c' d h0 h1 hd)
      _ = _ := by ring
  | mul_X p i hp =>
    obtain ⟨K, hK, h⟩ := hp
    refine ⟨K * (‖c i‖ + 1) + ‖eval c p‖, by positivity, fun c' d h0 h1 hd => ?_⟩
    simp only [map_mul, eval_X]
    have hci : ‖c' i‖ ≤ ‖c i‖ + 1 := by
      have h2 := norm_add_le (c' i - c i) (c i)
      rw [sub_add_cancel] at h2
      linarith [hd i]
    calc ‖eval c' p * c' i - eval c p * c i‖
        = ‖(eval c' p - eval c p) * c' i + eval c p * (c' i - c i)‖ := by ring_nf
      _ ≤ ‖eval c' p - eval c p‖ * ‖c' i‖ + ‖eval c p‖ * ‖c' i - c i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ (K * d) * (‖c i‖ + 1) + ‖eval c p‖ * d := by
          have h3 := h c' d h0 h1 hd
          have h4 := hd i
          gcongr
      _ = _ := by ring

theorem lip_poly (p : Polynomial (MvPolynomial ι ℂ)) (c : ι → ℂ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (c' : ι → ℂ) (d : ℝ) (z : ℂ), 0 ≤ d → d ≤ 1 → ‖z‖ ≤ 1 → (∀ i, ‖c' i - c i‖ ≤ d) →
    ‖(p.map (eval c')).eval z - (p.map (eval c)).eval z‖ ≤ K * d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨K, hK, h⟩ := hp
    obtain ⟨L, hL, h'⟩ := hq
    refine ⟨K + L, by positivity, fun c' d z h0 h1 hz hd => ?_⟩
    simp only [Polynomial.map_add, Polynomial.eval_add]
    calc _ = ‖((p.map (eval c')).eval z - (p.map (eval c)).eval z) +
            ((q.map (eval c')).eval z - (q.map (eval c)).eval z)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ K * d + L * d := add_le_add (h c' d z h0 h1 hz hd) (h' c' d z h0 h1 hz hd)
      _ = _ := by ring
  | monomial n a =>
    obtain ⟨K, hK, h⟩ := lip_coeff a c
    refine ⟨K, hK, fun c' d z h0 h1 hz hd => ?_⟩
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial]
    rw [← sub_mul, norm_mul, norm_pow]
    have h3 := h c' d h0 h1 hd
    have h4 : ‖z‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
    calc _ ≤ (K * d) * 1 := by gcongr
      _ = _ := by ring

theorem factor_zero (Q : Polynomial ℂ) (hQ : Q ≠ 0) : ∃ (μ : ℕ) (q : Polynomial ℂ), μ ≤ Q.natDegree ∧
    q.eval 0 ≠ 0 ∧ ∀ z, Q.eval z = z ^ μ * q.eval z := by
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ 0
  refine ⟨Q.rootMultiplicity 0, q, ?_, fun h => hnd ?_, fun z => ?_⟩
  · rw [← Polynomial.count_roots]
    exact (Multiset.count_le_card _ _).trans (Polynomial.card_roots' Q)
  · exact Polynomial.dvd_iff_isRoot.2 h
  · conv_lhs => rw [hq]
    simp

theorem clause_four (P : MvPolynomial ι ℂ →ₐ[ℂ] B) (hf : P.toRingHom.Finite) (b : B) :
    ∃ D : ℕ, 0 < D ∧ ∀ (x : ℕ → (B →ₐ[ℂ] ℂ)) (c : ι → ℂ) (d : ℕ → ℝ),
    (∀ n i, ‖x n (P (X i)) - c i‖ ≤ d n) → Tendsto d atTop (𝓝 0) → Tendsto (fun n => x n b) atTop (𝓝 0) →
    ∃ C : ℝ, ∀ᶠ n in atTop, ‖x n b‖ ^ D ≤ C * d n := by
  obtain ⟨p, hp, hpb⟩ := monic_of P hf b
  refine ⟨p.natDegree + 1, Nat.succ_pos _, fun x c d hd hd0 hx => ?_⟩
  obtain ⟨μ, q, hμ, hq0, hfac⟩ := factor_zero (p.map (eval c)) (hp.map _).ne_zero
  rw [hp.natDegree_map] at hμ
  obtain ⟨K, hK, hL⟩ := lip_poly p c
  have hm : 0 < ‖q.eval 0‖ / 2 := half_pos (norm_pos_iff.2 hq0)
  have hqc : Tendsto (fun n => q.eval (x n b)) atTop (𝓝 (q.eval 0)) :=
    (q.continuous.tendsto 0).comp hx
  have e1 : ∀ᶠ n in atTop, ‖q.eval 0‖ / 2 < ‖q.eval (x n b)‖ :=
    hqc.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.2 hq0)))
  have e2 : ∀ᶠ n in atTop, ‖x n b‖ < 1 := by
    have h := hx.norm
    rw [norm_zero] at h
    exact h.eventually (gt_mem_nhds one_pos)
  have e3 : ∀ᶠ n in atTop, d n < 1 := hd0.eventually (gt_mem_nhds one_pos)
  have core : ∀ (n : ℕ) (e : ℝ), 0 ≤ e → e ≤ 1 → (∀ i, ‖x n (P (X i)) - c i‖ ≤ e) →
      ‖q.eval 0‖ / 2 < ‖q.eval (x n b)‖ → ‖x n b‖ < 1 →
      ‖x n b‖ ^ (p.natDegree + 1) ≤ K / (‖q.eval 0‖ / 2) * e := by
    intro n e h0 h1 he hq h2
    have hl := hL (fun i => x n (P (X i))) e (x n b) h0 h1 h2.le he
    rw [root_fib P (x n) p b hpb, zero_sub, norm_neg, hfac, norm_mul, norm_pow] at hl
    have hpow : ‖x n b‖ ^ (p.natDegree + 1) ≤ ‖x n b‖ ^ μ :=
      pow_le_pow_of_le_one (norm_nonneg _) h2.le (by omega)
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    calc _ ≤ ‖x n b‖ ^ μ * ‖q.eval (x n b)‖ := by gcongr
      _ ≤ _ := hl
  by_cases hι : Nonempty ι
  · obtain ⟨i⟩ := hι
    refine ⟨K / (‖q.eval 0‖ / 2), ?_⟩
    filter_upwards [e1, e2, e3] with n h1 h2 h3
    exact core n (d n) ((norm_nonneg _).trans (hd n i)) h3.le (hd n) h1 h2
  · refine ⟨0, ?_⟩
    filter_upwards [e1, e2] with n h1 h2
    have h := core n 0 le_rfl zero_le_one (fun i => absurd ⟨i⟩ hι) h1 h2
    simpa using h

end PolynomialRootBounds

theorem tCpt : FiniteMapsAreProper := fun _ _ _ _ _ P hf =>
  ⟨PolynomialRootBounds.clause_one P hf, PolynomialRootBounds.clause_two P hf, PolynomialRootBounds.clause_three P hf, PolynomialRootBounds.clause_four P hf⟩

end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace Ctx
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def UniMat (A : Matrix RankFourIndex RankFourIndex F) : Prop := (A.map (cmConj F))ᵀ * Sfm F * A = Sfm F

theorem UniMat.mul {A B : Matrix RankFourIndex RankFourIndex F} (hA : UniMat A) (hB : UniMat B) : UniMat (A * B) := by
  unfold UniMat at *
  rw [Matrix.map_mul, transpose_mul]
  calc (B.map (cmConj F))ᵀ * (A.map (cmConj F))ᵀ * Sfm F * (A * B)
      = (B.map (cmConj F))ᵀ * ((A.map (cmConj F))ᵀ * Sfm F * A) * B := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hA, hB]

theorem UniMat.inv {A P : Matrix RankFourIndex RankFourIndex F} (hA : UniMat A) (e : A * P = 1) : UniMat P := by
  unfold UniMat at *
  have h1 : (P.map (cmConj F))ᵀ * (A.map (cmConj F))ᵀ = 1 := by
    rw [← transpose_mul, ← Matrix.map_mul, e]
    simp
  calc (P.map (cmConj F))ᵀ * Sfm F * P
      = (P.map (cmConj F))ᵀ * ((A.map (cmConj F))ᵀ * Sfm F * A) * P := by rw [hA]
    _ = ((P.map (cmConj F))ᵀ * (A.map (cmConj F))ᵀ) * Sfm F * (A * P) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, e]; simp

theorem uni_diag (one : Bool) (T : ℕ) (hT : 0 < T) :
    UniMat (diagonal (fun i => (T : F) ^ wtW one i) : Matrix RankFourIndex RankFourIndex F) := by
  have hT' : (T : F) ≠ 0 := Nat.cast_ne_zero.2 hT.ne'
  unfold UniMat
  have hc : (diagonal (fun i => (T : F) ^ wtW one i) : Matrix RankFourIndex RankFourIndex F).map (cmConj F) =
      diagonal (fun i => (T : F) ^ wtW one i) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [map_zpow₀]
    · simp [h]
  rw [hc, diagonal_transpose]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [mul_diagonal, diagonal_mul, Sfm, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_mul, one_apply] <;>
    by_cases h : i = j <;> simp only [h, if_true, if_false, mul_zero, zero_mul, mul_one] <;>
    subst_vars <;> cases one <;> fin_cases j <;> simp [wtW, hT']

theorem uni_lev (g : GL RankFourIndex F) (hg : IsUni g) (one : Bool) (T : ℕ) (hT : 0 < T) : UniMat (leviElement g one T) := by
  have h1 : UniMat g.val := hg
  exact (h1.mul (uni_diag one T hT)).mul (h1.inv (by simp))

theorem uni_at {A : Matrix RankFourIndex RankFourIndex F} (hg : UniMat A) (w : InfinitePlace F) :
    (A.map w.embedding)ᴴ * Sfm ℂ * A.map w.embedding = Sfm ℂ := by
  have hS : (Sfm F).map w.embedding = Sfm ℂ := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Sfm, Matrix.one_apply]
  have h1 := congrArg (fun M => M.map w.embedding) hg
  simp only [Matrix.map_mul, hS] at h1
  have h2 : ((A.map (cmConj F))ᵀ).map w.embedding = (A.map w.embedding)ᴴ := by
    ext i j
    simp [cmConj, conjTranspose_apply, IsCMField.complexEmbedding_complexConj]
  rwa [h2] at h1

theorem neg_act {A : Matrix RankFourIndex RankFourIndex F} (hA : UniMat A) {Z : Frame₃ F} (hZ : IsNeg Z) : IsNeg (actF A Z) := by
  intro w
  have e : (actF A Z w)ᴴ * Sfm ℂ * actF A Z w = (Z w)ᴴ * Sfm ℂ * Z w := by
    simp only [actF, conjTranspose_mul]
    calc (Z w)ᴴ * (A.map w.embedding)ᴴ * Sfm ℂ * (A.map w.embedding * Z w)
        = (Z w)ᴴ * ((A.map w.embedding)ᴴ * Sfm ℂ * A.map w.embedding) * Z w := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [uni_at hA w]
  rw [e]
  exact hZ w

def adaptBC (x : BaseVarietyData F) {l : ℕ} (c : Cor l x.f x.ω) {YC : SmallScheme₂} (gC : YC ⟶ Sp ℂ) (b' : YC ⟶ c.Y)
    (sq : IsPullback b' gC (c.p₁ ≫ x.f) (specMapOfRingHom₂ (algebraMap x.R ℂ))) : CorrespondenceBaseChange₃ c (algebraMap x.R ℂ) x.fC x.b where
  Y := YC
  g := gC
  b := b'
  sq := sq
  q₁ := x.sq.lift (b' ≫ c.p₁) gC (by rw [Category.assoc]; exact sq.w)
  q₂ := x.sq.lift (b' ≫ c.p₂) gC (by rw [Category.assoc, c.ov]; exact sq.w)
  q₁a := x.sq.lift_fst ..
  q₂a := x.sq.lift_fst ..
  q₁h := x.sq.lift_snd ..
  q₂h := x.sq.lift_snd ..
  σ δ := sq.lift (b' ≫ c.σ δ) gC (by
    rw [Category.assoc, ← Category.assoc (c.σ δ), c.gal.ovr]; exact sq.w)
  σb δ := sq.lift_fst ..
  σq δ := x.sq.hom_ext (by
      rw [Category.assoc, x.sq.lift_fst, ← Category.assoc, sq.lift_fst, Category.assoc, c.gal.ovr])
    (by rw [Category.assoc, x.sq.lift_snd, sq.lift_snd])

end Ctx
open Ctx

theorem adaptedCorrespondenceDataExists_holds : AdaptedCorrespondenceDataExists := by
  intro F _ _ _ x l c j g one T hg hT hA
  obtain ⟨YC, gC, b', sq, u', ι, j', κ, rfl, hκ, h1, h2, h3, h4⟩ := hA
  have hlev := uni_lev g hg one T hT
  have extX : ∀ p p' : Sp ℂ ⟶ x.XC, p ≫ x.b = p' ≫ x.b → p ≫ x.fC = 𝟙 _ → p' ≫ x.fC = 𝟙 _ → p = p' :=
    fun p p' e e1 e2 => x.sq.hom_ext e (e1.trans e2.symm)
  have extY : ∀ p p' : Sp ℂ ⟶ YC, p ≫ b' = p' ≫ b' → p ≫ gC = 𝟙 _ → p' ≫ gC = 𝟙 _ → p = p' :=
    fun p p' e e1 e2 => sq.hom_ext e (e1.trans e2.symm)
  let y := adaptBC x c gC b' sq
  have hq₁ : ∀ p : Sp ℂ ⟶ YC, (p ≫ y.q₁) ≫ x.b = p ≫ b' ≫ c.p₁ := fun p =>
    (Category.assoc (W := Sp ℂ) (X := YC) p y.q₁ x.b).trans (congrArg (p ≫ ·) y.q₁a)
  have hq₂ : ∀ p : Sp ℂ ⟶ YC, (p ≫ y.q₂) ≫ x.b = p ≫ b' ≫ c.p₂ := fun p =>
    (Category.assoc (W := Sp ℂ) (X := YC) p y.q₂ x.b).trans (congrArg (p ≫ ·) y.q₂a)
  have hf₁ : ∀ p : Sp ℂ ⟶ YC, (p ≫ y.q₁) ≫ x.fC = p ≫ gC := fun p =>
    (Category.assoc (W := Sp ℂ) (X := YC) p y.q₁ x.fC).trans (congrArg (p ≫ ·) y.q₁h)
  have hf₂ : ∀ p : Sp ℂ ⟶ YC, (p ≫ y.q₂) ≫ x.fC = p ≫ gC := fun p =>
    (Category.assoc (W := Sp ℂ) (X := YC) p y.q₂ x.fC).trans (congrArg (p ≫ ·) y.q₂h)
  have hσ : ∀ (p : Sp ℂ ⟶ YC) δ, (p ≫ y.σ δ) ≫ b' = p ≫ b' ≫ c.σ δ := fun p δ =>
    (Category.assoc (W := Sp ℂ) (X := YC) (Y := YC) p (y.σ δ) b').trans (congrArg (p ≫ ·) (y.σb δ))
  have hσg : ∀ (p : Sp ℂ ⟶ YC) δ, (p ≫ y.σ δ) ≫ gC = p ≫ gC := fun p δ =>
    (Category.assoc (W := Sp ℂ) (X := YC) (Y := YC) p (y.σ δ) gC).trans (congrArg (p ≫ ·) (sq.lift_snd _ _ _))
  refine ⟨{ y := y, u' := u', ι := ι, j' := j', κ := κ, g := g, one := one, T := T, uni := hg, ParameterPos := hT, κne := hκ,
            sub := fun m => (h1 m).1, π₁ := ?_, φeq := ?_, π₂ := ?_, θeq := ?_, gal := ?_ }, rfl, rfl, rfl, rfl⟩
  · intro m Z hZ
    exact extX _ _ ((hq₁ _).trans ((h1 m).2 Z hZ).1) ((hf₁ _).trans (u'.ovr m Z hZ)) (x.u.ovr _ Z hZ)
  · intro m Z hZ i
    exact ((h1 m).2 Z hZ).2 i
  · intro Z hZ
    exact extX _ _ ((hq₂ _).trans (h2 Z hZ)) ((hf₂ _).trans (u'.ovr j' Z hZ)) (x.u.ovr _ _ (neg_act hlev hZ))
  · intro i i' Z h hZ
    exact h3 i i' Z h hZ
  · intro δ
    rcases h4 δ with ⟨m, hm, γ, hγ, e⟩ | ⟨γ, hγ, e, e'⟩
    · exact Or.inl ⟨m, hm, γ, hγ, fun Z hZ => extY _ _ ((hσ _ δ).trans (e Z hZ))
        ((hσg _ δ).trans (u'.ovr j' Z hZ)) (u'.ovr m _ (neg_act hγ hZ))⟩
    · exact Or.inr ⟨γ, hγ, fun Z hZ => extY _ _ ((hσ _ δ).trans (e Z hZ))
        ((hσg _ δ).trans (u'.ovr j' Z hZ)) (u'.ovr j' _ (neg_act ((x.u.ari _).uni γ hγ) hZ)), e'⟩
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
noncomputable section
namespace UniformisedCompactification
def SeriesFamilyNoCommonZero : Prop := AllF fun F _ _ _ => SiegAll F → ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ K₀ : ℕ, 0 < K₀ →
  ∃ (M K : ℕ) (L : Fin M → Matrix RankFourIndex (Fin 2) F) (k : Fin M → ℕ), 0 < K ∧ K₀ ∣ K ∧ (∀ i, IsSemi (L i) ∧ IsWt (k i) ∧ k i ∣ K) ∧
    IsFormFamilyWithoutCommonZero Γ K fun i Z => poincareEisenstein Γ (L i) (k i) Z ^ (K / k i)
end UniformisedCompactification
end
end
section
noncomputable section
namespace UniformisedCompactification

theorem tVal : IdealIntegralDependenceProperties := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R S _ _ φ I M a h
    exact EtaleDuality.IntegralClosureOfIdeal.map_int φ I (I.map φ) M a le_rfl h
  · intro R _ I M a c h
    have h1 := EtaleDuality.IntegralClosureOfIdeal.mul_int (EtaleDuality.IntegralClosureOfIdeal.of_mem (I := I) (M := 0) (a := c) (by simp)) h
    simpa using h1
  · intro R _ _ _ I M a h
    exact Cvx.red_int I M a h
  · intro D K _ _ _ _ _ G M a hG hi
    exact Cvx.val_int D K G M a hG hi

end UniformisedCompactification
end
end
