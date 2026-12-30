import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.AttachedGaloisRepresentations
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura
abbrev SmallScheme₃ : Type 1 := Scheme.{0}
abbrev Sp (R : Type) [CommRing R] : SmallScheme₃ := Spec (CommRingCat.of R)
abbrev spectrumMap₂ {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) : Sp S ⟶ Sp R :=
  Spec.map (CommRingCat.ofHom φ)
attribute [local instance] MvPolynomial.gradedAlgebra in
def IsProj {R : Type} [CommRing R] {X : SmallScheme₃} (f : X ⟶ Sp R) : Prop :=
  ∃ (M : ℕ) (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R)),
    IsFinite i ∧ i ≫ ProjSpace.π R M = f
def SP (d : ℕ) {R : Type} [CommRing R] {X : SmallScheme₃} (f : X ⟶ Sp R) : Prop :=
  SmoothOfRelativeDimension d f ∧ IsProj f
def IsFiniteEtale {X Y : SmallScheme₃} (c : X ⟶ Y) : Prop := IsFinite c ∧ Etale c
def Pts {R A : Type} [CommRing R] [CommRing A] {X : SmallScheme₃} (f : X ⟶ Sp R) (φ : R →+* A) : Type :=
  {x : Sp A ⟶ X // x ≫ f = spectrumMap₂ φ}
section
variable {R A A' : Type} [CommRing R] [CommRing A] [CommRing A'] {X Y : SmallScheme₃} {f : X ⟶ Sp R}
  {f' : Y ⟶ Sp R} {φ : R →+* A}
def Pts.map (x : Pts f φ) (c : X ⟶ Y) (h : c ≫ f' = f) : Pts f' φ :=
  ⟨x.1 ≫ c, by rw [Category.assoc, h, x.2]⟩
abbrev bc (f : X ⟶ Sp R) (φ : R →+* A) : SmallScheme₃ := pullback f (spectrumMap₂ φ)
def bcMap (φ : R →+* A) (c : X ⟶ Y) (h : c ≫ f' = f) : bc f φ ⟶ bc f' φ :=
  pullback.map _ _ _ _ c (𝟙 _) (𝟙 _) (by simp [h]) (by simp)
def galMap (f : X ⟶ Sp R) (φ : R →+* A) (σ : A →+* A) : bc f φ ⟶ bc f φ :=
  if h : σ.comp φ = φ then pullback.map _ _ _ _ (𝟙 _) (spectrumMap₂ σ) (𝟙 _) (by simp)
    (by rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]) else 𝟙 _
end
abbrev LocalizedIntegers {k : Fld} (w : HeightOneSpectrum (𝓞 k)) : Type := Localization.AtPrime w.asIdeal
abbrev ClosureValuationRing (P : Ideal Zb) [P.IsPrime] : Type := Localization.AtPrime P
abbrev primeResidueField (P : Ideal Zb) [P.IsPrime] : Type := IsLocalRing.ResidueField (ClosureValuationRing P)
def LocalizedIntegers.toK {k : Fld} (w : HeightOneSpectrum (𝓞 k)) : LocalizedIntegers w →+* k :=
  IsLocalization.lift (M := w.asIdeal.primeCompl) (g := algebraMap (𝓞 k) k) fun y =>
    (IsUnit.mk0 _ fun h => y.2 (by
      rw [(map_eq_zero_iff _ RingOfIntegers.coe_injective).1 h]; exact w.asIdeal.zero_mem))
def LocalizedIntegers.toQ {k : Fld} (w : HeightOneSpectrum (𝓞 k)) : LocalizedIntegers w →+* Qb := (algebraMap k Qb).comp (LocalizedIntegers.toK w)
def ClosureValuationRing.toQ (P : Ideal Zb) [P.IsPrime] : ClosureValuationRing P →+* Qb :=
  IsLocalization.lift (M := P.primeCompl) (g := algebraMap Zb Qb) fun y =>
    (IsUnit.mk0 _ fun h => y.2 (by
      rw [(map_eq_zero_iff _ RingOfIntegers.coe_injective).1 h]; exact P.zero_mem))
structure Over (k : Fld) (w : HeightOneSpectrum (𝓞 k)) where
  P : Ideal Zb
  max : P.IsMaximal
  ov : w.asIdeal = P.comap (algebraMap (𝓞 k) Zb)
namespace Over
variable {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (v : Over k w)
instance : v.P.IsMaximal := v.max
def toO : LocalizedIntegers w →+* ClosureValuationRing v.P := Localization.localRingHom _ _ (algebraMap (𝓞 k) Zb) v.ov
def toRes : LocalizedIntegers w →+* primeResidueField v.P := (IsLocalRing.residue _).comp v.toO
variable {X : SmallScheme₃} {f : X ⟶ Sp (LocalizedIntegers w)}
def Red (x : Pts f (LocalizedIntegers.toQ w)) (z : Pts f v.toRes) : Prop := ∃ y : Pts f v.toO,
  spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ y.1 = x.1 ∧ spectrumMap₂ (IsLocalRing.residue (ClosureValuationRing v.P)) ≫ y.1 = z.1
def Fr (r : ℕ) (z z' : Pts f v.toRes) : Prop := ∃ σ : primeResidueField v.P →+* primeResidueField v.P,
  (∀ a, σ a = a ^ Nat.card (𝓞 k ⧸ w.asIdeal) ^ r) ∧ z'.1 = spectrumMap₂ σ ≫ z.1
end Over
structure IntegralCorrespondence {k : Fld} {w : HeightOneSpectrum (𝓞 k)} {X : SmallScheme₃} (f : X ⟶ Sp (LocalizedIntegers w)) where
  C : SmallScheme₃
  g : C ⟶ Sp (LocalizedIntegers w)
  c₁ : C ⟶ X
  c₂ : C ⟶ X
  h₁ : c₁ ≫ f = g
  h₂ : c₂ ≫ f = g
  fin : IsFinite c₂
  fe : IsFiniteEtale (bcMap (LocalizedIntegers.toQ w) c₂ h₂)
def IntegralCorrespondence.cnt {k : Fld} {w : HeightOneSpectrum (𝓞 k)} {X : SmallScheme₃} {f : X ⟶ Sp (LocalizedIntegers w)} (c : IntegralCorrespondence f)
    (v : Over k w) (x : Pts f (LocalizedIntegers.toQ w)) (T : Pts f v.toRes → Prop) : ℕ :=
  Nat.card {y : Pts c.g (LocalizedIntegers.toQ w) // y.map c.c₂ c.h₂ = x ∧ ∃ z, v.Red (y.map c.c₁ c.h₁) z ∧ T z}

structure Coh (l : ℕ) [Fact l.Prime] where
  H : SmallScheme₃ → ℕ → ModuleCat.{0} ℚ_[l]
  pull : ∀ {X Y : SmallScheme₃}, (X ⟶ Y) → ∀ i, H Y i →ₗ[ℚ_[l]] H X i
  tr : ∀ {X Y : SmallScheme₃}, (X ⟶ Y) → ∀ i, H X i →ₗ[ℚ_[l]] H Y i
variable {l : ℕ} [Fact l.Prime]
def Coh.gal (W : Coh l) {R : Type} [CommRing R] {X : SmallScheme₃} (f : X ⟶ Sp R) (φ : R →+* Qb) (i : ℕ) (g : G) :
    Module.End ℚ_[l] (W.H (bc f φ) i) := W.pull (galMap f φ (g : Qb →+* Qb)) i
def Coh.op (W : Coh l) {k : Fld} {w : HeightOneSpectrum (𝓞 k)} {X : SmallScheme₃} {f : X ⟶ Sp (LocalizedIntegers w)} (c : IntegralCorrespondence f)
    (i : ℕ) : Module.End ℚ_[l] (W.H (bc f (LocalizedIntegers.toQ w)) i) :=
  W.tr (bcMap (LocalizedIntegers.toQ w) c.c₂ c.h₂) i ∘ₗ W.pull (bcMap (LocalizedIntegers.toQ w) c.c₁ c.h₁) i

structure WeilCoh (W : Coh l) : Prop where
  pull_id : ∀ X i, W.pull (𝟙 X) i = LinearMap.id
  pull_comp : ∀ {X Y Z : SmallScheme₃} (a : X ⟶ Y) (b : Y ⟶ Z) i, W.pull (a ≫ b) i = W.pull a i ∘ₗ W.pull b i
  pull_tr : ∀ {X Y Y' : SmallScheme₃} (y : Y ⟶ Sp Qb) (c : X ⟶ Y) (b : Y' ⟶ Y) (I : Type) [Fintype I]
    (a : I → (Y' ⟶ X)) (d : ℕ), SP d y → SP d (b ≫ y) → IsFiniteEtale c → (∀ j, a j ≫ c = b) →
    (∀ (p : Sp Qb ⟶ Y') (x : Sp Qb ⟶ X), p ≫ b ≫ y = 𝟙 _ → x ≫ c = p ≫ b → ∃! j, p ≫ a j = x) →
    ∀ i, W.pull b i ∘ₗ W.tr c i = ∑ j, W.pull (a j) i
  tr_pull : ∀ {X Y : SmallScheme₃} (y : Y ⟶ Sp Qb) (c : X ⟶ Y) (d m : ℕ), SP d y → IsFiniteEtale c →
    (∀ p : Sp Qb ⟶ Y, p ≫ y = 𝟙 _ → Nat.card {x : Sp Qb ⟶ X // x ≫ c = p} = m) →
    ∀ i, W.tr c i ∘ₗ W.pull c i = (m : ℚ_[l]) • LinearMap.id
  fin : ∀ {X : SmallScheme₃} (f : X ⟶ Sp Qb) (d : ℕ), SP d f →
    (∀ i, Module.Finite ℚ_[l] (W.H X i)) ∧ ∀ i, 2 * d < i → Subsingleton (W.H X i)
  pd : ∀ d : ℕ, ∃ b : ∀ {X : SmallScheme₃} (_ : X ⟶ Sp Qb) (i j : ℕ), W.H X i →ₗ[ℚ_[l]] W.H X j →ₗ[ℚ_[l]] ℚ_[l],
    (∀ {X : SmallScheme₃} (f : X ⟶ Sp Qb) i j, SP d f → i + j = 2 * d → ∀ x, (∀ y, b f i j x y = 0) → x = 0) ∧
    ∀ {X Y : SmallScheme₃} (f : Y ⟶ Sp Qb) (c : X ⟶ Y) i j, SP d f → IsFiniteEtale c → i + j = 2 * d →
      (∀ x y, b f i j (W.tr c i x) y = b (c ≫ f) i j x (W.pull c j y)) ∧
      ∀ x y, b f i j x (W.tr c j y) = b (c ≫ f) i j (W.pull c i x) y
  cont : ∀ (k : Fld) [FiniteDimensional ℚ k] {X : SmallScheme₃} (f : X ⟶ Sp k) (d i : ℕ), SP d f →
    ∀ (x : W.H (bc f (algebraMap k Qb)) i) (u : Module.Dual ℚ_[l] (W.H (bc f (algebraMap k Qb)) i)),
      ContinuousOn (fun g => u (W.gal f (algebraMap k Qb) i g x)) (Gal k)
  unr : ∀ (k : Fld) [FiniteDimensional ℚ k] (w : HeightOneSpectrum (𝓞 k)) (v : Over k w) {X : SmallScheme₃}
    (f : X ⟶ Sp (LocalizedIntegers w)) (d i : ℕ), SP d f → (l : Zb) ∉ v.P → ∀ g ∈ Ine v.P ⊓ Gal k,
      W.gal f (LocalizedIntegers.toQ w) i g = 1
  lefschetzWeights : ∀ (k : Fld) [FiniteDimensional ℚ k] (w : HeightOneSpectrum (𝓞 k)) (v : Over k w) {X : SmallScheme₃}
    (f : X ⟶ Sp (LocalizedIntegers w)) (d : ℕ) (c : IntegralCorrespondence f) (s : Pts f v.toRes → Pts f (LocalizedIntegers.toQ w)) (φ : G), SP d f →
    (l : Zb) ∉ v.P → IsFrob k v.P φ → (∀ z, v.Red (s z) z) → ∀ᶠ r in Filter.atTop,
      {z | c.cnt v (s z) (fun z' => v.Fr r z' z) ≠ 0}.Finite ∧
      ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i *
        LinearMap.trace ℚ_[l] _ (W.op c i * W.gal f (LocalizedIntegers.toQ w) i (φ⁻¹ ^ r)) =
      ∑ᶠ z, (c.cnt v (s z) (fun z' => v.Fr r z' z) : ℚ_[l])
  conc : ∀ (k : Fld) [FiniteDimensional ℚ k] (w : HeightOneSpectrum (𝓞 k)) (v : Over k w) {X : SmallScheme₃}
    (f : X ⟶ Sp (LocalizedIntegers w)) (d : ℕ) (U : X.Opens) (I : Type) [Fintype I] (c : I → IntegralCorrespondence f) (n : I → ℤ),
    SP d f → (l : Zb) ∉ v.P → IsAffine (bc (U.ι ≫ f) v.toRes) →
    (∀ x z z', v.Red x z → ¬ (⊤ ≤ z.1 ⁻¹ᵁ U) → ∑ a, n a * ((c a).cnt v x (· = z') : ℤ) = 0) →
    ∀ i < d, ∑ a, n a • W.op (c a) i = 0

def SubQ {V : Type} [AddCommGroup V] [Module ℚ_[l] V] (H : Subgroup G) (ρ : G → Module.End ℚ_[l] V)
    {N : ℕ} (r : Rep N (Ql l)) : Prop :=
  ∃ (A : Submodule (Ql l) (TensorProduct ℚ_[l] (Ql l) V)) (π : A →ₗ[Ql l] (Fin N → Ql l)),
    Function.Surjective π ∧ ∀ g ∈ H, ∀ x : A, ∃ h : (ρ g).baseChange (Ql l) x ∈ A,
      π ⟨_, h⟩ = (r g).val.mulVec (π x)
def CrisBox (d : ℕ) {N : ℕ} (k : Fld) (P : Ideal Zb) (r : Rep N (Ol l)) : Prop :=
  PadicHodge.cris N l k P r ∧ ∃ M, PadicHodge.deRhamWithHodgeTateWeights N l k P r M ∧ ∀ j, ∀ a ∈ M j, 0 ≤ a ∧ a ≤ (d : ℤ)
def Coh.Cris (W : Coh l) : Prop := ∀ (k : Fld) [FiniteDimensional ℚ k] (w : HeightOneSpectrum (𝓞 k))
  (v : Over k w) {X : SmallScheme₃} (f : X ⟶ Sp (LocalizedIntegers w)) (d i N : ℕ) (r : Rep N (Ol l)), SP d f → (l : Zb) ∈ v.P →
  IsRep (loc k v.P) r → SubQ (loc k v.P) (W.gal f (LocalizedIntegers.toQ w) i) (gen r) → CrisBox d k v.P r
def HasCoh : Prop := ∀ (l : ℕ) [Fact l.Prime], ∃ W : Coh l, WeilCoh W ∧ W.Cris
end UnitarySimilitudeShimura
