import Gln.Functoriality.SmallRank.EtaleCohomology.SheavesToFunctors.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.Statement
section

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
namespace PerfectRingCohomology
noncomputable section
variable (l : ℕ) [Fact l.Prime]
abbrev cZ (X : UnitarySimilitudeShimura.SmallScheme₃) (n : ℕ) : EtaleCohomologyTheory.Sh ℤ_[l] X := (EtaleCohomologyTheory.cst ℤ_[l] X).obj (EtaleSheafToFunctor.ZModPowModule l n)
abbrev EtaleCohomologyModPower (X : UnitarySimilitudeShimura.SmallScheme₃) (i n : ℕ) : Type := Ext (EtaleCohomologyTheory.one ℤ_[l] X) (cZ l X n) i
variable {l}
def EtaleCohomologyModPower.pb {X Y : UnitarySimilitudeShimura.SmallScheme₃} (a : X ⟶ Y) {i n : ℕ} (x : EtaleCohomologyModPower l Y i n) : EtaleCohomologyModPower l X i n :=
  (Ext.mk₀ ((EtaleCohomologyTheory.constantSheafPullbackIso ℤ_[l] a).inv.app _)).comp
    ((x.mapExactFunctor (EtaleCohomologyTheory.pb ℤ_[l] a)).comp (Ext.mk₀ ((EtaleCohomologyTheory.constantSheafPullbackIso ℤ_[l] a).hom.app _)) (add_zero i))
    (zero_add i)
variable (l) in
def EtaleCohomologyLimit (X : UnitarySimilitudeShimura.SmallScheme₃) (i : ℕ) : Submodule ℤ_[l] (∀ n, EtaleCohomologyModPower l X i n) where
  carrier := {x | ∀ n m (h : m ≤ n),
    (x n).comp (Ext.mk₀ ((EtaleCohomologyTheory.cst ℤ_[l] X).map (EtaleSheafToFunctor.ZModPowModule.r h))) (add_zero i) = x m}
  zero_mem' n m h := by simp
  add_mem' {x y} a b n m h := by simp [Ext.add_comp, a n m h, b n m h]
  smul_mem' c x a n m h := by simp [Ext.smul_comp, a n m h]
structure EtIn (W : UnitarySimilitudeShimura.Coh l) : Prop where
  real : ∃ q : ∀ X i, EtaleCohomologyLimit l X i →ₛₗ[algebraMap ℤ_[l] ℚ_[l]] W.H X i,
    (∀ X i, Submodule.span ℚ_[l] (Set.range (q X i)) = ⊤) ∧
    ∀ {X Y : UnitarySimilitudeShimura.SmallScheme₃} (a : X ⟶ Y) i (y : EtaleCohomologyLimit l Y i), ∃ x : EtaleCohomologyLimit l X i,
      (∀ n, x.1 n = EtaleCohomologyModPower.pb a (y.1 n)) ∧ q X i x = W.pull a i (q Y i y)
  cyc : ∀ {X : UnitarySimilitudeShimura.SmallScheme₃} (f : X ⟶ UnitarySimilitudeShimura.Sp Qb) (d : ℕ), UnitarySimilitudeShimura.SP d f → IsIntegral X → ∀ n,
    ∃ t : EtaleCohomologyModPower l X (d + d) n, ∀ x, ∃ a : ℤ_[l], x = a • t
  nd : ∀ {X : UnitarySimilitudeShimura.SmallScheme₃} (f : X ⟶ UnitarySimilitudeShimura.Sp Qb) (d : ℕ), UnitarySimilitudeShimura.SP d f → ∀ i j n (h : i + j = d + d) (x : EtaleCohomologyModPower l X i n),
    (∀ y : Ext (cZ l X n) (cZ l X n) j, x.comp y h = 0) → x = 0
  van : ∀ {X : UnitarySimilitudeShimura.SmallScheme₃} (f : X ⟶ UnitarySimilitudeShimura.Sp Qb) (d : ℕ), UnitarySimilitudeShimura.SP d f → ∀ i, d + d < i → Subsingleton (W.H X i)
  sum : ∀ {X : UnitarySimilitudeShimura.SmallScheme₃} (I : Type) [Fintype I] (V : I → UnitarySimilitudeShimura.SmallScheme₃) (a : ∀ k, V k ⟶ X),
    (∀ k, IsOpenImmersion (a k)) → (∀ x, ∃! k, x ∈ Set.range (a k)) →
    ∀ i n (x : EtaleCohomologyModPower l X i n), (∀ k, EtaleCohomologyModPower.pb (a k) x = 0) → x = 0
  dual : ∀ (k : Fld) [FiniteDimensional ℚ k] (w : HeightOneSpectrum (𝓞 k)) {X : UnitarySimilitudeShimura.SmallScheme₃}
    (f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)) (d i j : ℕ), UnitarySimilitudeShimura.SP d f → i + j = d + d →
    ∃ b : W.H (UnitarySimilitudeShimura.bc f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) i →ₗ[ℚ_[l]] W.H (UnitarySimilitudeShimura.bc f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) j →ₗ[ℚ_[l]] ℚ_[l],
      (∀ x, (∀ y, b x y = 0) → x = 0) ∧ ∀ g ∈ Gal k, ∀ x y,
        eps l g ^ d * algebraMap ℚ_[l] (Ql l)
          (b (W.gal f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) i g x) (W.gal f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) j g y)) = algebraMap _ _ (b x y)
def T.Cris : Prop := ∀ (l : ℕ) [Fact l.Prime] (W : UnitarySimilitudeShimura.Coh l), UnitarySimilitudeShimura.WeilCoh W → EtIn W → W.Cris
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry CharactersWithLocalConditions PadicHodge
namespace PerfectRingCohomology
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def AlT : Type 2 := ∀ {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀)
  {φ₀ : R₀ →+* Qb} (_ : EtaleSheafToFunctor.Emb ι φ₀) (i n : ℕ), EtaleCohomologyModPower p (EtaleSheafToFunctor.GeometricFibre₂ f φ₀) i n →ₗ[ℤ_[p]] ZModPowCohomology ι f i n
variable {p}
structure IsCompatibleComparison (α : AlT p) : Prop where
  red : ∀ {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀)
    {φ₀ : R₀ →+* Qb} (J : EtaleSheafToFunctor.Emb ι φ₀) i n m (h : m ≤ n) x, ZModPowCohomology.r ι f i h (α f J i n x) =
      α f J i m (x.comp (Ext.mk₀ ((EtaleCohomologyTheory.cst ℤ_[p] _).map (EtaleSheafToFunctor.ZModPowModule.r h))) (add_zero i))
  eqv : ∀ {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀)
    {φ₀ : R₀ →+* Qb} (J : EtaleSheafToFunctor.Emb ι φ₀) (g : Fix ι) (σ : Qb →+* Qb), σ.comp φ₀ = φ₀ →
    J.j.comp σ = (EtaleSheafToFunctor.galoisActionAwayP g.1).comp J.j →
    ∀ i n x, α f J i n (EtaleCohomologyModPower.pb (UnitarySimilitudeShimura.galMap f φ₀ σ) x) = ZModPowCohomology.act ι f g i n (α f J i n x)
  mul : ∀ {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀)
    {φ₀ : R₀ →+* Qb} (J : EtaleSheafToFunctor.Emb ι φ₀) i n x (k l : ℕ) (h : i + k = l)
    (z : Ext (cZ p _ n) (cZ p _ n) k), α f J i n x = 0 → α f J l n (x.comp z h) = 0
  fn : ∀ {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁] {ι : R₀ →+* PadicComplexIntegers₃ p} {ι₁ : R₁ →+* PadicComplexIntegers₃ p}
    {X X₁ : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀) (f₁ : X₁ ⟶ UnitarySimilitudeShimura.Sp R₁) {φ₀ : R₀ →+* Qb} {φ₁ : R₁ →+* Qb}
    (J : EtaleSheafToFunctor.Emb ι φ₀) (J₁ : EtaleSheafToFunctor.Emb ι₁ φ₁) (ψ : R₀ →+* R₁) (a : X₁ ⟶ X)
    (a' : EtaleSheafToFunctor.GeometricFibre₂ f₁ φ₁ ⟶ EtaleSheafToFunctor.GeometricFibre₂ f φ₀), ι₁.comp ψ = ι → J₁.j = J.j → a ≫ f = f₁ ≫ UnitarySimilitudeShimura.spectrumMap₂ ψ →
    a' ≫ pullback.fst _ _ = pullback.fst _ _ ≫ a → a' ≫ pullback.snd _ _ = pullback.snd _ _ →
    ∀ i n x, α f J i n x = 0 → α f₁ J₁ i n (EtaleCohomologyModPower.pb a' x) = 0
def TopClassCompatible (α : AlT p) : Prop := ∀ {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}}
  (f : X ⟶ UnitarySimilitudeShimura.Sp R₀) {φ₀ : R₀ →+* Qb} (J : EtaleSheafToFunctor.Emb ι φ₀) (d : ℕ), Base ι → UnitarySimilitudeShimura.SP d f → IsIntegral X →
  ∃ c : ℕ, ∀ n, ∃ η, ∀ k : ℕ, (p : ℤ_[p]) ^ k • α f J (d + d) n η = 0 → n ≤ k + c
variable (p) in
def T.ExistsCompatibleComparison : Prop := ∃ α : AlT p, IsCompatibleComparison α ∧ TopClassCompatible α
end
end PerfectRingCohomology
end
