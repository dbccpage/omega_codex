import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs02
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.HasseInvariant
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.UniformisedVarieties
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Statements
import Mathlib.RingTheory.Etale.Descent
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct nonZeroDivisors
noncomputable section
namespace MiddleDegreeVanishing.SG.SmoothnessSpreadAlgebra

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem rankMatch {K B Cx Cy : Type} [CommRing K] [CommRing B] [Algebra K B] [CommRing Cx] [CommRing Cy]
    [Algebra B Cx] [Algebra B Cy] [Algebra K Cx] [Algebra K Cy] [IsScalarTower K B Cx] [IsScalarTower K B Cy]
    (x y : B) [IsLocalization.Away x Cx] [IsLocalization.Away y Cy] (m n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension m K Cx] [Algebra.IsStandardSmoothOfRelativeDimension n K Cy]
    (hxy : ¬ IsNilpotent (x * y)) : m = n := by
  let F := Localization.Away (algebraMap B Cx y)
  let G := Localization.Away (algebraMap B Cy x)
  have hF : IsLocalization.Away (x * y) F := IsLocalization.Away.mul' Cx F x y
  have hG : IsLocalization.Away (x * y) G := by
    rw [mul_comm]; exact IsLocalization.Away.mul' Cy G y x
  have : Nontrivial G := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    obtain ⟨⟨_, k, rfl⟩, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (x * y)) G).1
      (Subsingleton.elim (algebraMap B G 1) (algebraMap B G 0))
    exact hxy ⟨k, by simpa using hc⟩
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 Cx F :=
    .localization_away (algebraMap B Cx y)
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 Cy G :=
    .localization_away (algebraMap B Cy x)
  have h1 : Algebra.IsStandardSmoothOfRelativeDimension (0 + m) K F := .trans _ _ K Cx F
  have h2 : Algebra.IsStandardSmoothOfRelativeDimension (0 + n) K G := .trans _ _ K Cy G
  let e : F ≃ₐ[B] G := IsLocalization.algEquiv (Submonoid.powers (x * y)) F G
  have h3 : Algebra.IsStandardSmoothOfRelativeDimension (0 + m) K G := .of_algEquiv _ (e.restrictScalars K)
  have a1 := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := K) (S := G) (0 + m)
  have a2 := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := K) (S := G) (0 + n)
  have := a1.symm.trans a2
  simpa using this

theorem existsAway {R K A : Type} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K] [CommRing A]
    [Algebra R A] [Algebra.FinitePresentation R A] (n : ℕ) (p : Ideal (K ⊗[R] A)) [p.IsPrime]
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) (algebraMap K (K ⊗[R] A))) :
    ∃ a : A, (1 : K) ⊗ₜ[R] a ∉ p ∧ Algebra.IsStandardSmoothOfRelativeDimension n R (Localization.Away a) := by
  obtain ⟨s, hs, hP⟩ := h
  obtain ⟨t, hts, htp⟩ : ∃ t ∈ s, t ∉ p := by
    by_contra hc
    push Not at hc
    exact (inferInstance : p.IsPrime).ne_top (top_le_iff.1 (hs ▸ Ideal.span_le.2 hc))
  let C := Localization.Away t
  have hC : Algebra.IsStandardSmoothOfRelativeDimension n K C := by
    have := hP t hts
    rwa [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap] at this
  have : Algebra.IsStandardSmooth K C := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  have h1 : Algebra.IsSmoothAt K p := by
    have hu := Algebra.smoothLocus_comap_of_isLocalization (R := K) (A := K ⊗[R] A) (Af := C) t
    rw [Algebra.smoothLocus_eq_univ (R := K) (A := C)] at hu
    have hr := PrimeSpectrum.localization_away_comap_range C t
    obtain ⟨Q, hQ⟩ : (⟨p, inferInstance⟩ : PrimeSpectrum (K ⊗[R] A)) ∈
        Set.range (PrimeSpectrum.comap (algebraMap (K ⊗[R] A) C)) := by
      rw [hr]; exact htp
    have := hu.ge (Set.mem_univ Q)
    rw [Set.mem_preimage, hQ] at this
    exact this
  have : Algebra.FormallySmooth R K := .of_isLocalization R⁰
  have h2 : Algebra.FormallySmooth R (Localization.AtPrime p) := .comp R K _
  let q : Ideal A := p.comap (algebraMap A (K ⊗[R] A))
  have hq : IsLocalization.AtPrime (Localization.AtPrime p) q :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (Algebra.algebraMapSubmonoid A R⁰) _ p
  let e : Localization.AtPrime q ≃ₐ[A] Localization.AtPrime p := IsLocalization.algEquiv q.primeCompl _ _
  have h3 : Algebra.IsSmoothAt R q := .of_equiv (e.symm.restrictScalars R)
  obtain ⟨a, ha, hD⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth R q
  refine ⟨a, ha, ?_⟩
  let D := Localization.Away a
  obtain ⟨_, _, _, _, ⟨P⟩⟩ := hD
  have hm : Algebra.IsStandardSmoothOfRelativeDimension P.dimension R D := ⟨_, _, _, ‹_›, ⟨P, rfl⟩⟩
  let a' : K ⊗[R] A := (1 : K) ⊗ₜ[R] a
  let E := Localization.Away a'
  have hE : Algebra.IsStandardSmoothOfRelativeDimension P.dimension K E :=
    .of_algEquiv _ (IsLocalization.Away.tensorProductEquivTMulRight R K a D)
  have hn : n = P.dimension := rankMatch (K := K) (Cx := C) (Cy := E) t a' _ _ fun hc ↦
    (Ideal.IsPrime.mul_notMem inferInstance htp ha) (Ideal.IsPrime.mem_of_pow_mem inferInstance _
      (hc.choose_spec ▸ p.zero_mem))
  rw [hn]; exact hm

end MiddleDegreeVanishing.SG.SmoothnessSpreadAlgebra
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
open scoped TensorProduct
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
structure HodgeBundleLieFrames₂ {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) (ω : Coc S.X) : Type 1 where
  str : ∀ a, R →+* Γ(S.X, ω.U a)
  u : ∀ a, NaiveModuliObject₃ i Γ(S.X, ω.U a)
  hu : ∀ a, (ω.aff a).fromSpec ≫ S.c = S.pt (str a) (u a)
  d : ∀ a, (u a).X.Lie
  f : ∀ a, Module.Basis (Fin D.g) Γ(S.X, ω.U a) (d a).V
  chg : ∀ a a' (T : Type) [CommRing T] (φ : Γ(S.X, ω.U a) →+* T) (φ' : Γ(S.X, ω.U a') →+* T) (v : NaiveModuliObject₃ i T)
    (e : v.X.Lie) (g : v.X.A ⟶ (u a).X.A) (g' : v.X.A ⟶ (u a').X.A) (b b' : Fin D.g → e.V)
    (h : ⊤ ≤ (spm φ ≫ (ω.aff a).fromSpec) ⁻¹ᵁ (ω.U a ⊓ ω.U a')),
    (u a).IsNaiveObjectBaseChange₃ φ v g → (u a').IsNaiveObjectBaseChange₃ φ' v g' → spm φ ≫ (ω.aff a).fromSpec = spm φ' ≫ (ω.aff a').fromSpec →
    IsTangentBaseChange φ (d a) e g (f a) b → IsTangentBaseChange φ' (d a') e g' (f a') b' →
    ∃ m : Matrix (Fin D.g) (Fin D.g) T, (∀ j, b j = ∑ l, m j l • b' l) ∧
      m.det = evalAt _ _ h (ω.c a a' : Γ(S.X, ω.U a ⊓ ω.U a'))
def HodgeLineBundleExists : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (R : Type) [CommRing R]
  [IsDedekindDomain R] (s₀ : 𝓞 k →+* R) (S : Sh i s₀), Function.Injective s₀ → i.Ok s₀ →
  ∃ ω : Coc S.X, Nonempty (HodgeBundleLieFrames₂ S ω)
def HasseL : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (R : Type) [CommRing R]
  [IsDedekindDomain R] (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (ω : Coc S.X) (_ : HodgeBundleLieFrames₂ S ω) (ℓ : ℕ) (κ : Type) [Field κ]
  [IsAlgClosed κ] (ρ : R →+* κ) (Z : SmallScheme₄) (h : Z ⟶ Sp κ) (b : Z ⟶ S.X),
  Function.Injective s₀ → i.Ok s₀ → ℓ.Prime → (ℓ : κ) = 0 → IsPullback b h S.f (spm ρ) →
  ∃ s : ∀ a, Γ(Z, b ⁻¹ᵁ ω.U a), ω.Sec b (ℓ - 1) s ∧
    ∀ (z : Sp κ ⟶ Z) (v : NaiveModuliObject₃ i κ), z ≫ h = 𝟙 _ → z ≫ b ≫ S.c = S.pt ρ v →
      (⊤ ≤ z ⁻¹ᵁ ω.nz b s ↔ Nat.card {x : v.X.P κ // ℓ • x = 0} = ℓ ^ D.g)
def SmoothDescendsField : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (n : ℕ) (X XL : SmallScheme₄) (f : X ⟶ Sp K)
  (fL : XL ⟶ Sp L) (j : XL ⟶ X), IsPullback j fL f (spm (algebraMap K L)) → LocallyOfFiniteType f →
  SmoothOfRelativeDimension n fL → SmoothOfRelativeDimension n f
def SmoothSpreadsGenericFibre : Prop := ∀ (R K : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] (n : ℕ) (X XK : SmallScheme₄) (f : X ⟶ Sp R) [LocallyOfFiniteType f] [QuasiCompact f] (fK : XK ⟶ Sp K)
  (j : XK ⟶ X), IsPullback j fK f (spm (algebraMap R K)) → SmoothOfRelativeDimension n fK →
  ∃ r : R, r ≠ 0 ∧ ∀ (R' : Type) [CommRing R'] [Algebra R R'] (X' : SmallScheme₄) (f' : X' ⟶ Sp R') (j' : X' ⟶ X),
    IsUnit (algebraMap R R' r) → IsPullback j' f' f (spm (algebraMap R R')) → SmoothOfRelativeDimension n f'
def SmoothModelData (dimX p : ℕ) (D : Dat k) (i : Lev D) (sQ : 𝓞 k →+* (AlgebraicClosure ℚ)) (σ : AlgebraicClosure ℚ →+* ℂ) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsDedekindDomain R) (ψ : R →+* (AlgebraicClosure ℚ)) (s₀ : 𝓞 k →+* R) (S : Sh i s₀),
    Function.Injective ψ ∧ ψ.comp s₀ = sQ ∧ Algebra.FiniteType ℤ R ∧ i.Ok s₀ ∧ SmoothOfRelativeDimension dimX S.f ∧
    (∃ (SC : Sh i ((σ.comp ψ).comp s₀)) (jM : SC.M ⟶ S.M) (j : SC.X ⟶ S.X), IsPullback j SC.f S.f (spm (σ.comp ψ)) ∧
      j ≫ S.c = SC.c ≫ jM ∧ ∀ (T : Type) [CommRing T] (s : ℂ →+* T) (u : NaiveModuliObject₃ i T),
        SC.pt s u ≫ jM = S.pt (s.comp (σ.comp ψ)) u) ∧
    ∃ r : R, r ≠ 0 ∧ ∀ (ℓ : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (ρ : R →+* κ),
      ℓ.Prime → (ℓ : κ) = 0 → ρ r ≠ 0 → ∀ (Z : SmallScheme₄) (h : Z ⟶ Sp κ) (a : Z ⟶ S.X), IsPullback a h S.f (spm ρ) →
        ∃ U₀ : Z.Opens, (∀ (z : Sp κ ⟶ Z) (v : NaiveModuliObject₃ i κ), z ≫ h = 𝟙 _ → z ≫ a ≫ S.c = S.pt ρ v →
          (⊤ ≤ z ⁻¹ᵁ U₀ ↔ Nat.card {x : v.X.P κ // ℓ • x = 0} = ℓ ^ D.g)) ∧ UniformisedCompactification.IsFibreCompactification p dimX h U₀
def GoodIso : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i j : Lev D) (O : Type) [CommRing O]
  [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [HenselianLocalRing O] (K : Type) [Field K] [Algebra O K] [IsFractionRing O K]
  (u : NaiveModuliObject₃ i O) (uK : NaiveModuliObject₃ i K) (gu : uK.X.A ⟶ u.X.A) (v : NaiveModuliObject₃ j K) (φ : Hom uK.X v.X) (ψ : Hom v.X uK.X) (m : ℕ),
  u.IsNaiveObjectBaseChange₃ (algebraMap O K) uK gu → 0 < m → Hom.comp ψ φ = m • Hom.id _ → IsUnit (j.n : O) → IsUnit (j.t : O) →
  KEq v.X v.u.pol j.t →
  ∃ (O' K' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : Field K')
    (_ : Algebra O' K') (_ : IsFractionRing O' K') (φO : O →+* O') (_ : IsLocalHom φO) (χ : K →+* K')
    (v' : NaiveModuliObject₃ j O') (vK : NaiveModuliObject₃ j K') (g₁ : vK.X.A ⟶ v.X.A) (g₂ : vK.X.A ⟶ v'.X.A),
    χ.comp (algebraMap O K) = (algebraMap O' K').comp φO ∧ v.IsNaiveObjectBaseChange₃ χ vK g₁ ∧ v'.IsNaiveObjectBaseChange₃ (algebraMap O' K') vK g₂
def HeckeR : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (R : Type)
  [CommRing R] [IsDomain R] [IsNoetherianRing R] [CharZero R] (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (S' : Sh i' s₀),
  Function.Injective s₀ → i.Ok s₀ → i'.Ok s₀ → (∀ a ∈ i'.K, δ⁻¹ * a * δ ∈ i.K) →
  (IsDedekindDomain R ∨ ∀ x : R, x ≠ 0 → IsUnit x) → IsUnit (i.m : R) → IsUnit (i'.m : R) → Smooth S.f → Smooth S'.f →
  (∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) →
  ∃ a : S'.X ⟶ S.X, a ≫ S.f = S'.f ∧ IsFinite a ∧ Etale a ∧
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : R →+* Ω) (p p' : InfiniteLevelPoint₃ D (s.comp s₀))
      (u : NaiveModuliObject₃ i' Ω) (u' : NaiveModuliObject₃ i Ω) (x : Sp Ω ⟶ S'.X), Function.Injective s → Rel δ p p' → IsImageAtLevel₃ i' p u → IsImageAtLevel₃ i p' u' →
      x ≫ S'.c = S'.pt s u → x ≫ a ≫ S.c = S.pt s u') ∧
    ∀ (T : Type) [CommRing T] (x : Sp T ⟶ S'.X) (s : R →+* T) (u : NaiveModuliObject₃ i' T) (u' : NaiveModuliObject₃ i T)
      (U : S'.X.Opens), IsAffineOpen U → ⊤ ≤ x ⁻¹ᵁ U → x ≫ S'.c = S'.pt s u → x ≫ a ≫ S.c = S.pt s u' →
      ∃ (m : ℕ) (φ : Hom u.X u'.X) (ψ : Hom u'.X u.X), 0 < m ∧ IsOrderLinearHom u.ι u'.ι φ ∧ Hom.comp ψ φ = m • Hom.id _
def HeckeComp : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (R : Type) [Field R] [CharZero R]
  (s₀ : 𝓞 k →+* R) (i₁ i₂ i₃ : Lev D) (S₁ : Sh i₁ s₀) (S₂ : Sh i₂ s₀) (S₃ : Sh i₃ s₀) (δ δ' : D.G)
  (a : S₁.X ⟶ S₂.X) (b : S₂.X ⟶ S₃.X) (c : S₁.X ⟶ S₃.X), Function.Injective s₀ → IsReduced S₁.X →
  IsHeckeMap₃ S₁ S₂ δ a → IsHeckeMap₃ S₂ S₃ δ' b → IsHeckeMap₃ S₁ S₃ (δ * δ') c → a ≫ b = c
def IsHasseMatrix₃ {T : Type} [CommRing T] {g : ℕ} (ℓ : ℕ) (X : AbS T g) (e : X.Lie) (b : Module.Basis (Fin g) T e.V)
    (M : Matrix (Fin g) (Fin g) T) : Prop :=
  ∃ (σ : T →+* T) (X' : AbS T g) (gA : X'.A ⟶ X.A) (F : Hom X X') (V : Hom X' X) (e' : X'.Lie) (b' : Fin g → e'.V)
    (DV : e'.V →ₗ[T] e.V), (∀ y, σ y = y ^ ℓ) ∧ IsBC σ X X' gA ∧ IsFrob gA ℓ F ∧ Hom.comp V F = ℓ • Hom.id X ∧
    IsTangentBaseChange σ e e' gA b b' ∧ Lie.IsDifferentialOf e' e V DV ∧ ∀ j, DV (b' j) = ∑ l, M l j • b l
def HasseIsog : Prop := ∀ (T : Type) [CommRing T] (g ℓ : ℕ), ℓ.Prime → (ℓ : T) = 0 →
  (∀ (X : AbS T g) (e : X.Lie) (b : Module.Basis (Fin g) T e.V), ∃ M, IsHasseMatrix₃ ℓ X e b M) ∧
  ∀ (X Y : AbS T g) (e : X.Lie) (e' : Y.Lie) (b : Module.Basis (Fin g) T e.V) (b' : Module.Basis (Fin g) T e'.V)
    (M M' N : Matrix (Fin g) (Fin g) T) (φ : Hom X Y) (ψ : Hom Y X) (m : ℕ) (Dφ : e.V →ₗ[T] e'.V),
    IsHasseMatrix₃ ℓ X e b M → IsHasseMatrix₃ ℓ Y e' b' M' → Hom.comp ψ φ = m • Hom.id X → ¬ ℓ ∣ m → Lie.IsDifferentialOf e e' φ Dφ →
    (∀ j, Dφ (b j) = ∑ l, N l j • b' l) → M.det = N.det ^ (ℓ - 1) * M'.det
def HasseOrd : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (g ℓ : ℕ) (X : AbS κ g) (e : X.Lie)
  (b : Module.Basis (Fin g) κ e.V) (M : Matrix (Fin g) (Fin g) κ), ℓ.Prime → (ℓ : κ) = 0 → IsHasseMatrix₃ ℓ X e b M →
  (M.det ≠ 0 ↔ Nat.card {x : X.P κ // ℓ • x = 0} = ℓ ^ g)
def HasseVal : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (R : Type) [CommRing R]
  [IsDedekindDomain R] (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (ω : Coc S.X) (o : HodgeBundleLieFrames₂ S ω) (ℓ : ℕ) (κ : Type) [Field κ]
  [IsAlgClosed κ] (ρ : R →+* κ) (Z : SmallScheme₄) (h : Z ⟶ Sp κ) (b : Z ⟶ S.X),
  Function.Injective s₀ → i.Ok s₀ → ℓ.Prime → (ℓ : κ) = 0 → IsPullback b h S.f (spm ρ) →
  ∃ s : ∀ a, Γ(Z, b ⁻¹ᵁ ω.U a), ω.Sec b (ℓ - 1) s ∧
    ∀ (T : Type) [CommRing T] (z : Sp T ⟶ Z) (a : ω.I) (ha : ⊤ ≤ z ⁻¹ᵁ (b ⁻¹ᵁ ω.U a)) (φ : Γ(S.X, ω.U a) →+* T)
      (v : NaiveModuliObject₃ i T) (e : v.X.Lie) (gv : v.X.A ⟶ (o.u a).X.A) (bs : Module.Basis (Fin D.g) T e.V)
      (M : Matrix (Fin D.g) (Fin D.g) T), z ≫ b = spm φ ≫ (ω.aff a).fromSpec → (o.u a).IsNaiveObjectBaseChange₃ φ v gv →
      IsTangentBaseChange φ (o.d a) e gv (o.f a) bs → IsHasseMatrix₃ ℓ v.X e bs M → evalAt _ _ ha (s a) = M.det
def HeckePointDescription {i i' : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) (S' : Sh i' s₀) (δ : D.G)
    (a : S'.X ⟶ S.X) : Prop := a ≫ S.f = S'.f ∧
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : R →+* Ω) (p p' : InfiniteLevelPoint₃ D (s.comp s₀))
    (u : NaiveModuliObject₃ i' Ω) (u' : NaiveModuliObject₃ i Ω) (x : Sp Ω ⟶ S'.X), Function.Injective s → Rel δ p p' → IsImageAtLevel₃ i' p u → IsImageAtLevel₃ i p' u' →
    x ≫ S'.c = S'.pt s u → x ≫ a ≫ S.c = S.pt s u'
def EtForR : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (M : ℕ) (hM : 0 < M) (R : Type)
  [CommRing R] [IsDedekindDomain R] [CharZero R] (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (S' : Sh (i.full M hM) s₀),
  Function.Injective s₀ → i.Ok s₀ → IsUnit (i.m : R) → IsUnit (M : R) → Smooth S.f →
  ∃ a : S'.X ⟶ S.X, IsFinite a ∧ Etale a ∧ Surjective a ∧ HeckePointDescription S S' 1 a
def GalAct : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (R : Type) [CommRing R]
  [IsDedekindDomain R] [CharZero R] (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (S' : Sh i' s₀) (p : S'.X ⟶ S.X),
  Function.Injective s₀ → i.Ok s₀ → i'.Ok s₀ → IsUnit (i.m : R) → IsUnit (i'.m : R) → Smooth S.f → Smooth S'.f → i'.K ≤ i.K →
  (∀ a ∈ i.K, ∀ b ∈ i'.K, a * b * a⁻¹ ∈ i'.K) → HeckePointDescription S S' 1 p → ∃ (Δ : Type) (_ : Group Δ) (π : i.K →* Δ) (σ : Δ → (S'.X ⟶ S'.X)),
    Function.Surjective π ∧ (∀ a, π a = 1 ↔ a.1 ∈ i'.K) ∧ UniformisedCompactification.IsGal p σ ∧ ∀ a : i.K, HeckePointDescription S' S' (a.1⁻¹) (σ (π a))
def ThetaDet {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} {S : Sh i s₀} {ω : Coc S.X} (o : HodgeBundleLieFrames₂ S ω)
    {Y : SmallScheme₄} (p₁ p₂ : Y ⟶ S.X) (θ : ∀ a a', Γ(Y, p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')ˣ) : Prop :=
  ∀ (T : Type) [CommRing T] (y : Sp T ⟶ Y) (a a' : ω.I) (h : ⊤ ≤ y ⁻¹ᵁ (p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a'))
    (φ₁ : Γ(S.X, ω.U a) →+* T) (φ₂ : Γ(S.X, ω.U a') →+* T) (v₁ v₂ : NaiveModuliObject₃ i T) (e₁ : v₁.X.Lie) (e₂ : v₂.X.Lie)
    (g₁ : v₁.X.A ⟶ (o.u a).X.A) (g₂ : v₂.X.A ⟶ (o.u a').X.A) (b₁ : Module.Basis (Fin D.g) T e₁.V)
    (b₂ : Module.Basis (Fin D.g) T e₂.V),
    y ≫ p₁ = spm φ₁ ≫ (ω.aff a).fromSpec → y ≫ p₂ = spm φ₂ ≫ (ω.aff a').fromSpec →
    (o.u a).IsNaiveObjectBaseChange₃ φ₁ v₁ g₁ → (o.u a').IsNaiveObjectBaseChange₃ φ₂ v₂ g₂ → IsTangentBaseChange φ₁ (o.d a) e₁ g₁ (o.f a) b₁ → IsTangentBaseChange φ₂ (o.d a') e₂ g₂ (o.f a') b₂ →
    ∃ (φ : Hom v₁.X v₂.X) (Dφ : e₁.V →ₗ[T] e₂.V) (N : Matrix (Fin D.g) (Fin D.g) T), IsOrderLinearHom v₁.ι v₂.ι φ ∧
      Lie.IsDifferentialOf e₁ e₂ φ Dφ ∧ (∀ j, Dφ (b₁ j) = ∑ l, N l j • b₂ l) ∧ evalAt _ _ h (θ a a' : Γ(Y, _)) = N.det
def IsLevelImageBy {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} (i : Lev D) (p : InfiniteLevelPoint₃ D s) (u : NaiveModuliObject₃ i Ω) (θ : Hom p.X u.X) : Prop :=
  IsIso (Hom.m θ) ∧ IsOrderLinearHom p.i u.ι θ ∧ LocallyIsomorphicOnBase p.X (pb (Hom.m θ) u.u.pol) (tp p.L i.t) ∧
    (∀ j, (p.μ.η ((i.n : ℚ)⁻¹ • D.e j)).1 ≫ Hom.m θ = spm (algebraMap Ω Ω) ≫ (u.u.P j).1) ∧
    ∀ r, (p.μ.η (i.x r)).1 ≫ Hom.m θ = spm (algebraMap Ω Ω) ≫ (u.Q r).1
def ThetaRel {i i' : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} {S : Sh i s₀} (S' : Sh i' s₀) {ω : Coc S.X}
    (o : HodgeBundleLieFrames₂ S ω) {Y : SmallScheme₄} (e : Y ≅ S'.X) (p₁ p₂ : Y ⟶ S.X) (θ : ∀ a a', Γ(Y, p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')ˣ)
    (δ : D.G) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (y : Sp Ω ⟶ Y) (a a' : ω.I)
    (h : ⊤ ≤ y ⁻¹ᵁ (p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')) (φ₁ : Γ(S.X, ω.U a) →+* Ω) (φ₂ : Γ(S.X, ω.U a') →+* Ω)
    (v₁ v₂ : NaiveModuliObject₃ i Ω) (e₁ : v₁.X.Lie) (e₂ : v₂.X.Lie) (g₁ : v₁.X.A ⟶ (o.u a).X.A) (g₂ : v₂.X.A ⟶ (o.u a').X.A)
    (b₁ : Module.Basis (Fin D.g) Ω e₁.V) (b₂ : Module.Basis (Fin D.g) Ω e₂.V) (s : R →+* Ω) (p p' : InfiniteLevelPoint₃ D (s.comp s₀))
    (u' : NaiveModuliObject₃ i' Ω) (t₁ : Hom p.X v₁.X) (t₂ : Hom p'.X v₂.X),
    y ≫ p₁ = spm φ₁ ≫ (ω.aff a).fromSpec → y ≫ p₂ = spm φ₂ ≫ (ω.aff a').fromSpec →
    (o.u a).IsNaiveObjectBaseChange₃ φ₁ v₁ g₁ → (o.u a').IsNaiveObjectBaseChange₃ φ₂ v₂ g₂ → IsTangentBaseChange φ₁ (o.d a) e₁ g₁ (o.f a) b₁ → IsTangentBaseChange φ₂ (o.d a') e₂ g₂ (o.f a') b₂ →
    y ≫ p₁ ≫ S.f = spm s → Function.Injective s → IsImageAtLevel₃ i' p u' → y ≫ e.hom ≫ S'.c = S'.pt s u' → Rel δ p p' →
    IsLevelImageBy i p v₁ t₁ → IsLevelImageBy i p' v₂ t₂ →
    ∃ (φ : Hom v₁.X v₂.X) (Dφ : e₁.V →ₗ[Ω] e₂.V) (N : Matrix (Fin D.g) (Fin D.g) Ω),
      (∀ x, Hom.app φ _ (Hom.app t₁ _ (p.μ.η (δ • x))) = Hom.app t₂ _ (p'.μ.η (m • x))) ∧
      Lie.IsDifferentialOf e₁ e₂ φ Dφ ∧ (∀ j, Dφ (b₁ j) = ∑ l, N l j • b₂ l) ∧ evalAt _ _ h (θ a a' : Γ(Y, _)) = N.det
def CorEx : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' i'' : Lev D) (δ : D.G) (R : Type)
  [CommRing R] [IsDedekindDomain R] [CharZero R] (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (S' : Sh i' s₀) (S'' : Sh i'' s₀)
  (ω : Coc S.X) (o : HodgeBundleLieFrames₂ S ω) (l : ℕ), Function.Injective s₀ → i.Ok s₀ → i'.Ok s₀ → i''.Ok s₀ →
  IsUnit (i.m : R) → IsUnit (i'.m : R) → IsUnit (i''.m : R) →
  i'.K ≤ i.K → i''.K ≤ i'.K → (∀ a ∈ i.K, ∀ b ∈ i'.K, a * b * a⁻¹ ∈ i'.K) → (∀ a ∈ i.K, ∀ b ∈ i''.K, a * b * a⁻¹ ∈ i''.K) →
  (∀ a ∈ i'.K, δ⁻¹ * a * δ ∈ i.K) → (∀ a ∈ i''.K, δ * a * δ⁻¹ ∈ i'.K) →
  (∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) →
  Smooth S.f → Smooth S'.f → Smooth S''.f →
  (∀ (Δ : Type) [Group Δ] [Finite Δ] (π : i.K →* Δ), Function.Surjective π → (∀ a, π a = 1 ↔ a.1 ∈ i''.K) →
    ¬ l ∣ Nat.card Δ) →
  ∃ (c : UniformisedCompactification.Cor l S.f ω) (e : c.Y ≅ S'.X) (π : i.K →* c.Δ), HeckePointDescription S S' 1 (e.inv ≫ c.p₁) ∧ HeckePointDescription S S' δ (e.inv ≫ c.p₂) ∧
    Function.Surjective π ∧ (∀ a, π a = 1 ↔ a.1 ∈ i'.K) ∧ (∀ a : i.K, HeckePointDescription S' S' (a.1⁻¹) (e.inv ≫ c.σ (π a) ≫ e.hom)) ∧
    (∀ a : i.K, δ⁻¹ * a.1 * δ ∈ i.K → π a ∈ c.Δ') ∧ ThetaDet o c.p₁ c.p₂ c.θ ∧ ThetaRel S' o e c.p₁ c.p₂ c.θ δ ∧
    ∀ (ℓ : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (ρ : R →+* κ) (Z : SmallScheme₄) (h : Z ⟶ Sp κ) (b : Z ⟶ S.X)
      (s : ∀ a, Γ(Z, b ⁻¹ᵁ ω.U a)), ℓ.Prime → (ℓ : κ) = 0 → ¬ ℓ ∣ l → IsPullback b h S.f (spm ρ) →
      ω.Sec b (ℓ - 1) s → (∀ (T : Type) [CommRing T] (z : Sp T ⟶ Z) (a : ω.I) (ha : ⊤ ≤ z ⁻¹ᵁ (b ⁻¹ᵁ ω.U a))
        (φ : Γ(S.X, ω.U a) →+* T) (v : NaiveModuliObject₃ i T) (e : v.X.Lie) (gv : v.X.A ⟶ (o.u a).X.A)
        (bs : Module.Basis (Fin D.g) T e.V) (M : Matrix (Fin D.g) (Fin D.g) T), z ≫ b = spm φ ≫ (ω.aff a).fromSpec →
        (o.u a).IsNaiveObjectBaseChange₃ φ v gv → IsTangentBaseChange φ (o.d a) e gv (o.f a) bs → IsHasseMatrix₃ ℓ v.X e bs M → evalAt _ _ ha (s a) = M.det) →
      c.Compat h b (ℓ - 1) s
end MiddleDegreeVanishing.SG
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
def HeckeFullWithoutProperTarget : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i j : Lev D) (δ : D.G),
  ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ∀ (K : Type) [Field K] [CharZero K] (s₀ : 𝓞 k →+* K)
    (S : Sh (i.full M hM) s₀) (S' : Sh j s₀), Function.Injective s₀ → ∃ a, IsHeckeMap₃ S S' δ a
def GoodIsoAny : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i j : Lev D) (O : Type) [CommRing O]
  [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (K : Type) [Field K] [Algebra O K] [IsFractionRing O K]
  (u : NaiveModuliObject₃ i O) (uK : NaiveModuliObject₃ i K) (gu : uK.X.A ⟶ u.X.A) (v : NaiveModuliObject₃ j K) (φ : Hom uK.X v.X) (ψ : Hom v.X uK.X) (m : ℕ),
  u.IsNaiveObjectBaseChange₃ (algebraMap O K) uK gu → 0 < m → Hom.comp ψ φ = m • Hom.id _ → IsUnit (j.n : O) → IsUnit (j.t : O) →
  KEq v.X v.u.pol j.t →
  ∃ (O' K' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : Field K')
    (_ : Algebra O' K') (_ : IsFractionRing O' K') (φO : O →+* O') (_ : IsLocalHom φO) (χ : K →+* K')
    (v' : NaiveModuliObject₃ j O') (vK : NaiveModuliObject₃ j K') (g₁ : vK.X.A ⟶ v.X.A) (g₂ : vK.X.A ⟶ v'.X.A),
    χ.comp (algebraMap O K) = (algebraMap O' K').comp φO ∧ v.IsNaiveObjectBaseChange₃ χ vK g₁ ∧ v'.IsNaiveObjectBaseChange₃ (algebraMap O' K') vK g₂
def IsogCl {i i' : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) (S' : Sh i' s₀) (δ : D.G)
    (a : S'.X ⟶ S.X) : Prop :=
  ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m ∣ n ∧ IsUnit (n : R) ∧ ∀ (T : Type) [CommRing T] (x : Sp T ⟶ S'.X) (s : R →+* T) (u : NaiveModuliObject₃ i' T) (u' : NaiveModuliObject₃ i T)
    (U : S'.X.Opens), IsAffineOpen U → ⊤ ≤ x ⁻¹ᵁ U → x ≫ S'.c = S'.pt s u → x ≫ a ≫ S.c = S.pt s u' →
    ∃ (φ : Hom u.X u'.X) (ψ : Hom u'.X u.X), IsOrderLinearHom u.ι u'.ι φ ∧ IsOrderLinearHom u'.ι u.ι ψ ∧ Hom.comp ψ φ = n • Hom.id _ ∧
      Hom.comp φ ψ = n • Hom.id _ ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (σ : T →+* Ω) (v : NaiveModuliObject₃ i' Ω) (v' : NaiveModuliObject₃ i Ω)
        (g : v.X.A ⟶ u.X.A) (g' : v'.X.A ⟶ u'.X.A) (φΩ : Hom v.X v'.X) (p p' : InfiniteLevelPoint₃ D ((σ.comp s).comp s₀))
        (θ : Hom p.X v.X) (θ' : Hom p'.X v'.X), Function.Injective (σ.comp s) → u.IsNaiveObjectBaseChange₃ σ v g → u'.IsNaiveObjectBaseChange₃ σ v' g' →
        Hom.m φΩ ≫ g' = g ≫ Hom.m φ →
        Rel δ p p' → IsLevelImageBy i' p v θ → IsLevelImageBy i p' v' θ' →
        ∀ y, Hom.app φΩ _ (Hom.app θ _ (p.μ.η (δ • y))) = Hom.app θ' _ (p'.μ.η (m • y))
def IsogPts : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (K : Type)
  [Field K] [CharZero K] (s₀ : 𝓞 k →+* K) (S : Sh i s₀) (S' : Sh i' s₀) (a : S'.X ⟶ S.X),
  Function.Injective s₀ → (∀ a ∈ i'.K, δ⁻¹ * a * δ ∈ i.K) →
  (∃ M : ℕ, 0 < M ∧ IsUnit (M : K) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) → IsHeckeMap₃ S' S δ a →
  IsogCl S S' δ a
end MiddleDegreeVanishing.SG
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
def ThetaCocycleLeft {X Y : SmallScheme₄} (ω : Coc X) (p₁ p₂ : Y ⟶ X) (θ : ∀ a a', Γ(Y, p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')ˣ) : Prop :=
  ∀ a a₁ a', UniformisedCompactification.restrictSection₂ (inf_le_inf_right _ (p₁.preimage_mono inf_le_left) :
      p₁ ⁻¹ᵁ (ω.U a ⊓ ω.U a₁) ⊓ p₂ ⁻¹ᵁ ω.U a' ≤ _) (θ a a' : Γ(Y, _)) =
    UniformisedCompactification.restrictSection₂ inf_le_left (p₁.app _ (ω.c a a₁ : Γ(X, ω.U a ⊓ ω.U a₁))) *
      UniformisedCompactification.restrictSection₂ (inf_le_inf_right _ (p₁.preimage_mono inf_le_right)) (θ a₁ a' : Γ(Y, _))
def ThetaCocycleRight {X Y : SmallScheme₄} (ω : Coc X) (p₁ p₂ : Y ⟶ X) (θ : ∀ a a', Γ(Y, p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')ˣ) : Prop :=
  ∀ a a' a₂, UniformisedCompactification.restrictSection₂ (inf_le_inf_left _ (p₂.preimage_mono inf_le_right) :
      p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ (ω.U a' ⊓ ω.U a₂) ≤ _) (θ a a₂ : Γ(Y, _)) =
    UniformisedCompactification.restrictSection₂ (inf_le_inf_left _ (p₂.preimage_mono inf_le_left)) (θ a a' : Γ(Y, _)) *
      UniformisedCompactification.restrictSection₂ inf_le_right (p₂.app _ (ω.c a' a₂ : Γ(X, ω.U a' ⊓ ω.U a₂)))
def ThetaDetU {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} {S : Sh i s₀} {ω : Coc S.X} (o : HodgeBundleLieFrames₂ S ω)
    {Y : SmallScheme₄} (p₁ p₂ : Y ⟶ S.X) (θ : ∀ a a', Γ(Y, p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')ˣ) : Prop :=
  ∀ (T : Type) [CommRing T] (y : Sp T ⟶ Y) (a a' : ω.I) (h : ⊤ ≤ y ⁻¹ᵁ (p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a'))
    (φ₁ : Γ(S.X, ω.U a) →+* T) (φ₂ : Γ(S.X, ω.U a') →+* T) (v₁ v₂ : NaiveModuliObject₃ i T) (e₁ : v₁.X.Lie) (e₂ : v₂.X.Lie)
    (g₁ : v₁.X.A ⟶ (o.u a).X.A) (g₂ : v₂.X.A ⟶ (o.u a').X.A) (b₁ : Module.Basis (Fin D.g) T e₁.V)
    (b₂ : Module.Basis (Fin D.g) T e₂.V),
    y ≫ p₁ = spm φ₁ ≫ (ω.aff a).fromSpec → y ≫ p₂ = spm φ₂ ≫ (ω.aff a').fromSpec →
    (o.u a).IsNaiveObjectBaseChange₃ φ₁ v₁ g₁ → (o.u a').IsNaiveObjectBaseChange₃ φ₂ v₂ g₂ → IsTangentBaseChange φ₁ (o.d a) e₁ g₁ (o.f a) b₁ → IsTangentBaseChange φ₂ (o.d a') e₂ g₂ (o.f a') b₂ →
    ∃ (φ : Hom v₁.X v₂.X) (ψ : Hom v₂.X v₁.X) (m : ℕ) (Dφ : e₁.V →ₗ[T] e₂.V) (N : Matrix (Fin D.g) (Fin D.g) T),
      IsOrderLinearHom v₁.ι v₂.ι φ ∧ Hom.comp ψ φ = m • Hom.id _ ∧ IsUnit (m : T) ∧
      Lie.IsDifferentialOf e₁ e₂ φ Dφ ∧ (∀ j, Dφ (b₁ j) = ∑ l, N l j • b₂ l) ∧ evalAt _ _ h (θ a a' : Γ(Y, _)) = N.det
def ThetaGlob : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (R : Type)
  [CommRing R] [IsDedekindDomain R] [CharZero R] (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (S' : Sh i' s₀) (ω : Coc S.X)
  (o : HodgeBundleLieFrames₂ S ω) (p₁ p₂ : S'.X ⟶ S.X), Function.Injective s₀ → i.Ok s₀ → i'.Ok s₀ → IsUnit (i.m : R) →
  IsUnit (i'.m : R) → Smooth S.f → Smooth S'.f → i'.K ≤ i.K → (∀ a ∈ i'.K, δ⁻¹ * a * δ ∈ i.K) → HeckePointDescription S S' 1 p₁ → HeckePointDescription S S' δ p₂ →
  (∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) →
  ∃ θ : ∀ a a', Γ(S'.X, p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')ˣ, ThetaCocycleLeft ω p₁ p₂ θ ∧ ThetaCocycleRight ω p₁ p₂ θ ∧
    ThetaDetU o p₁ p₂ θ ∧ ThetaRel S' o (Iso.refl _) p₁ p₂ θ δ
def HeckeMapSurjective : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (R : Type)
  [CommRing R] [IsDedekindDomain R] [CharZero R] (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (S' : Sh i' s₀) (a : S'.X ⟶ S.X),
  Function.Injective s₀ → i.Ok s₀ → i'.Ok s₀ → IsUnit (i.m : R) → IsUnit (i'.m : R) →
  (∀ b ∈ i'.K, δ⁻¹ * b * δ ∈ i.K) → IsFinite a → Etale a → HeckePointDescription S S' δ a → Surjective a
def HeckeCompR : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (R : Type) [CommRing R]
  [IsDedekindDomain R] [CharZero R] (s₀ : 𝓞 k →+* R) (i₁ i₂ i₃ : Lev D) (S₁ : Sh i₁ s₀) (S₂ : Sh i₂ s₀)
  (S₃ : Sh i₃ s₀) (δ δ' δ'' : D.G) (a : S₁.X ⟶ S₂.X) (b : S₂.X ⟶ S₃.X) (c : S₁.X ⟶ S₃.X),
  Function.Injective s₀ → i₁.Ok s₀ → i₂.Ok s₀ → i₃.Ok s₀ → HeckePointDescription S₂ S₁ δ a → HeckePointDescription S₃ S₂ δ' b →
  HeckePointDescription S₃ S₁ δ'' c → δ''⁻¹ * (δ * δ') ∈ i₃.K → a ≫ b = c
def LevFin : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D), i'.K ≤ i.K →
  (i'.K.subgroupOf i.K).FiniteIndex
end MiddleDegreeVanishing.SG
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
def ThetaLoc : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (R : Type)
  [CommRing R] [IsDedekindDomain R] [CharZero R] (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (S' : Sh i' s₀) (ω : Coc S.X)
  (o : HodgeBundleLieFrames₂ S ω) (p₁ p₂ : S'.X ⟶ S.X), Function.Injective s₀ → i.Ok s₀ → i'.Ok s₀ → IsUnit (i.m : R) →
  IsUnit (i'.m : R) → Smooth S.f → Smooth S'.f → i'.K ≤ i.K → (∀ a ∈ i'.K, δ⁻¹ * a * δ ∈ i.K) → HeckePointDescription S S' 1 p₁ → HeckePointDescription S S' δ p₂ →
  (∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) →
  ∃ θ : ∀ a a', Γ(S'.X, p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')ˣ,
    ThetaDetU o p₁ p₂ θ ∧ ThetaRel S' o (Iso.refl _) p₁ p₂ θ δ
def SecPts : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (R : Type) [CommRing R]
  [IsDedekindDomain R] [CharZero R] (s₀ : 𝓞 k →+* R) (S : Sh i s₀), Function.Injective s₀ → i.Ok s₀ →
  IsUnit (i.m : R) → ∀ (V : S.X.Opens) (s t : Γ(S.X, V)),
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (σ : R →+* Ω) (y : Sp Ω ⟶ S.X) (h : ⊤ ≤ y ⁻¹ᵁ V),
      Function.Injective σ → y ≫ S.f = spm σ → evalAt y V h s = evalAt y V h t) → s = t
def RigidRel : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (Ω : Type) [Field Ω]
  [IsAlgClosed Ω] [CharZero Ω] (s : 𝓞 k →+* Ω) (δ : D.G) (p : InfiniteLevelPoint₃ D s) (v₁ v₂ : NaiveModuliObject₃ i Ω) (t₁ : Hom p.X v₁.X)
  (φ φ' : Hom v₁.X v₂.X), IsLevelImageBy i p v₁ t₁ →
  (∀ x, Hom.app φ _ (Hom.app t₁ _ (p.μ.η (δ • x))) = Hom.app φ' _ (Hom.app t₁ _ (p.μ.η (δ • x)))) → φ = φ'
end MiddleDegreeVanishing.SG
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct nonZeroDivisors
noncomputable section
namespace MiddleDegreeVanishing.SG.SmoothSpreadGenericOpen
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS

theorem localSource (n : ℕ) : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} n) :=
  HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension.{0} n)

theorem genericOpen {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] {X : SmallScheme₄} (f : X ⟶ Sp R)
    [LocallyOfFiniteType f] [QuasiCompact f] (W : X.Opens)
    (hW : ∀ x : X, ((f x : PrimeSpectrum R)).asIdeal = ⊥ → x ∈ W) :
    ∃ r : R, r ≠ 0 ∧ ∀ x : X, r ∉ ((f x : PrimeSpectrum R)).asIdeal → x ∈ W := by
  have : LocallyOfFinitePresentation f := LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian X := {}
  have hZ : Topology.IsConstructible ((W : Set X)ᶜ) := by
    refine Topology.IsConstructible.compl (IsRetrocompact.isConstructible W.2 ?_)
    exact fun U _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _
  have hc := f.isConstructible_image hZ
  obtain ⟨S, hS⟩ := PrimeSpectrum.exists_constructibleSetData_iff.2 hc.compl
  let η : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  have hη : η ∈ S.toSet := by
    rw [hS]
    rintro ⟨x, hx, hxη⟩
    exact hx (hW x (by rw [hxη]))
  obtain ⟨C, hC, hC'⟩ : ∃ C ∈ S, η ∈ C.toSet := by simpa [PrimeSpectrum.ConstructibleSetData.toSet] using hη
  refine ⟨C.f, fun h0 ↦ hC'.2 (by simp [h0]), fun x hx ↦ ?_⟩
  by_contra hxW
  have h1 : (f x : PrimeSpectrum R) ∈ S.toSet := by
    refine Set.mem_biUnion hC ⟨?_, fun hz ↦ hx (hz (Set.mem_singleton _))⟩
    rintro _ ⟨i, rfl⟩
    have : C.g i = 0 := by simpa [η] using hC'.1 ⟨i, rfl⟩
    simp [this]
  rw [hS] at h1
  exact h1 ⟨x, hxW, rfl⟩

theorem smoothOfRelativeDimension_of_locally {Y X Z : SmallScheme₄} (g : Y ⟶ X) [IsOpenImmersion g] (f : X ⟶ Z) (n : ℕ)
    (h : ∀ y : Y, ∃ V : X.Opens, g y ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f)) :
    SmoothOfRelativeDimension n (g ≫ f) := by
  choose V hV hs using h
  have := localSource n
  refine IsZariskiLocalAtSource.of_iSup_eq_top (fun y ↦ g ⁻¹ᵁ V y) ?_ fun y ↦ ?_
  · rw [eq_top_iff]
    exact fun y _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨y, hV y⟩
  · have e : (g ⁻¹ᵁ V y).ι ≫ g ≫ f = (g ∣_ V y) ≫ (V y).ι ≫ f := by
      rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
    rw [e]
    exact IsZariskiLocalAtSource.comp (hs y) _

theorem finish {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] {X X' : SmallScheme₄} (f : X ⟶ Sp R) (f' : X' ⟶ Sp R')
    (j' : X' ⟶ X) (n : ℕ) (r : R) (hr : IsUnit (algebraMap R R' r))
    (hp : IsPullback j' f' f (spm (algebraMap R R')))
    (h : ∀ x : X, r ∉ ((f x : PrimeSpectrum R)).asIdeal →
      ∃ V : X.Opens, x ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f)) :
    SmoothOfRelativeDimension n f' := by
  let U : X.Opens := f ⁻¹ᵁ (PrimeSpectrum.basicOpen r)
  have hU : SmoothOfRelativeDimension n (U.ι ≫ f) := smoothOfRelativeDimension_of_locally _ _ _ fun y ↦ h _ y.2
  have hj : Set.range j' ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    have e : f (j' x) = spm (algebraMap R R') (f' x) := by
      rw [← Scheme.Hom.comp_apply, hp.w, Scheme.Hom.comp_apply]
    change f (j' x) ∈ PrimeSpectrum.basicOpen r
    rw [e]
    exact fun hc ↦ (f' x : PrimeSpectrum R').isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
      (show algebraMap R R' r ∈ (f' x : PrimeSpectrum R').asIdeal from hc) hr)
  let j2 : X' ⟶ U := IsOpenImmersion.lift U.ι j' hj
  have w2 : j2 ≫ U.ι = j' := IsOpenImmersion.lift_fac _ _ _
  have sq : IsPullback j2 f' (U.ι ≫ f) (spm (algebraMap R R')) := by
    refine ⟨⟨by rw [← Category.assoc, w2, hp.w]⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ hp.lift (s.fst ≫ U.ι) s.snd (by simpa using s.condition)) ?_ ?_ ?_⟩⟩
    · intro s
      rw [← cancel_mono U.ι, Category.assoc, w2, hp.lift_fst]
    · intro s
      exact hp.lift_snd _ _ _
    · intro s m h1 h2
      apply hp.hom_ext
      · rw [hp.lift_fst, ← h1, Category.assoc, w2]
      · rw [hp.lift_snd, h2]
  have := smoothOfRelativeDimension_isStableUnderBaseChange.{0} n
  exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n) sq hU

theorem existsPt {X Y Z P : SmallScheme₄} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (hp : IsPullback a b f g)
    (x : X) (y : Y) (h : f x = g y) : ∃ z : P, a z = x ∧ b z = y := by
  obtain ⟨z, h1, h2⟩ := Scheme.Pullback.exists_preimage_pullback x y h
  refine ⟨hp.isoPullback.inv z, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, hp.isoPullback_inv_fst, h1]
  · rw [← Scheme.Hom.comp_apply, hp.isoPullback_inv_snd, h2]

theorem affineStep {R K A : Type} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K] [CommRing A]
    [Algebra R A] {X XK : SmallScheme₄} (f : X ⟶ Sp R) [LocallyOfFinitePresentation f] (fK : XK ⟶ Sp K) (j : XK ⟶ X)
    (hp : IsPullback j fK f (spm (algebraMap R K))) (n : ℕ) (hsm : SmoothOfRelativeDimension n fK)
    (i : Sp A ⟶ X) [IsOpenImmersion i] (hi : i ≫ f = spm (algebraMap R A)) (y : XK) (q : Sp A) (hq : i q = j y) :
    ∃ V : X.Opens, j y ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f) := by
  have := localSource n
  have hsq := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R K A)
  set lI : Sp (K ⊗[R] A) ⟶ Sp K := Spec.map (CommRingCat.ofHom (S := K ⊗[R] A) Algebra.TensorProduct.includeLeftRingHom) with hlI
  set rI : Sp (K ⊗[R] A) ⟶ Sp A := Spec.map (CommRingCat.ofHom (S := K ⊗[R] A) Algebra.TensorProduct.includeRight.toRingHom) with hrI
  have hw : (rI ≫ i) ≫ f = lI ≫ spm (algebraMap R K) := by
    rw [Category.assoc, hi]; exact hsq.w.symm
  let l : Sp (K ⊗[R] A) ⟶ XK := hp.lift (rI ≫ i) lI hw
  have hl1 : l ≫ j = rI ≫ i := hp.lift_fst _ _ _
  have hl2 : l ≫ fK = lI := hp.lift_snd _ _ _
  have s : IsPullback (l ≫ fK) rI (spm (algebraMap R K)) (i ≫ f) := by
    rw [hl2, hi]; exact hsq
  have LS : IsPullback l rI j i := IsPullback.of_right s hl1 hp.flip
  have : IsOpenImmersion l := MorphismProperty.of_isPullback (P := @IsOpenImmersion) LS.flip inferInstance
  have hsmL : SmoothOfRelativeDimension n lI := hl2 ▸ IsZariskiLocalAtSource.comp hsm l
  have hloc : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) (algebraMap K (K ⊗[R] A)) :=
    (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)).1 hsmL
  have hfp : Algebra.FinitePresentation R A := by
    have h1 : LocallyOfFinitePresentation (spm (algebraMap R A)) := hi ▸ inferInstance
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)] at h1
    exact (RingHom.finitePresentation_algebraMap).1 h1
  obtain ⟨z, hz1, hz2⟩ := existsPt LS y q hq.symm
  have hzp : (z : PrimeSpectrum (K ⊗[R] A)).asIdeal.IsPrime := PrimeSpectrum.isPrime _
  obtain ⟨a, ha, hs⟩ := SmoothnessSpreadAlgebra.existsAway (K := K) n (z : PrimeSpectrum (K ⊗[R] A)).asIdeal hloc
  let D := Localization.Away a
  have : IsOpenImmersion (spm (algebraMap A D)) := IsOpenImmersion.of_isLocalization a
  let i2 : Sp D ⟶ X := spm (algebraMap A D) ≫ i
  have e2 : i2 ≫ f = spm (algebraMap R D) := by
    simp only [i2, Category.assoc, hi]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have h2 : SmoothOfRelativeDimension n (i2 ≫ f) := by
    rw [e2, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).2 hs)
  refine ⟨i2.opensRange, ?_, ?_⟩
  · have hmem : (q : PrimeSpectrum A) ∈ PrimeSpectrum.basicOpen a := by
      rw [← hz2]
      exact fun hc ↦ ha hc
    have hr := PrimeSpectrum.localization_away_comap_range D a
    obtain ⟨Q, hQ⟩ : (q : PrimeSpectrum A) ∈ Set.range (PrimeSpectrum.comap (algebraMap A D)) := by
      rw [hr]; exact hmem
    have hQ' : spm (algebraMap A D) Q = q := hQ
    refine ⟨Q, (Scheme.Hom.comp_apply (spm (algebraMap A D)) i Q).trans ?_⟩
    rw [hQ', hq]
  · have e3 : i2.opensRange.ι = i2.isoOpensRange.inv ≫ i2 := by
      rw [Iso.eq_inv_comp, Scheme.Hom.isoOpensRange_hom_ι]
    rw [e3, Category.assoc]
    exact IsZariskiLocalAtSource.comp h2 _

theorem exists_smooth_open_nhd {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X XK : SmallScheme₄} (f : X ⟶ Sp R) [LocallyOfFinitePresentation f] (fK : XK ⟶ Sp K) (j : XK ⟶ X)
    (hp : IsPullback j fK f (spm (algebraMap R K))) (n : ℕ) (hsm : SmoothOfRelativeDimension n fK) (x : X)
    (hx : ((f x : PrimeSpectrum R)).asIdeal = ⊥) :
    ∃ V : X.Opens, x ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f) := by
  let y₀ : PrimeSpectrum K := ⟨⊥, Ideal.isPrime_bot⟩
  have h0 : f x = spm (algebraMap R K) y₀ := by
    refine PrimeSpectrum.ext (hx.trans ?_)
    change ⊥ = Ideal.comap (algebraMap R K) ⊥
    rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).1 (IsFractionRing.injective R K)]
  obtain ⟨y, rfl, -⟩ := existsPt hp x y₀ h0
  obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (j y)) isOpen_univ
  have hV₁ : IsAffineOpen V₀ := hV₀
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (hV₁.fromSpec ≫ f)
  let A : Type := Γ(X, V₀)
  let : Algebra R A := φ.hom.toAlgebra
  let i : Sp A ⟶ X := hV₁.fromSpec
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion hV₁.fromSpec)
  have hi : i ≫ f = spm (algebraMap R A) := hφ.symm
  obtain ⟨q, hq⟩ : j y ∈ Set.range hV₁.fromSpec := by
    rw [IsAffineOpen.range_fromSpec]; exact hxV
  exact affineStep f fK j hp n hsm i hi y q hq

end MiddleDegreeVanishing.SG.SmoothSpreadGenericOpen

namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS

theorem smSpread : SmoothSpreadsGenericFibre := by
  intro R K _ _ _ _ _ _ n X XK f _ _ fK j hp hsm
  have : LocallyOfFinitePresentation f := LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance
  let W : X.Opens := sSup {V | SmoothOfRelativeDimension n (V.ι ≫ f)}
  have hW : ∀ x : X, x ∈ W → ∃ V : X.Opens, x ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f) := by
    intro x hx
    obtain ⟨V, hV, hxV⟩ := TopologicalSpace.Opens.mem_sSup.1 hx
    exact ⟨V, hxV, hV⟩
  obtain ⟨r, hr0, hr⟩ := SmoothSpreadGenericOpen.genericOpen f W fun x hx ↦ by
    obtain ⟨V, hxV, hV⟩ := SmoothSpreadGenericOpen.exists_smooth_open_nhd f fK j hp n hsm x hx
    exact TopologicalSpace.Opens.mem_sSup.2 ⟨V, hV, hxV⟩
  refine ⟨r, hr0, fun R' _ _ X' f' j' hu hp' ↦ ?_⟩
  exact SmoothSpreadGenericOpen.finish f f' j' n r hu hp' fun x hx ↦ hW x (hr x hx)

end MiddleDegreeVanishing.SG
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace MiddleDegreeVanishing.SG.SmoothnessFieldDescent
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem existsAway {K L A : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
    [Algebra.Smooth L (L ⊗[K] A)] (n : ℕ) (p : Ideal (L ⊗[K] A)) [p.IsPrime]
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) (algebraMap L (L ⊗[K] A))) :
    ∃ a : A, (1 : L) ⊗ₜ[K] a ∉ p ∧ Algebra.IsStandardSmoothOfRelativeDimension n K (Localization.Away a) := by
  obtain ⟨s, hs, hP⟩ := h
  obtain ⟨t, hts, htp⟩ : ∃ t ∈ s, t ∉ p := by
    by_contra hc
    push Not at hc
    exact (inferInstance : p.IsPrime).ne_top (top_le_iff.1 (hs ▸ Ideal.span_le.2 hc))
  let C := Localization.Away t
  have hC : Algebra.IsStandardSmoothOfRelativeDimension n L C := by
    have := hP t hts
    rwa [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap] at this
  have hA : Algebra.Smooth K A := .of_smooth_tensorProduct_of_faithfullyFlat L
  let q : Ideal A := p.comap (algebraMap A (L ⊗[K] A))
  have h3 : Algebra.IsSmoothAt K q := inferInstance
  obtain ⟨a, ha, hD⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth K q
  refine ⟨a, ha, ?_⟩
  let D := Localization.Away a
  obtain ⟨_, _, _, _, ⟨P⟩⟩ := hD
  have hm : Algebra.IsStandardSmoothOfRelativeDimension P.dimension K D := ⟨_, _, _, ‹_›, ⟨P, rfl⟩⟩
  let a' : L ⊗[K] A := (1 : L) ⊗ₜ[K] a
  let E := Localization.Away a'
  have hE : Algebra.IsStandardSmoothOfRelativeDimension P.dimension L E :=
    .of_algEquiv _ (IsLocalization.Away.tensorProductEquivTMulRight K L a D)
  have hn : n = P.dimension := SmoothnessSpreadAlgebra.rankMatch (K := L) (Cx := C) (Cy := E) t a' _ _ fun hc ↦
    (Ideal.IsPrime.mul_notMem inferInstance htp ha) (Ideal.IsPrime.mem_of_pow_mem inferInstance _
      (hc.choose_spec ▸ p.zero_mem))
  rw [hn]; exact hm

theorem affineStep {K L A : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
    {X XL : SmallScheme₄} (f : X ⟶ Sp K) (fL : XL ⟶ Sp L) (j : XL ⟶ X)
    (hp : IsPullback j fL f (spm (algebraMap K L))) (n : ℕ) (hsm : SmoothOfRelativeDimension n fL)
    (i : Sp A ⟶ X) [IsOpenImmersion i] (hi : i ≫ f = spm (algebraMap K A)) (y : XL) (q : Sp A) (hq : i q = j y) :
    ∃ V : X.Opens, j y ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f) := by
  have := SmoothSpreadGenericOpen.localSource n
  have hsq := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct K L A)
  set lI : Sp (L ⊗[K] A) ⟶ Sp L := Spec.map (CommRingCat.ofHom (S := L ⊗[K] A) Algebra.TensorProduct.includeLeftRingHom) with hlI
  set rI : Sp (L ⊗[K] A) ⟶ Sp A := Spec.map (CommRingCat.ofHom (S := L ⊗[K] A) Algebra.TensorProduct.includeRight.toRingHom) with hrI
  have hw : (rI ≫ i) ≫ f = lI ≫ spm (algebraMap K L) := by
    rw [Category.assoc, hi]; exact hsq.w.symm
  let l : Sp (L ⊗[K] A) ⟶ XL := hp.lift (rI ≫ i) lI hw
  have hl1 : l ≫ j = rI ≫ i := hp.lift_fst _ _ _
  have hl2 : l ≫ fL = lI := hp.lift_snd _ _ _
  have s : IsPullback (l ≫ fL) rI (spm (algebraMap K L)) (i ≫ f) := by
    rw [hl2, hi]; exact hsq
  have LS : IsPullback l rI j i := IsPullback.of_right s hl1 hp.flip
  have : IsOpenImmersion l := MorphismProperty.of_isPullback (P := @IsOpenImmersion) LS.flip inferInstance
  have hsmL : SmoothOfRelativeDimension n lI := hl2 ▸ IsZariskiLocalAtSource.comp hsm l
  have hloc : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) (algebraMap L (L ⊗[K] A)) :=
    (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)).1 hsmL
  have hS : Algebra.Smooth L (L ⊗[K] A) := by
    have h1 : Smooth lI := SmoothOfRelativeDimension.smooth n lI
    have h2 : RingHom.Smooth (algebraMap L (L ⊗[K] A)) := (HasRingHomProperty.Spec_iff (P := @Smooth)).1 h1
    exact (RingHom.smooth_algebraMap).1 h2
  obtain ⟨z, hz1, hz2⟩ := SmoothSpreadGenericOpen.existsPt LS y q hq.symm
  have hzp : (z : PrimeSpectrum (L ⊗[K] A)).asIdeal.IsPrime := PrimeSpectrum.isPrime _
  obtain ⟨a, ha, hs⟩ := existsAway (L := L) n (z : PrimeSpectrum (L ⊗[K] A)).asIdeal hloc
  let D := Localization.Away a
  have : IsOpenImmersion (spm (algebraMap A D)) := IsOpenImmersion.of_isLocalization a
  let i2 : Sp D ⟶ X := spm (algebraMap A D) ≫ i
  have e2 : i2 ≫ f = spm (algebraMap K D) := by
    simp only [i2, Category.assoc, hi]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have h2 : SmoothOfRelativeDimension n (i2 ≫ f) := by
    rw [e2, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).2 hs)
  refine ⟨i2.opensRange, ?_, ?_⟩
  · have hmem : (q : PrimeSpectrum A) ∈ PrimeSpectrum.basicOpen a := by
      rw [← hz2]
      exact fun hc ↦ ha hc
    have hr := PrimeSpectrum.localization_away_comap_range D a
    obtain ⟨Q, hQ⟩ : (q : PrimeSpectrum A) ∈ Set.range (PrimeSpectrum.comap (algebraMap A D)) := by
      rw [hr]; exact hmem
    have hQ' : spm (algebraMap A D) Q = q := hQ
    refine ⟨Q, (Scheme.Hom.comp_apply (spm (algebraMap A D)) i Q).trans ?_⟩
    rw [hQ', hq]
  · have e3 : i2.opensRange.ι = i2.isoOpensRange.inv ≫ i2 := by
      rw [Iso.eq_inv_comp, Scheme.Hom.isoOpensRange_hom_ι]
    rw [e3, Category.assoc]
    exact IsZariskiLocalAtSource.comp h2 _

theorem exists_smooth_open_nhd {K L : Type} [Field K] [Field L] [Algebra K L] {X XL : SmallScheme₄} (f : X ⟶ Sp K) (fL : XL ⟶ Sp L)
    (j : XL ⟶ X) (hp : IsPullback j fL f (spm (algebraMap K L))) (n : ℕ)
    (hsm : SmoothOfRelativeDimension n fL) (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ SmoothOfRelativeDimension n (V.ι ≫ f) := by
  let y₀ : PrimeSpectrum L := ⟨⊥, Ideal.isPrime_bot⟩
  have h0 : f x = spm (algebraMap K L) y₀ := Subsingleton.elim (α := PrimeSpectrum K) _ _
  obtain ⟨y, rfl, -⟩ := SmoothSpreadGenericOpen.existsPt hp x y₀ h0
  obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (j y)) isOpen_univ
  have hV₁ : IsAffineOpen V₀ := hV₀
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (hV₁.fromSpec ≫ f)
  let A : Type := Γ(X, V₀)
  let : Algebra K A := φ.hom.toAlgebra
  let i : Sp A ⟶ X := hV₁.fromSpec
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion hV₁.fromSpec)
  have hi : i ≫ f = spm (algebraMap K A) := hφ.symm
  obtain ⟨q, hq⟩ : j y ∈ Set.range hV₁.fromSpec := by
    rw [IsAffineOpen.range_fromSpec]; exact hxV
  exact affineStep f fL j hp n hsm i hi y q hq

end MiddleDegreeVanishing.SG.SmoothnessFieldDescent

namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS

theorem smDesc : SmoothDescendsField := by
  intro K L _ _ _ n X XL f fL j hp _ hsm
  have := SmoothSpreadGenericOpen.smoothOfRelativeDimension_of_locally (𝟙 X) f n fun x ↦ SmoothnessFieldDescent.exists_smooth_open_nhd f fL j hp n hsm x
  simpa using this

end MiddleDegreeVanishing.SG
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace HeckeMapExistence
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {K : Type} [Field K] [CharZero K] {s₀ : 𝓞 k →+* K}

theorem uniq (hs₀ : Function.Injective s₀) (lc : LevelStructureCalculus) (en : Entry) (ac : Act) (gl : Glue) {i j : Lev D}
    {S : Sh i s₀} {S' : Sh j s₀} {δ : D.G} {a a' : S.X ⟶ S'.X} (ha : IsHeckeMap₃ S S' δ a) (ha' : IsHeckeMap₃ S S' δ a') :
    a = a' := by
  let Ω := AlgebraicClosure K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := S.red
  have := (MiddleDegreeVanishing.SG.Hk.shimuraIntegralModel_finiteType_separated S).1; have := (MiddleDegreeVanishing.SG.Hk.shimuraIntegralModel_finiteType_separated S').1
  refine (gl K Ω (algebraMap K Ω) S.X S'.X S.f S'.f).1 (MiddleDegreeVanishing.SG.Hk.shimuraIntegralModel_finiteType_separated S').2 a a' ha.1 ha'.1 fun x hx => ?_
  obtain ⟨u, p, hu, hp⟩ := MiddleDegreeVanishing.SG.Hk.pts S hs₀ lc (algebraMap K Ω) x hx
  obtain ⟨p', hp'⟩ := ac k D Ω _ p δ (MiddleDegreeVanishing.SG.Hk.isUnit_discriminant₅ hs₀ _)
  obtain ⟨u', hu'⟩ := en k D Ω _ j p'
  have := MiddleDegreeVanishing.SG.Hk.mono_c S'
  have e1 := ha.2 Ω _ p p' u u' x hp' hp hu' hu.symm
  have e2 := ha'.2 Ω _ p p' u u' x hp' hp hu' hu.symm
  rw [← cancel_mono S'.c]
  simp only [Category.assoc]
  rw [e1, e2]

theorem exist (hs₀ : Function.Injective s₀) (hf : HeckeFullWithoutProperTarget) (ef : EtFor) (rc : RelCalc) (ac : Act) (en : Entry)
    (lc : LevelStructureCalculus) (se : ShEx) (ds : _root_.UnitaryShimuraModels.HeckeMaps.Desc) {i j : Lev D} {δ : D.G} (S : Sh i s₀) (S' : Sh j s₀)
    (hK : ∀ a ∈ i.K, δ⁻¹ * a * δ ∈ j.K) : ∃ a, IsHeckeMap₃ S S' δ a := by
  obtain ⟨M₀, hM₀, hM⟩ := hf k D i j δ
  obtain ⟨S₁⟩ := MiddleDegreeVanishing.SG.Hk.nonempty_shimuraIntegralModel se hs₀ (i.full M₀ hM₀)
  obtain ⟨b, hb⟩ := hM M₀ hM₀ dvd_rfl K s₀ S₁ S' hs₀
  obtain ⟨π, hπ, hfin, het, hsur⟩ := ef k D i M₀ hM₀ K s₀ S₁ S hs₀
  let Ω := AlgebraicClosure K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := (MiddleDegreeVanishing.SG.Hk.shimuraIntegralModel_finiteType_separated S).1; have := (MiddleDegreeVanishing.SG.Hk.shimuraIntegralModel_finiteType_separated S').1; have := S₁.red
  have hc' := MiddleDegreeVanishing.SG.Hk.mono_c S'; have hc := MiddleDegreeVanishing.SG.Hk.mono_c S
  have r := rc k D Ω ((algebraMap K Ω).comp s₀)
  obtain ⟨a, ha⟩ := ds K Ω (algebraMap K Ω) S₁.X S.X S'.X S₁.f S.f S'.f π b hπ.1 hb.1 (MiddleDegreeVanishing.SG.Hk.shimuraIntegralModel_finiteType_separated S').2
    (fun x₁ x₂ hx₁ h12 => by
      have hx₂ : x₂ ≫ S₁.f = spm (algebraMap K Ω) := by
        rw [← hπ.1, ← Category.assoc, ← h12, Category.assoc, hπ.1, hx₁]
      obtain ⟨u₁, p₁, hu₁, hp₁⟩ := MiddleDegreeVanishing.SG.Hk.pts S₁ hs₀ lc _ x₁ hx₁
      obtain ⟨u₂, p₂, hu₂, hp₂⟩ := MiddleDegreeVanishing.SG.Hk.pts S₁ hs₀ lc _ x₂ hx₂
      obtain ⟨v₁, hv₁⟩ := en k D Ω _ i p₁
      obtain ⟨v₂, hv₂⟩ := en k D Ω _ i p₂
      have e₁ := hπ.2 Ω _ p₁ p₁ u₁ v₁ x₁ (r.1 p₁) hp₁ hv₁ hu₁.symm
      have e₂ := hπ.2 Ω _ p₂ p₂ u₂ v₂ x₂ (r.1 p₂) hp₂ hv₂ hu₂.symm
      have e : S.pt (algebraMap K Ω) v₁ = S.pt (algebraMap K Ω) v₂ := by
        rw [← e₁, ← e₂, ← Category.assoc, h12, Category.assoc]
      obtain ⟨c, hc, hr⟩ := ((lc k D Ω _ i (MiddleDegreeVanishing.SG.Hk.isUnit_discriminant₅ hs₀ _)).2.2 p₁ p₂ v₁ v₂ hv₁ hv₂).1
        ((S.pt_iff (algebraMap K Ω) v₁ v₂).1 e)
      obtain ⟨q₁, hq₁⟩ := ac k D Ω _ p₁ δ (MiddleDegreeVanishing.SG.Hk.isUnit_discriminant₅ hs₀ _)
      obtain ⟨q₂, hq₂⟩ := ac k D Ω _ p₂ δ (MiddleDegreeVanishing.SG.Hk.isUnit_discriminant₅ hs₀ _)
      obtain ⟨w₁, hw₁⟩ := en k D Ω _ j q₁
      obtain ⟨w₂, hw₂⟩ := en k D Ω _ j q₂
      have hr' : Rel (δ⁻¹ * c * δ) q₁ q₂ :=
        r.2.1 _ _ _ _ _ (r.2.1 _ _ _ _ _ (r.2.2.1 _ _ _ hq₁) hr) hq₂
      have hw := (S'.pt_iff (algebraMap K Ω) w₁ w₂).2
        (((lc k D Ω _ j (MiddleDegreeVanishing.SG.Hk.isUnit_discriminant₅ hs₀ _)).2.2 q₁ q₂ w₁ w₂ hw₁ hw₂).2 ⟨_, hK c hc, hr'⟩)
      have f₁ := hb.2 Ω _ p₁ q₁ u₁ w₁ x₁ hq₁ hp₁ hw₁ hu₁.symm
      have f₂ := hb.2 Ω _ p₂ q₂ u₂ w₂ x₂ hq₂ hp₂ hw₂ hu₂.symm
      rw [← cancel_mono S'.c, Category.assoc, Category.assoc, f₁, f₂, hw])
  have : Epi π := Flat.epi_of_flat_of_surjective π
  refine ⟨a, ?_, ?_⟩
  · rw [← cancel_epi π, ← Category.assoc, ha, hb.1, hπ.1]
  · intro Ω' _ _ _ s p p' u u' x hr hu hu' hx
    obtain ⟨u₁, x₁, hu₁, hx₁⟩ := MiddleDegreeVanishing.SG.Hk.lift S₁ hs₀ lc en s p
    have r' := rc k D Ω' (s.comp s₀)
    have e := hπ.2 Ω' s p p u₁ u x₁ (r'.1 p) hu₁ hu hx₁
    have ex : x₁ ≫ π = x := by rw [← cancel_mono S.c, Category.assoc, e, hx]
    rw [← ex, Category.assoc, ← Category.assoc π, ha]
    have := hb.2 Ω' s p p' u₁ u' x₁ hr hu₁ hu' hx₁
    simpa only [Category.assoc] using this

theorem map (hs₀ : Function.Injective s₀) (hf : HeckeFullWithoutProperTarget) (ef : EtFor) (et : EtTrick) (gl : Glue) (rc : RelCalc)
    (ac : Act) (en : Entry) (lc : LevelStructureCalculus) (se : ShEx) (ds : _root_.UnitaryShimuraModels.HeckeMaps.Desc) {i j : Lev D} {δ : D.G}
    (S : Sh i s₀) (S' : Sh j s₀) (hK : ∀ a ∈ i.K, δ⁻¹ * a * δ ∈ j.K) :
    ∃ a, IsHeckeMap₃ S S' δ a ∧ IsFinite a ∧ Etale a := by
  obtain ⟨a, ha⟩ := exist hs₀ hf ef rc ac en lc se ds S S' hK
  have hu : ∀ {l l' : Lev D} {T : Sh l s₀} {T' : Sh l' s₀} {ε : D.G} {x y : T.X ⟶ T'.X},
      IsHeckeMap₃ T T' ε x → IsHeckeMap₃ T T' ε y → x = y := fun hx hy => uniq hs₀ lc en ac gl hx hy
  obtain ⟨M₂, hM₂, h₂⟩ := hf k D j i δ⁻¹
  obtain ⟨S₂⟩ := MiddleDegreeVanishing.SG.Hk.nonempty_shimuraIntegralModel se hs₀ (j.full M₂ hM₂)
  obtain ⟨β, hβ⟩ := h₂ M₂ hM₂ dvd_rfl K s₀ S₂ S hs₀
  obtain ⟨f₂, hf₂, hf₂f, hf₂e, hf₂s⟩ := ef k D j M₂ hM₂ K s₀ S₂ S' hs₀
  have e₂ : β ≫ a = f₂ :=
    hu (by have := MiddleDegreeVanishing.SG.Hk.comp hs₀ en ac rc hβ ha; rwa [inv_mul_cancel] at this) hf₂
  obtain ⟨M₃, hM₃, h₃⟩ := hf k D i (j.full M₂ hM₂) δ
  obtain ⟨S₃⟩ := MiddleDegreeVanishing.SG.Hk.nonempty_shimuraIntegralModel se hs₀ (i.full M₃ hM₃)
  obtain ⟨α, hα⟩ := h₃ M₃ hM₃ dvd_rfl K s₀ S₃ S₂ hs₀
  obtain ⟨f₃, hf₃, -, hf₃e, hf₃s⟩ := ef k D i M₃ hM₃ K s₀ S₃ S hs₀
  have e₃ : α ≫ β = f₃ :=
    hu (by have := MiddleDegreeVanishing.SG.Hk.comp hs₀ en ac rc hα hβ; rwa [mul_inv_cancel] at this) hf₃
  obtain ⟨M₄, hM₄, h₄⟩ := hf k D (j.full M₂ hM₂) (i.full M₃ hM₃) δ⁻¹
  obtain ⟨S₄⟩ := MiddleDegreeVanishing.SG.Hk.nonempty_shimuraIntegralModel se hs₀ ((j.full M₂ hM₂).full M₄ hM₄)
  obtain ⟨α', hα'⟩ := h₄ M₄ hM₄ dvd_rfl K s₀ S₄ S₃ hs₀
  obtain ⟨f₄, hf₄, -, -, hf₄s⟩ := ef k D (j.full M₂ hM₂) M₄ hM₄ K s₀ S₄ S₂ hs₀
  have e₄ : α' ≫ α = f₄ :=
    hu (by have := MiddleDegreeVanishing.SG.Hk.comp hs₀ en ac rc hα' hα; rwa [inv_mul_cancel] at this) hf₄
  have sb : Surjective β := by
    have : Surjective (α ≫ β) := by rw [e₃]; exact hf₃s
    exact Surjective.of_comp α β
  have sα : Surjective α := by
    have : Surjective (α' ≫ α) := by rw [e₄]; exact hf₄s
    exact Surjective.of_comp α' α
  have := (MiddleDegreeVanishing.SG.Hk.shimuraIntegralModel_finiteType_separated S).1; have := (MiddleDegreeVanishing.SG.Hk.shimuraIntegralModel_finiteType_separated S').1; have := (MiddleDegreeVanishing.SG.Hk.shimuraIntegralModel_finiteType_separated S').2
  have := (MiddleDegreeVanishing.SG.Hk.shimuraIntegralModel_finiteType_separated S₂).1; have := (MiddleDegreeVanishing.SG.Hk.shimuraIntegralModel_finiteType_separated S₃).1
  have : LocallyOfFiniteType α := _root_.UnitaryShimuraModels.HeckeMaps.locallyOfFiniteType_of_comp_eq α hα.1
  have : LocallyOfFiniteType β := _root_.UnitaryShimuraModels.HeckeMaps.locallyOfFiniteType_of_comp_eq β hβ.1
  have : LocallyOfFiniteType a := _root_.UnitaryShimuraModels.HeckeMaps.locallyOfFiniteType_of_comp_eq a ha.1
  have : IsLocallyNoetherian S'.X := _root_.UnitaryShimuraModels.HeckeMaps.noeth S'.f
  have hea : Etale a := et S₃.X S₂.X S.X S'.X α β a sα sb (by rw [e₃]; exact hf₃e) (by rw [e₂]; exact hf₂e)
  have : UniversallyClosed (β ≫ a) := by rw [e₂]; infer_instance
  have : UniversallyClosed a := UniversallyClosed.of_comp_surjective β a
  have : IsSeparated (a ≫ S'.f) := by rw [ha.1]; exact (MiddleDegreeVanishing.SG.Hk.shimuraIntegralModel_finiteType_separated S).2
  have : IsSeparated a := IsSeparated.of_comp a S'.f
  have : IsProper a := {}
  have : LocallyQuasiFinite a := _root_.UnitaryShimuraModels.HeckeMaps.locallyQuasiFinite_of_etale₄ a
  exact ⟨a, ha, IsFinite.of_isProper_of_locallyQuasiFinite a, hea⟩

end HeckeMapExistence
def HeckeMapsOverField : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (R : Type)
  [CommRing R] [IsDomain R] [IsNoetherianRing R] [CharZero R] (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (S' : Sh i' s₀),
  Function.Injective s₀ → (∀ a ∈ i'.K, δ⁻¹ * a * δ ∈ i.K) →
  (∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) → (∀ x : R, x ≠ 0 → IsUnit x) →
  ∃ a : S'.X ⟶ S.X, a ≫ S.f = S'.f ∧ IsFinite a ∧ Etale a ∧
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : R →+* Ω) (p p' : InfiniteLevelPoint₃ D (s.comp s₀))
      (u : NaiveModuliObject₃ i' Ω) (u' : NaiveModuliObject₃ i Ω) (x : Sp Ω ⟶ S'.X), Rel δ p p' → IsImageAtLevel₃ i' p u → IsImageAtLevel₃ i p' u' →
      x ≫ S'.c = S'.pt s u → x ≫ a ≫ S.c = S.pt s u') ∧
    IsogCl S S' δ a
theorem heckeMapsOverField_of_isogeny_points (hf : HeckeFullWithoutProperTarget) (ip : IsogPts) (ef : EtFor) (et : EtTrick) (gl : Glue) (rc : RelCalc)
    (ac : Act) (en : Entry) (lc : LevelStructureCalculus) (se : ShEx) (ds : _root_.UnitaryShimuraModels.HeckeMaps.Desc) : HeckeMapsOverField := by
  intro k _ _ D i i' δ R _ _ _ _ s₀ S S' hs₀ hK hM hR
  let _ : Field R := IsField.toField ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {x} hx => by
    obtain ⟨y, hy⟩ := (hR x hx).exists_right_inv; exact ⟨y, hy⟩⟩
  obtain ⟨a, ha, hfin, het⟩ := HeckeMapExistence.map hs₀ hf ef et gl rc ac en lc se ds S' S hK
  exact ⟨a, ha.1, hfin, het, ha.2, ip k D i i' δ R s₀ S S' a hs₀ hK hM ha⟩

end MiddleDegreeVanishing.SG
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace HeckeMapPointExt
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}

theorem full_level_ok {i : Lev D} {M : ℕ} (hM : 0 < M) (h : i.Ok s₀) : (i.full M hM).Ok s₀ := h

theorem full_unit {i : Lev D} {M : ℕ} (hM : 0 < M) (h : IsUnit (i.m : R)) (h' : IsUnit (M : R)) :
    IsUnit ((i.full M hM).m : R) := by
  change IsUnit ((i.m * M : ℕ) : R)
  rw [Nat.cast_mul]; exact h.mul h'

theorem unit_idx {M : ℕ} {j : Lev D} (hM : IsUnit (M : R)) (hj : j.Ok s₀) (hm : IsUnit (j.m : R)) :
    IsUnit ((M * M * (j.n * j.m) : ℕ) : R) := by
  simp only [Nat.cast_mul]
  exact (hM.mul hM).mul (hj.1.mul hm)

theorem idx_pos {M : ℕ} (hM : 0 < M) (j : Lev D) : 0 < M * M * (j.n * j.m) := by
  have h1 := j.hn
  have h2 := j.hm
  positivity

theorem sh_locallyOfFiniteType {i : Lev D} (S : Sh i s₀) : LocallyOfFiniteType S.f ∧ IsSeparated S.f := by
  obtain ⟨h1, h2⟩ := HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj S.qp
  have := S.cl
  exact ⟨inferInstance, inferInstance⟩

theorem smooth_src {X Y Z : SmallScheme₄} (f : X ⟶ Y) (g : Y ⟶ Z) [Etale f] [Smooth g] : Smooth (f ≫ g) := by
  have : Smooth f := inferInstance
  infer_instance

theorem forget (et : EtForR) (hs₀ : Function.Injective s₀) [IsDedekindDomain R] [CharZero R] {i : Lev D} {M : ℕ} (hM : 0 < M)
    (S : Sh i s₀) (S₁ : Sh (i.full M hM) s₀) (hi : i.Ok s₀) (hm : IsUnit (i.m : R)) (hu : IsUnit (M : R))
    (sm : Smooth S.f) : ∃ a : S₁.X ⟶ S.X, IsFinite a ∧ Etale a ∧ Surjective a ∧ HeckePointDescription S S₁ 1 a ∧ Smooth S₁.f := by
  have hE : ∃ a : S₁.X ⟶ S.X, IsFinite a ∧ Etale a ∧ Surjective a ∧ HeckePointDescription S S₁ 1 a := by
    first
      | exact et k D i M hM R s₀ S S₁ hs₀ hi hm hu
      | exact et k D i M hM R s₀ S S₁ hs₀ hi hm hu sm
      | exact et k D i M hM R s₀ S S₁ hs₀ hi sm hm hu
      | exact et k D i M hM R s₀ S S₁ hs₀ hi hm sm hu
  obtain ⟨a, h1, h2, h3, h4⟩ := hE
  refine ⟨a, h1, h2, h3, h4, ?_⟩
  rw [← h4.1]
  exact smooth_src a S.f

theorem core (et : EtForR) (cr : HeckeCompR) (etr : EtTrick) (se : ShEx) [IsDedekindDomain R] [CharZero R]
    (hs₀ : Function.Injective s₀) {i i' : Lev D} {δ : D.G} (S : Sh i s₀) (S' : Sh i' s₀) (hi : i.Ok s₀) (hi' : i'.Ok s₀)
    (hm : IsUnit (i.m : R)) (hm' : IsUnit (i'.m : R)) {M : ℕ} (hM : 0 < M) (hu : IsUnit (M : R))
    (hδ : ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) (sm : Smooth S.f) (sm' : Smooth S'.f)
    (H : ∀ (l₁ l₂ : Lev D) (A : Sh l₁ s₀) (B : Sh l₂ s₀) (ε : D.G), l₁.Ok s₀ → l₂.Ok s₀ → IsUnit (l₁.m : R) →
      IsUnit (l₂.m : R) → (∀ b ∈ l₁.K, ε⁻¹ * b * ε ∈ l₂.K) → (∀ y ∈ D.Λ, M • ε • y ∈ D.Λ ∧ M • ε⁻¹ • y ∈ D.Λ) →
      Smooth A.f → Smooth B.f → ∃ b : A.X ⟶ B.X, HeckePointDescription B A ε b)
    (a : S'.X ⟶ S.X) (ha : HeckePointDescription S S' δ a) : IsFinite a ∧ Etale a := by
  have hδ' : ∀ y ∈ D.Λ, M • δ⁻¹ • y ∈ D.Λ ∧ M • δ⁻¹⁻¹ • y ∈ D.Λ := fun y hy => by
    rw [inv_inv]; exact (hδ y hy).symm
  let N₂ := M * M * (i'.n * i'.m)
  have p₂ : 0 < N₂ := idx_pos hM i'
  let i₂ := i.full N₂ p₂
  have o₂ : i₂.Ok s₀ := full_level_ok p₂ hi
  have u₂ : IsUnit (N₂ : R) := unit_idx hu hi' hm'
  have m₂ : IsUnit (i₂.m : R) := full_unit p₂ hm u₂
  let N₃ := M * M * (i₂.n * i₂.m)
  have p₃ : 0 < N₃ := idx_pos hM i₂
  let i₃ := i'.full N₃ p₃
  have o₃ : i₃.Ok s₀ := full_level_ok p₃ hi'
  have u₃ : IsUnit (N₃ : R) := unit_idx hu o₂ m₂
  have m₃ : IsUnit (i₃.m : R) := full_unit p₃ hm' u₃
  let N₄ := M * M * (i₃.n * i₃.m)
  have p₄ : 0 < N₄ := idx_pos hM i₃
  let i₄ := i₂.full N₄ p₄
  have o₄ : i₄.Ok s₀ := full_level_ok p₄ o₂
  have u₄ : IsUnit (N₄ : R) := unit_idx hu o₃ m₃
  have m₄ : IsUnit (i₄.m : R) := full_unit p₄ m₂ u₄
  obtain ⟨S₂⟩ := (se k D i₂ R s₀ hs₀ o₂).1
  obtain ⟨S₃⟩ := (se k D i₃ R s₀ hs₀ o₃).1
  obtain ⟨S₄⟩ := (se k D i₄ R s₀ hs₀ o₄).1
  obtain ⟨f₂, hf₂f, hf₂e, -, hf₂, sm₂⟩ := forget et hs₀ p₂ S S₂ hi hm u₂ sm
  obtain ⟨f₃, -, hf₃e, hf₃s, hf₃, sm₃⟩ := forget et hs₀ p₃ S' S₃ hi' hm' u₃ sm'
  obtain ⟨f₄, -, -, hf₄s, hf₄, sm₄⟩ := forget et hs₀ p₄ S₂ S₄ o₂ m₂ u₄ sm₂
  obtain ⟨β, hβ⟩ := H i₂ i' S₂ S' δ⁻¹ o₂ hi' m₂ hm' (fun b hb => by
    rw [inv_inv]; exact conj_mem hM hδ i i' p₂ hb) hδ' sm₂ sm'
  obtain ⟨α, hα⟩ := H i₃ i₂ S₃ S₂ δ o₃ o₂ m₃ m₂ (fun b hb => by
    simpa using conj_mem hM hδ' i' i₂ p₃ hb) hδ sm₃ sm₂
  obtain ⟨α', hα'⟩ := H i₄ i₃ S₄ S₃ δ⁻¹ o₄ o₃ m₄ m₃ (fun b hb => by
    rw [inv_inv]; exact conj_mem hM hδ i₂ i₃ p₄ hb) hδ' sm₄ sm₃
  have e₂ : β ≫ a = f₂ := cr k D R s₀ i₂ i' i S₂ S' S δ⁻¹ δ 1 β a f₂ hs₀ o₂ hi' hi hβ ha hf₂ (by simp [one_mem])
  have e₃ : α ≫ β = f₃ := cr k D R s₀ i₃ i₂ i' S₃ S₂ S' δ δ⁻¹ 1 α β f₃ hs₀ o₃ o₂ hi' hα hβ hf₃ (by simp [one_mem])
  have e₄ : α' ≫ α = f₄ := cr k D R s₀ i₄ i₃ i₂ S₄ S₃ S₂ δ⁻¹ δ 1 α' α f₄ hs₀ o₄ o₃ o₂ hα' hα hf₄ (by simp [one_mem])
  have sb : Surjective β := by
    have : Surjective (α ≫ β) := by rw [e₃]; exact hf₃s
    exact Surjective.of_comp α β
  have sα : Surjective α := by
    have : Surjective (α' ≫ α) := by rw [e₄]; exact hf₄s
    exact Surjective.of_comp α' α
  have := (sh_locallyOfFiniteType S).1; have := (sh_locallyOfFiniteType S').1; have := (sh_locallyOfFiniteType S').2; have := (sh_locallyOfFiniteType S₂).1
  have := (sh_locallyOfFiniteType S₃).1
  have : LocallyOfFiniteType α := by
    have : LocallyOfFiniteType (α ≫ S₂.f) := by rw [hα.1]; infer_instance
    exact locallyOfFiniteType_of_comp α S₂.f
  have : LocallyOfFiniteType β := by
    have : LocallyOfFiniteType (β ≫ S'.f) := by rw [hβ.1]; infer_instance
    exact locallyOfFiniteType_of_comp β S'.f
  have : LocallyOfFiniteType a := by
    have : LocallyOfFiniteType (a ≫ S.f) := by rw [ha.1]; infer_instance
    exact locallyOfFiniteType_of_comp a S.f
  have : IsLocallyNoetherian S.X := LocallyOfFiniteType.isLocallyNoetherian S.f
  have hea : Etale a := etr S₃.X S₂.X S'.X S.X α β a sα sb (by rw [e₃]; exact hf₃e) (by rw [e₂]; exact hf₂e)
  have : UniversallyClosed (β ≫ a) := by rw [e₂]; infer_instance
  have : UniversallyClosed a := UniversallyClosed.of_comp_surjective β a
  have : IsSeparated (a ≫ S.f) := by rw [ha.1]; infer_instance
  have : IsSeparated a := IsSeparated.of_comp a S.f
  have : IsProper a := {}
  have : LocallyQuasiFinite a := _root_.UnitaryShimuraModels.HeckeMaps.locallyQuasiFinite_of_etale₄ a
  exact ⟨IsFinite.of_isProper_of_locallyQuasiFinite a, hea⟩

end HeckeMapPointExt
end MiddleDegreeVanishing.SG
end
end
section
open NumberField
noncomputable section
namespace DerivedPatching.TorsionFiniteIndex
open MiddleDegreeVanishing.SG
variable {k : Type} [Field k] [NumberField k] (D : Dat k)

def Tor (M : ℕ) : Set (D.V ⧸ D.Λ) := {a | M • a = 0}

theorem nsmul_inv_smul {M : ℕ} (hM : 0 < M) (y : D.V) : M • (M : ℚ)⁻¹ • y = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hM.ne'), one_smul]

theorem nsmul_inj {M : ℕ} (hM : 0 < M) {u v : D.V} (h : M • u = M • v) : u = v := by
  have h' := congrArg (fun t => (M : ℚ)⁻¹ • t) h
  have e : ∀ w : D.V, (M : ℚ)⁻¹ • M • w = w := fun w => by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hM.ne'), one_smul]
  simpa only [e] using h'

theorem mem_of_mkQ {M : ℕ} {y : D.V} (h : D.Λ.mkQ y ∈ Tor D M) : M • y ∈ D.Λ := by
  have h1 : D.Λ.mkQ (M • y) = 0 := by rw [map_nsmul]; exact h
  exact (Submodule.Quotient.mk_eq_zero D.Λ).1 h1

theorem mkQ_mem {M : ℕ} {y : D.V} (h : M • y ∈ D.Λ) : D.Λ.mkQ y ∈ Tor D M := by
  change M • D.Λ.mkQ y = 0
  rw [← map_nsmul]; exact (Submodule.Quotient.mk_eq_zero D.Λ).2 h

theorem tor_finite {M : ℕ} (hM : 0 < M) : (Tor D M).Finite := by
  classical
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  refine (Set.finite_range (fun c : Fin (2 * D.g) → Fin M =>
    D.Λ.mkQ (∑ j, (c j : ℕ) • (M : ℚ)⁻¹ • D.e j))).subset ?_
  intro a ha
  obtain ⟨y, rfl⟩ := D.Λ.mkQ_surjective a
  obtain ⟨c, z, hz, he⟩ := D.e_span M (M • y) hM (mem_of_mkQ D ha)
  have hr : ∀ j, ((c j % M).toNat : ℤ) = c j % M := fun j => Int.toNat_of_nonneg (Int.emod_nonneg _ hM'.ne')
  refine ⟨fun j => ⟨(c j % M).toNat, ?_⟩, ?_⟩
  · have := Int.emod_lt_of_pos (c j) hM'
    omega
  · have key : y - ∑ j, (c j % M).toNat • (M : ℚ)⁻¹ • D.e j = ∑ j, (c j / M) • D.e j + z := by
      apply nsmul_inj D hM
      rw [smul_sub, smul_add, he, Finset.smul_sum, Finset.smul_sum, add_sub_right_comm, add_left_inj,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm M, nsmul_inv_smul D hM, ← natCast_zsmul, ← natCast_zsmul _ M, hr, ← sub_smul, smul_smul]
      congr 1
      have := Int.mul_ediv_add_emod (c j) M
      linarith
    apply (Submodule.Quotient.eq D.Λ).2
    have : ∑ j, (c j % M).toNat • (M : ℚ)⁻¹ • D.e j - y = -(∑ j, (c j / M) • D.e j + z) := by
      rw [← key]; abel
    simp only [this]
    exact D.Λ.neg_mem (D.Λ.add_mem (D.Λ.sum_mem fun j _ => D.Λ.toAddSubgroup.zsmul_mem (D.e_mem j) _) hz)

variable {D}

theorem mem_K (i : Lev D) (δ : D.G) : δ ∈ i.K ↔ (∀ y, δ • y ∈ D.Λ ↔ y ∈ D.Λ) ∧
    (∀ j, δ • ((i.n : ℚ)⁻¹ • D.e j) - (i.n : ℚ)⁻¹ • D.e j ∈ D.Λ) ∧ ∀ s, δ • i.x s - i.x s ∈ D.Λ := Iff.rfl

theorem inv_mul_mem (i i' : Lev D) {a b : D.G} (ha : a ∈ i.K) (hb : b ∈ i.K)
    (h1 : ∀ j, D.Λ.mkQ (a • (i'.n : ℚ)⁻¹ • D.e j) = D.Λ.mkQ (b • (i'.n : ℚ)⁻¹ • D.e j))
    (h2 : ∀ s, D.Λ.mkQ (a • i'.x s) = D.Λ.mkQ (b • i'.x s)) : a⁻¹ * b ∈ i'.K := by
  have st : ∀ y : D.V, D.Λ.mkQ (a • y) = D.Λ.mkQ (b • y) → (a⁻¹ * b) • y - y ∈ D.Λ := fun y h => by
    have h' : b • y - a • y ∈ D.Λ := (Submodule.Quotient.eq D.Λ).1 h.symm
    have h3 := (((mem_K i _).1 (i.K.inv_mem ha)).1 _).2 h'
    rwa [smul_sub, inv_smul_smul, ← mul_smul] at h3
  exact (mem_K i' _).2 ⟨((mem_K i _).1 (i.K.mul_mem (i.K.inv_mem ha) hb)).1, fun j => st _ (h1 j), fun s => st _ (h2 s)⟩

theorem finiteIndex (i i' : Lev D) : (i'.K.subgroupOf i.K).FiniteIndex := by
  have hn : 0 < i'.n := by have := i'.hn; omega
  have hM : 0 < i'.n * i'.m := Nat.mul_pos hn i'.hm
  have := (tor_finite D hM).to_subtype
  have g1 : ∀ j, (i'.n * i'.m) • (i'.n : ℚ)⁻¹ • D.e j ∈ D.Λ := fun j => by
    rw [mul_comm, mul_smul, nsmul_inv_smul D hn]
    exact D.Λ.toAddSubgroup.nsmul_mem (D.e_mem j) _
  have g2 : ∀ s, (i'.n * i'.m) • i'.x s ∈ D.Λ := fun s => by
    rw [mul_smul]
    exact D.Λ.toAddSubgroup.nsmul_mem (i'.hx s) _
  have gt : ∀ (a : i.K) (y : D.V), (i'.n * i'.m) • y ∈ D.Λ →
      D.Λ.mkQ ((a : D.G) • y) ∈ Tor D (i'.n * i'.m) := fun a y hy =>
    mkQ_mem D (by rw [smul_comm]; exact (((mem_K i _).1 a.2).1 _).2 hy)
  let f : i.K ⧸ i'.K.subgroupOf i.K →
      (Fin (2 * D.g) → Tor D (i'.n * i'.m)) × (Fin i'.r → Tor D (i'.n * i'.m)) := fun q =>
    (fun j => ⟨_, gt q.out _ (g1 j)⟩, fun s => ⟨_, gt q.out _ (g2 s)⟩)
  have hf : Function.Injective f := fun p q hpq => by
    rw [← QuotientGroup.out_eq' p, ← QuotientGroup.out_eq' q]
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)
    have e1 := (Prod.ext_iff.1 hpq).1
    have e2 := (Prod.ext_iff.1 hpq).2
    exact inv_mul_mem i i' p.out.2 q.out.2 (fun j => congrArg Subtype.val (congrFun e1 j))
      (fun s => congrArg Subtype.val (congrFun e2 s))
  have := Finite.of_injective f hf
  exact Subgroup.finiteIndex_of_finite_quotient

end DerivedPatching.TorsionFiniteIndex

theorem MiddleDegreeVanishing.SG.level_finiteness_holds : MiddleDegreeVanishing.SG.LevFin := fun _ _ _ _ i i' _ => DerivedPatching.TorsionFiniteIndex.finiteIndex i i'

end
end
