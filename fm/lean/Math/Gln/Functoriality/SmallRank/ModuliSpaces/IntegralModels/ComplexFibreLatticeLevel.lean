import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.PrincipalLevels
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LieAlgebraStatements
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.KottwitzConditionDescent
import Gln.Functoriality.SmallRank.Schemes.SmoothOverDedekind.SmoothnessSpreading
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HeckeMaps
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.PolarisationRoot
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.HodgeBundleAmple
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.HermitianDomain
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.Koecher
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Statements
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.AnalyticData
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace ComplexFibreSmooth
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D}
theorem trSh {R : Type} [CommRing R] {s s' : 𝓞 k →+* R} (h : s = s') (P : ∀ t : 𝓞 k →+* R, Sh i t → Prop)
    (S : Sh i s) (hP : P s S) : ∃ S' : Sh i s', P s' S' := by
  subst h; exact ⟨S, hP⟩
theorem specMap_comp_specMap_eq {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (a : A →+* B) (b : B →+* C) :
    spm b ≫ spm a = spm (b.comp a) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
theorem sh_fin {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) :
    LocallyOfFiniteType S.f ∧ QuasiCompact S.f ∧ IsSeparated S.f := by
  have := S.cl
  have h := ShimuraModelExistence.qproj_closedImmersion_comp S.c S.π S.qp
  exact ⟨(HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj h).1, AffineOrdinaryLocusAux.quasiCompact_of_qProj h, (HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj h).2⟩

theorem exists_generic_and_complex_fibre₂ (hShE : ShEx) (hF : ShField) {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R]
    {s₀ : 𝓞 k →+* R} (hs : Function.Injective s₀) (hok : i.Ok s₀) (S : Sh i s₀) (χ : R →+* ℂ)
    (hχ : Function.Injective χ) :
    ∃ (SK : Sh i ((algebraMap R (FractionRing R)).comp s₀)) (jK : SK.X ⟶ S.X) (SC : Sh i (χ.comp s₀))
      (jCK : SC.X ⟶ SK.X) (jM : SC.M ⟶ S.M) (σK : FractionRing R →+* ℂ),
      σK.comp (algebraMap R (FractionRing R)) = χ ∧
      IsPullback jK SK.f S.f (spm (algebraMap R (FractionRing R))) ∧ IsPullback jCK SC.f SK.f (spm σK) ∧
      IsPullback (jCK ≫ jK) SC.f S.f (spm χ) ∧ (jCK ≫ jK) ≫ S.c = SC.c ≫ jM ∧
      ∀ (T : Type) [CommRing T] (s : ℂ →+* T) (u : NaiveModuliObject₃ i T), SC.pt s u ≫ jM = S.pt (s.comp χ) u := by
  obtain ⟨SK, jMK, jK, pK, cK, ptK⟩ := ((hShE k D i R s₀ hs hok).2 S).1 (FractionRing R) (nonZeroDivisors R)
  let σK : FractionRing R →+* ℂ := IsFractionRing.lift hχ
  have hσ : σK.comp (algebraMap R (FractionRing R)) = χ := IsLocalization.lift_comp _
  have hinj : Function.Injective ((algebraMap R (FractionRing R)).comp s₀) :=
    (IsFractionRing.injective R (FractionRing R)).comp hs
  obtain ⟨SC, jMC, jCK, pC, cC, ptC, -⟩ := hF k D i (FractionRing R) ℂ σK _ SK hinj
  have he : σK.comp ((algebraMap R (FractionRing R)).comp s₀) = χ.comp s₀ := by
    rw [← RingHom.comp_assoc, hσ]
  obtain ⟨SC', jCK', jM', h1, h2, h3, h4⟩ := trSh he (fun t (S' : Sh i t) => ∃ (j : S'.X ⟶ SK.X) (jM : S'.M ⟶ S.M),
      IsPullback j S'.f SK.f (spm σK) ∧ IsPullback (j ≫ jK) S'.f S.f (spm χ) ∧ (j ≫ jK) ≫ S.c = S'.c ≫ jM ∧
      ∀ (T : Type) [CommRing T] (s : ℂ →+* T) (u : NaiveModuliObject₃ i T), S'.pt s u ≫ jM = S.pt (s.comp χ) u) SC
    ⟨jCK, jMC ≫ jMK, pC, by rw [← hσ, ← specMap_comp_specMap_eq]; exact pC.paste_horiz pK,
      by rw [Category.assoc, cK, ← Category.assoc, cC, Category.assoc],
      fun T _ s u => by rw [← Category.assoc, ptC, ptK, ← hσ, RingHom.comp_assoc]⟩
  exact ⟨SK, jK, SC', jCK', jM', σK, hσ, pK, h1, h2, h3, h4⟩

theorem smooth_gen (hShE : ShEx) (hF : ShField) {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R]
    {s₀ : 𝓞 k →+* R} (hs : Function.Injective s₀) (hok : i.Ok s₀) (S : Sh i s₀) (χ : R →+* ℂ)
    (hχ : Function.Injective χ) (d : ℕ) (hSm : ∀ SC : Sh i (χ.comp s₀), SmoothOfRelativeDimension d SC.f) :
    ∃ r : R, r ≠ 0 ∧ ∀ (R' : Type) [CommRing R'] [Algebra R R'] (X' : SmallScheme₄) (f' : X' ⟶ Sp R') (j' : X' ⟶ S.X),
      IsUnit (algebraMap R R' r) → IsPullback j' f' S.f (spm (algebraMap R R')) → SmoothOfRelativeDimension d f' := by
  obtain ⟨SK, jK, SC, jCK, -, σK, -, pK, h1, -⟩ := exists_generic_and_complex_fibre₂ hShE hF hs hok S χ hχ
  letI : Algebra (FractionRing R) ℂ := σK.toAlgebra
  have lK := (sh_fin SK).1
  have sK := smDesc (FractionRing R) ℂ d SK.X SC.X SK.f SC.f jCK h1 lK (hSm SC)
  have l := (sh_fin S).1
  have q := (sh_fin S).2.1
  exact smSpread R (FractionRing R) d S.X SK.X S.f SK.f jK pK sK
end ComplexFibreSmooth
end MiddleDegreeVanishing.SG
end
end
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Matrix
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
def LatAt {F : Type} [Field F] [NumberField F] [IsCMField F] (c : MiddleDegreeVanishing.UnitarySimilitudeSetting F) (p q n : ℕ) (hq : 5 ≤ q)
    (hn : 10 ≤ n) : Prop := ∀ x : MiddleDegreeVanishing.GUa F,
  ∃ Λ : Submodule (𝓞 F) (UnitaryLift.EvenUnitaryIndex 2 → F), (Λ : Set (UnitaryLift.EvenUnitaryIndex 2 → F)) = MiddleDegreeVanishing.rationalAdelicLatticeSet c x ∧ Λ.FG ∧
    Submodule.span F (Λ : Set (UnitaryLift.EvenUnitaryIndex 2 → F)) = ⊤ ∧ UniformisedCompactification.UniAt Λ q ∧
    ∀ (a : GL (UnitaryLift.EvenUnitaryIndex 2) F) (r : ℕ), UniformisedCompactification.IsUni a →
      (∀ v ∈ Λ, q ^ r • (a.val *ᵥ v) ∈ Λ ∧ q ^ r • ((a⁻¹ : GL (UnitaryLift.EvenUnitaryIndex 2) F).val *ᵥ v) ∈ Λ) →
      ∃ (δ : c.D.G) (M M₁ M₂ e : ℕ) (h₁ : 0 < M₁) (h₂ : 0 < M₂), (c.eG δ).1 = (x.1)⁻¹ * MiddleDegreeVanishing.rationalToAdelicGL₆ a⁻¹ * x.1 ∧
        0 < M ∧ M * M₁ * M₂ ∣ n ^ e ∧ (∀ y ∈ c.D.Λ, M • δ • y ∈ c.D.Λ ∧ M • δ⁻¹ • y ∈ c.D.Λ) ∧
        ((principalLevel₄ c.D n q (by omega) (by omega)).full M₁ h₁).K ≤ (principalLevel₄ c.D n q (by omega) (by omega)).K ∧
        ((principalLevel₄ c.D n q (by omega) (by omega)).full M₂ h₂).K ≤ ((principalLevel₄ c.D n q (by omega) (by omega)).full M₁ h₁).K ∧
        (∀ a ∈ (principalLevel₄ c.D n q (by omega) (by omega)).K, ∀ b ∈ ((principalLevel₄ c.D n q (by omega) (by omega)).full M₁ h₁).K,
          a * b * a⁻¹ ∈ ((principalLevel₄ c.D n q (by omega) (by omega)).full M₁ h₁).K) ∧
        (∀ a ∈ (principalLevel₄ c.D n q (by omega) (by omega)).K, ∀ b ∈ ((principalLevel₄ c.D n q (by omega) (by omega)).full M₂ h₂).K,
          a * b * a⁻¹ ∈ ((principalLevel₄ c.D n q (by omega) (by omega)).full M₂ h₂).K) ∧
        (∀ a ∈ ((principalLevel₄ c.D n q (by omega) (by omega)).full M₁ h₁).K, δ⁻¹ * a * δ ∈ (principalLevel₄ c.D n q (by omega) (by omega)).K) ∧
        (∀ a ∈ ((principalLevel₄ c.D n q (by omega) (by omega)).full M₂ h₂).K,
          δ * a * δ⁻¹ ∈ ((principalLevel₄ c.D n q (by omega) (by omega)).full M₁ h₁).K) ∧
        ∀ (Δ : Type) [Group Δ] [Finite Δ] (π : (principalLevel₄ c.D n q (by omega) (by omega)).K →* Δ),
          Function.Surjective π → (∀ a, π a = 1 ↔ a.1 ∈ ((principalLevel₄ c.D n q (by omega) (by omega)).full M₂ h₂).K) →
          ¬ p ∣ Nat.card Δ
def LatLev : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : MiddleDegreeVanishing.UnitarySimilitudeSetting F) (p : ℕ), UnitaryLift.Unr F →
  p.Prime → ∃ (q : ℕ) (hq : 5 ≤ q), q.Prime ∧ q ≠ p ∧ ∀ (n : ℕ) (hn : 10 ≤ n), q ∣ n → LatAt c p q n hq hn
def ThetaHasseCompatible {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R]
    {s₀ : 𝓞 k →+* R} {S : Sh i s₀} {ω : Coc S.X} (o : HodgeBundleLieFrames₂ S ω) {l : ℕ} (cor : UniformisedCompactification.Cor l S.f ω) : Prop :=
  ∀ (ℓ : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (ρ : R →+* κ) (Z : SmallScheme₄) (h : Z ⟶ Sp κ) (b : Z ⟶ S.X)
    (s : ∀ a, Γ(Z, b ⁻¹ᵁ ω.U a)), ℓ.Prime → (ℓ : κ) = 0 → ¬ ℓ ∣ l → IsPullback b h S.f (spm ρ) →
    ω.Sec b (ℓ - 1) s → (∀ (T : Type) [CommRing T] (z : Sp T ⟶ Z) (a : ω.I) (ha : ⊤ ≤ z ⁻¹ᵁ (b ⁻¹ᵁ ω.U a))
      (φ : Γ(S.X, ω.U a) →+* T) (v : NaiveModuliObject₃ i T) (e : v.X.Lie) (gv : v.X.A ⟶ (o.u a).X.A)
      (bs : Module.Basis (Fin D.g) T e.V) (M : Matrix (Fin D.g) (Fin D.g) T), z ≫ b = spm φ ≫ (ω.aff a).fromSpec →
      (o.u a).IsNaiveObjectBaseChange₃ φ v gv → IsTangentBaseChange φ (o.d a) e gv (o.f a) bs → IsHasseMatrix₃ ℓ v.X e bs M → evalAt _ _ ha (s a) = M.det) →
    cor.Compat h b (ℓ - 1) s
def FamEx : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : MiddleDegreeVanishing.UnitarySimilitudeSetting F) (p q n : ℕ) (hq : 5 ≤ q)
  (hn : 10 ≤ n) (R : Type) [CommRing R] [IsDedekindDomain R] [CharZero R] [Algebra R ℂ] (s₀ : 𝓞 c.k →+* R)
  (S : Sh (principalLevel₄ c.D n q (by omega) (by omega)) s₀) (ω : Coc S.X) (o : HodgeBundleLieFrames₂ S ω) (XC : SmallScheme₄) (fC : XC ⟶ Sp ℂ)
  (b : XC ⟶ S.X) (u : UniformisedCompactification.Unif F fC ω b) (xj : u.J → MiddleDegreeVanishing.GUa F) (ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2),
  UnitaryLift.Unr F → p.Prime → q.Prime → q ≠ p → q ∣ n → Function.Injective s₀ → Function.Injective (algebraMap R ℂ) →
  (algebraMap R ℂ).comp s₀ = c.sC → (principalLevel₄ c.D n q (by omega) (by omega)).Ok s₀ → IsUnit (n : R) → Smooth S.f →
  IsPullback b fC S.f (spm (algebraMap R ℂ)) → MiddleDegreeVanishing.IsReps c (principalLevel₄ c.D n q (by omega) (by omega)) xj →
  (∀ j Z, UniformisedCompactification.IsNeg Z → MiddleDegreeVanishing.IsUniformisedPointOver c S (algebraMap R ℂ) Z (xj j) (u.π j Z ≫ b)) →
  (∀ j (γ : GL (UnitaryLift.EvenUnitaryIndex 2) F), γ ∈ u.Γ j ↔ γ ∈ MiddleDegreeVanishing.GUq F ∧
    ∃ k ∈ MiddleDegreeVanishing.Kof c (principalLevel₄ c.D n q (by omega) (by omega)), MiddleDegreeVanishing.rationalToAdelicGL₆ γ * (xj j).1 = (xj j).1 * k.1) →
  (∀ a j Z, UniformisedCompactification.IsNeg Z → MiddleDegreeVanishing.PhiAt c ε o a (u.π j Z ≫ b) Z (xj j) (u.φ a j Z)) →
  (∀ a j Z, UniformisedCompactification.IsNeg Z → ¬ (⊤ ≤ (u.π j Z ≫ b) ⁻¹ᵁ ω.U a) → u.φ a j Z = 0) →
  LatAt c p q n hq hn →
  ∃ (𝒞 : Type) (cf : 𝒞 → UniformisedCompactification.Cor p S.f ω),
    (∀ (j : u.J) (g : GL (UnitaryLift.EvenUnitaryIndex 2) F) (one : Bool) (T₀ : ℕ), UniformisedCompactification.IsUni g → ∃ (g' : GL (UnitaryLift.EvenUnitaryIndex 2) F) (T : ℕ) (x : 𝒞),
      UniformisedCompactification.IsUni g' ∧ UniformisedCompactification.cuspSubspace₂ g' one = UniformisedCompactification.cuspSubspace₂ g one ∧ T₀ ≤ T ∧ (cf x).Adapted u j g' one T) ∧
    ∀ x, ThetaHasseCompatible o (cf x)
end MiddleDegreeVanishing.SG
end
end
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace SmoothStageTransfer
open LocalizationAwayDedekind ComplexFibreSmooth
theorem smoothOfRelativeDimension_model (hSmU : MiddleDegreeVanishing.SmU) {F : Type} [Field F] [NumberField F] [IsCMField F] (hU : UnitaryLift.Unr F) (c : MiddleDegreeVanishing.UnitarySimilitudeSetting F)
    (i : Lev c.D) {s : 𝓞 c.k →+* ℂ} (h : s = c.sC) (S : Sh i s) : SmoothOfRelativeDimension (UniformisedCompactification.domainDim F) S.f := by
  subst h; exact hSmU F c i S hU
theorem unit_dvd {R : Type} [CommRing R] {n q : ℕ} (hn : IsUnit (n : R)) (h : q ∣ n) : IsUnit (q : R) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast h) hn

theorem stage (hSmU : MiddleDegreeVanishing.SmU) (hF : ShField) {F : Type} [Field F] [NumberField F] [IsCMField F] (hU : UnitaryLift.Unr F)
    (c : MiddleDegreeVanishing.UnitarySimilitudeSetting F) (sQ : 𝓞 c.k →+* AlgebraicClosure ℚ) (σ : AlgebraicClosure ℚ →+* ℂ) (hσ : σ.comp sQ = c.sC)
    (i : Lev c.D) (htn : i.t ∣ i.n) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDedekindDomain R) (_ : CharZero R) (ψ : R →+* AlgebraicClosure ℚ)
      (s₀ : 𝓞 c.k →+* R) (S : Sh i s₀), Function.Injective ψ ∧ ψ.comp s₀ = sQ ∧ Algebra.FiniteType ℤ R ∧ i.Ok s₀ ∧
      Function.Injective s₀ ∧ IsUnit (i.n : R) ∧ SmoothOfRelativeDimension (UniformisedCompactification.domainDim F) S.f ∧
      ∃ (SC : Sh i ((σ.comp ψ).comp s₀)) (jM : SC.M ⟶ S.M) (j : SC.X ⟶ S.X),
        IsPullback j SC.f S.f (spm (σ.comp ψ)) ∧ j ≫ S.c = SC.c ≫ jM ∧
        ∀ (T : Type) [CommRing T] (s : ℂ →+* T) (u : NaiveModuliObject₃ i T), SC.pt s u ≫ jM = S.pt (s.comp (σ.comp ψ)) u := by
  have hsQ : Function.Injective sQ := by
    have h : Function.Injective (σ.comp sQ) := by rw [hσ]; exact c.sC_inj
    exact Function.Injective.of_comp (f := σ) h
  have hn0 : (i.n : 𝓞 c.k) ≠ 0 := Nat.cast_ne_zero.2 (by have := i.hn; omega)
  have hN : (i.n : 𝓞 c.k) * c.D.dis ≠ 0 := mul_ne_zero hn0 (Hk.discriminant_ne_zero₅ c.D)
  generalize hNe : (i.n : 𝓞 c.k) * c.D.dis = N at hN
  have d₁ := away_dedekind hN
  have e₁ := awayLift_comp sQ hsQ hN
  have hψ₁ := awayLift_inj sQ hsQ hN
  generalize awayLift sQ hsQ hN = ψ₁ at e₁ hψ₁
  have z₁ : CharZero (Localization.Away N) := ψ₁.charZero
  have hs₁ : Function.Injective (algebraMap (𝓞 c.k) (Localization.Away N)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hN)
  have uN : IsUnit (algebraMap (𝓞 c.k) (Localization.Away N) N) := IsLocalization.Away.algebraMap_isUnit N
  have hmul : algebraMap (𝓞 c.k) (Localization.Away N) N =
      algebraMap (𝓞 c.k) (Localization.Away N) (i.n : 𝓞 c.k) * algebraMap (𝓞 c.k) (Localization.Away N) c.D.dis := by
    rw [← map_mul, hNe]
  rw [hmul] at uN
  have un : IsUnit (i.n : Localization.Away N) := by
    have := isUnit_of_mul_isUnit_left uN
    rwa [map_natCast] at this
  have ud := isUnit_of_mul_isUnit_right uN
  have ok₁ : i.Ok (algebraMap (𝓞 c.k) (Localization.Away N)) := ⟨un, unit_dvd un htn, ud⟩
  obtain ⟨⟨S₁⟩, hS₁⟩ := Done.shEx c.k c.D i _ _ hs₁ ok₁
  have hχ₁ : Function.Injective (σ.comp ψ₁) := σ.injective.comp hψ₁
  have hχs : (σ.comp ψ₁).comp (algebraMap (𝓞 c.k) (Localization.Away N)) = c.sC := by
    rw [RingHom.comp_assoc, e₁, hσ]
  obtain ⟨r₁, hr₁, spread⟩ := smooth_gen Done.shEx hF hs₁ ok₁ S₁ (σ.comp ψ₁) hχ₁ (UniformisedCompactification.domainDim F)
    (fun SC => smoothOfRelativeDimension_model hSmU hU c i hχs SC)
  have d₂ := away_dedekind hr₁
  have e₂ := awayLift_comp ψ₁ hψ₁ hr₁
  have hψ₂ := awayLift_inj ψ₁ hψ₁ hr₁
  generalize awayLift ψ₁ hψ₁ hr₁ = ψ₂ at e₂ hψ₂
  have z₂ : CharZero (Localization.Away r₁) := ψ₂.charZero
  have hs₂ : Function.Injective ((algebraMap _ (Localization.Away r₁)).comp
      (algebraMap (𝓞 c.k) (Localization.Away N))) := by
    rw [RingHom.coe_comp]
    exact (IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hr₁)).comp hs₁
  have un₂ : IsUnit (i.n : Localization.Away r₁) := by
    have := un.map (algebraMap _ (Localization.Away r₁))
    rwa [map_natCast] at this
  have ok₂ : i.Ok ((algebraMap _ (Localization.Away r₁)).comp (algebraMap (𝓞 c.k) (Localization.Away N))) :=
    ⟨un₂, unit_dvd un₂ htn, ud.map (algebraMap _ (Localization.Away r₁))⟩
  obtain ⟨S₂, -, j, pb, -, -⟩ := (hS₁ S₁).1 (Localization.Away r₁) (Submonoid.powers r₁)
  have sm := spread (Localization.Away r₁) S₂.X S₂.f j (IsLocalization.Away.algebraMap_isUnit r₁) pb
  obtain ⟨SK, jK, SC, jCK, jMC, σK, -, -, -, h3, h4, h5⟩ := exists_generic_and_complex_fibre₂ Done.shEx hF hs₂ ok₂ S₂ (σ.comp ψ₂) (σ.injective.comp hψ₂)
  have f₁ := away_fintype (A := 𝓞 c.k) N inferInstance
  refine ⟨Localization.Away r₁, inferInstance, d₂, z₂, ψ₂, _, S₂, hψ₂, ?_, away_fintype r₁ f₁, ok₂, hs₂, un₂, sm,
    SC, jMC, jCK ≫ jK, h3, h4, h5⟩
  rw [← RingHom.comp_assoc, e₂, e₁]
end SmoothStageTransfer
end MiddleDegreeVanishing.SG
end
end
section
open NumberField Matrix
noncomputable section
namespace MiddleDegreeVanishing.SG
def RationalLatticeProperties₂ : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : MiddleDegreeVanishing.UnitarySimilitudeSetting F), ∃ q₀ : ℕ, ∀ x : MiddleDegreeVanishing.GUa F,
  ∃ Λ : Submodule (𝓞 F) (UnitaryLift.EvenUnitaryIndex 2 → F), (Λ : Set (UnitaryLift.EvenUnitaryIndex 2 → F)) = MiddleDegreeVanishing.rationalAdelicLatticeSet c x ∧ Λ.FG ∧
    Submodule.span F (Λ : Set (UnitaryLift.EvenUnitaryIndex 2 → F)) = ⊤ ∧ (∀ q : ℕ, q.Prime → q₀ ≤ q → UniformisedCompactification.UniAt Λ q) ∧
    ∀ y ∈ c.D.Λ, ∀ N : ℕ, 0 < N → ∃ v ∈ Λ, ∃ z ∈ c.D.Λ, y = c.eV.symm ((x⁻¹ : MiddleDegreeVanishing.GUa F).1.val *ᵥ MiddleDegreeVanishing.rationalToAdelicVector₂ v) + N • z
def BoundedElementLevelPropertiesLattice : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (p q n r : ℕ) (h3 : 3 ≤ n) (h4 : 4 ≤ q) (δ : D.G),
  p.Prime → q.Prime → q ≠ p → q ∣ n → (∀ y ∈ D.Λ, q ^ r • δ • y ∈ D.Λ ∧ q ^ r • δ⁻¹ • y ∈ D.Λ) →
  ∃ (M₁ M₂ e : ℕ) (h₁ : 0 < M₁) (h₂ : 0 < M₂), q ^ r * M₁ * M₂ ∣ n ^ e ∧
    ((principalLevel₄ D n q h3 h4).full M₁ h₁).K ≤ (principalLevel₄ D n q h3 h4).K ∧
    ((principalLevel₄ D n q h3 h4).full M₂ h₂).K ≤ ((principalLevel₄ D n q h3 h4).full M₁ h₁).K ∧
    (∀ a ∈ (principalLevel₄ D n q h3 h4).K, ∀ b ∈ ((principalLevel₄ D n q h3 h4).full M₁ h₁).K, a * b * a⁻¹ ∈ ((principalLevel₄ D n q h3 h4).full M₁ h₁).K) ∧
    (∀ a ∈ (principalLevel₄ D n q h3 h4).K, ∀ b ∈ ((principalLevel₄ D n q h3 h4).full M₂ h₂).K, a * b * a⁻¹ ∈ ((principalLevel₄ D n q h3 h4).full M₂ h₂).K) ∧
    (∀ a ∈ ((principalLevel₄ D n q h3 h4).full M₁ h₁).K, δ⁻¹ * a * δ ∈ (principalLevel₄ D n q h3 h4).K) ∧
    (∀ a ∈ ((principalLevel₄ D n q h3 h4).full M₂ h₂).K, δ * a * δ⁻¹ ∈ ((principalLevel₄ D n q h3 h4).full M₁ h₁).K) ∧
    ∀ (Δ : Type) [Group Δ] [Finite Δ] (π : (principalLevel₄ D n q h3 h4).K →* Δ), Function.Surjective π →
      (∀ a, π a = 1 ↔ a.1 ∈ ((principalLevel₄ D n q h3 h4).full M₂ h₂).K) → ¬ p ∣ Nat.card Δ
end MiddleDegreeVanishing.SG
end
end
section
open NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
namespace CongruenceSubgroupPowers
variable {k : Type} [Field k] [NumberField k] (D : Dat k)
def principalCongruenceSubgroup₂ (M : ℕ) : Subgroup D.G where
  carrier := {a | (∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ) ∧ ∀ y, M • y ∈ D.Λ → a • y - y ∈ D.Λ}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => ⟨fun y => by rw [mul_smul, ha.1, hb.1], fun y hy => by
    have := D.Λ.add_mem ((ha.1 _).2 (hb.2 y hy)) (ha.2 y hy)
    rwa [smul_sub, sub_add_sub_cancel, ← mul_smul] at this⟩
  inv_mem' := fun {a} ha => ⟨fun y => by rw [← ha.1, smul_inv_smul], fun y hy => by
    rw [← ha.1, smul_sub, smul_inv_smul, ← neg_sub]; exact D.Λ.neg_mem (ha.2 y hy)⟩
variable {D}
theorem inv_nsmul {M : ℕ} (hM : 0 < M) (y : D.V) : (M : ℚ)⁻¹ • (M • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hM.ne'), one_smul]
theorem nsmul_inv {M : ℕ} (hM : 0 < M) (y : D.V) : M • ((M : ℚ)⁻¹ • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hM.ne'), one_smul]
def subOne (a : D.G) : D.V →+ D.V := DistribSMul.toAddMonoidHom D.V a - AddMonoidHom.id _
theorem subOne_apply (a : D.G) (y : D.V) : subOne a y = a • y - y := rfl
theorem of_basis {M : ℕ} (hM : 0 < M) {a : D.G} (hs : ∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ)
    (hj : ∀ j, a • ((M : ℚ)⁻¹ • D.e j) - (M : ℚ)⁻¹ • D.e j ∈ D.Λ) (y : D.V) (hy : M • y ∈ D.Λ) :
    a • y - y ∈ D.Λ := by
  obtain ⟨c, z, hz, e⟩ := D.e_span M (M • y) hM hy
  have hy' : y = ∑ j, c j • ((M : ℚ)⁻¹ • D.e j) + z := by
    have := congrArg (fun w => (M : ℚ)⁻¹ • w) e
    simp only [inv_nsmul hM, smul_add, Finset.smul_sum] at this
    rw [this]; congr 1
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  rw [← subOne_apply, hy', map_add, map_sum]
  refine D.Λ.add_mem (D.Λ.sum_mem fun j _ => ?_) (D.Λ.sub_mem ((hs z).2 hz) hz)
  rw [map_zsmul]
  exact zsmul_mem (hj j) _
theorem mem_lev {n t : ℕ} (h3 : 3 ≤ n) (h4 : 4 ≤ t) {a : D.G} :
    a ∈ (principalLevel₄ D n t h3 h4).K ↔ a ∈ principalCongruenceSubgroup₂ D n :=
  ⟨fun h => ⟨h.1, of_basis (by omega) h.1 h.2.1⟩, fun h => ⟨h.1, fun j => h.2 _ (by
    show n • ((n : ℚ)⁻¹ • D.e j) ∈ D.Λ
    rw [nsmul_inv (by omega)]; exact D.e_mem j), fun s => s.elim0⟩⟩
theorem mem_full {n t M : ℕ} (h3 : 3 ≤ n) (h4 : 4 ≤ t) (hM : 0 < M) (hd : n ∣ M) {a : D.G} :
    a ∈ ((principalLevel₄ D n t h3 h4).full M hM).K ↔ a ∈ principalCongruenceSubgroup₂ D M := by
  constructor
  · intro h
    refine ⟨h.1, of_basis hM h.1 fun j => ?_⟩
    have := h.2.2 (Fin.natAdd 0 j)
    simpa [Lev.full, principalLevel₄] using this
  · intro h
    refine ⟨h.1, fun j => h.2 _ ?_, fun s => ?_⟩
    · obtain ⟨d, rfl⟩ := hd
      show (n * d) • ((n : ℚ)⁻¹ • D.e j) ∈ _
      rw [mul_comm, mul_smul, nsmul_inv (by omega)]
      exact nsmul_mem (D.e_mem j) _
    · have e : ∀ j, ((principalLevel₄ D n t h3 h4).full M hM).x (Fin.natAdd (principalLevel₄ D n t h3 h4).r j) = (M : ℚ)⁻¹ • D.e j :=
        fun j => by
          show (Fin.append (Fin.elim0 : Fin 0 → D.V) (fun j => (M : ℚ)⁻¹ • D.e j)) (Fin.natAdd 0 j) = _
          rw [Fin.append_right]
      exact Fin.addCases (motive := fun s => a • ((principalLevel₄ D n t h3 h4).full M hM).x s -
        ((principalLevel₄ D n t h3 h4).full M hM).x s ∈ D.Λ) (fun u => u.elim0) (fun j => by
          rw [e]; exact h.2 _ (by rw [nsmul_inv hM]; exact D.e_mem j)) s
theorem principalCongruenceSubgroup_anti {m m' : ℕ} (h : m ∣ m') : principalCongruenceSubgroup₂ D m' ≤ principalCongruenceSubgroup₂ D m := fun a ha => ⟨ha.1, fun y hy => ha.2 y (by
  obtain ⟨d, rfl⟩ := h
  rw [mul_comm, mul_smul]; exact nsmul_mem hy _)⟩
theorem normal {m M : ℕ} {a b : D.G} (ha : a ∈ principalCongruenceSubgroup₂ D m) (hb : b ∈ principalCongruenceSubgroup₂ D M) :
    a * b * a⁻¹ ∈ principalCongruenceSubgroup₂ D M := by
  refine ⟨fun y => by rw [mul_smul, mul_smul, ha.1, hb.1, ← ha.1, smul_inv_smul] , fun y hy => ?_⟩
  have h1 : M • a⁻¹ • y ∈ D.Λ := by
    rw [smul_comm]
    exact ((principalCongruenceSubgroup₂ D m).inv_mem ha).1 _ |>.2 hy
  have := (ha.1 _).2 (hb.2 _ h1)
  rwa [smul_sub, smul_inv_smul, ← mul_smul, ← mul_smul] at this
theorem conj_step {q r M : ℕ} (hq : 0 < q) {δ b : D.G} (hδ : ∀ y ∈ D.Λ, q ^ r • δ • y ∈ D.Λ ∧ q ^ r • δ⁻¹ • y ∈ D.Λ)
    (hb : b ∈ principalCongruenceSubgroup₂ D (M * q ^ (2 * r))) (y : D.V) (hy : M • y ∈ D.Λ) : (δ * b * δ⁻¹) • y - y ∈ D.Λ := by
  have hQ : 0 < q ^ r := pow_pos hq r
  set w : D.V := ((q ^ r : ℕ) : ℚ)⁻¹ • δ⁻¹ • y with hw
  have hQw : q ^ r • w = δ⁻¹ • y := nsmul_inv hQ _
  have h1 : (M * q ^ (2 * r)) • w ∈ D.Λ := by
    rw [show M * q ^ (2 * r) = q ^ r * M * q ^ r by ring, mul_smul, mul_smul, hQw, smul_comm M δ⁻¹ y]
    exact (hδ _ hy).2
  have h2 := hb.2 w h1
  have e : (δ * b * δ⁻¹) • y - y = q ^ r • δ • (b • w - w) := by
    rw [smul_comm (q ^ r) δ, smul_sub, smul_comm (q ^ r) b, hQw, smul_sub, smul_smul, mul_smul, smul_inv_smul]
  rw [e]
  exact (hδ _ h2).1
theorem conj_mem {q r M : ℕ} (hq : 0 < q) {δ b : D.G}
    (hδ : ∀ y ∈ D.Λ, q ^ r • δ • y ∈ D.Λ ∧ q ^ r • δ⁻¹ • y ∈ D.Λ) (hb : b ∈ principalCongruenceSubgroup₂ D (M * q ^ (2 * r))) :
    δ * b * δ⁻¹ ∈ principalCongruenceSubgroup₂ D M := by
  have up : ∀ c ∈ principalCongruenceSubgroup₂ D (M * q ^ (2 * r)), ∀ y ∈ D.Λ, (δ * c * δ⁻¹) • y ∈ D.Λ := fun c hc y hy => by
    have := D.Λ.add_mem (conj_step hq hδ hc y (nsmul_mem hy M)) hy
    rwa [sub_add_cancel] at this
  refine ⟨fun y => ⟨fun h => ?_, up b hb y⟩, conj_step hq hδ hb⟩
  have := up _ ((principalCongruenceSubgroup₂ D _).inv_mem hb) _ h
  rwa [← mul_smul, show δ * b⁻¹ * δ⁻¹ * (δ * b * δ⁻¹) = 1 by group, one_smul] at this
theorem pow_mem {q m : ℕ} (hqm : q ∣ m) {a : D.G} (ha : a ∈ principalCongruenceSubgroup₂ D m) : a ^ q ∈ principalCongruenceSubgroup₂ D (q * m) := by
  refine ⟨((principalCongruenceSubgroup₂ D m).pow_mem ha q).1, fun y hy => ?_⟩
  obtain ⟨m', rfl⟩ := hqm
  set S : D.V := ∑ i ∈ Finset.range q, a ^ i • y with hS
  have e : a ^ q • y - y = a • S - S := by
    rw [hS, Finset.smul_sum, ← Finset.sum_sub_distrib]
    have := Finset.sum_range_sub (fun i => a ^ i • y) q
    simp only [pow_zero, one_smul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by rw [pow_succ', mul_smul]
  have h1 : ∀ A z : D.V, (q * m') • A = (q * m') • z + m' • (q • A - q • z) := fun A z => by
    rw [smul_sub, smul_smul, smul_smul, mul_comm m' q, add_sub_cancel]
  have h2 : (q * m') • S = (q * (q * m')) • y + ∑ i ∈ Finset.range q, m' • (a ^ i • q • y - q • y) := by
    rw [hS, Finset.smul_sum, Finset.sum_congr rfl fun i _ => by
      rw [h1 (a ^ i • y) y, smul_comm q (a ^ i) y], Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_smul]
  have h3 : (q * m') • S ∈ D.Λ := by
    rw [h2]
    refine D.Λ.add_mem hy (D.Λ.sum_mem fun i _ => nsmul_mem (((principalCongruenceSubgroup₂ D _).pow_mem ha i).2 _ ?_) _)
    rwa [smul_smul, mul_comm]
  rw [e]
  exact ha.2 S h3
theorem pow_pow_mem {q n : ℕ} (hq : q ∣ n) {a : D.G} (ha : a ∈ principalCongruenceSubgroup₂ D n) (s : ℕ) :
    a ^ (q ^ s) ∈ principalCongruenceSubgroup₂ D (n * q ^ s) := by
  induction s with
  | zero => simpa using ha
  | succ s ih =>
    rw [pow_succ q s, pow_mul, show n * (q ^ s * q) = q * (n * q ^ s) by ring]
    exact pow_mem (hq.mul_right _) ih
end CongruenceSubgroupPowers
open CongruenceSubgroupPowers in
theorem boundedElementLevelPropertiesLattice_holds : BoundedElementLevelPropertiesLattice := by
  intro k _ _ D p q n r h3 h4 δ hp hq hqp hqn hδ
  have hn : 0 < n := by omega
  have hq0 : 0 < q := by omega
  have hM₁ : 0 < n * q ^ (2 * r) := by positivity
  have hM₂ : 0 < n * q ^ (4 * r) := by positivity
  have hd₁ : n ∣ n * q ^ (2 * r) := Dvd.intro _ rfl
  have hd₂ : n ∣ n * q ^ (4 * r) := Dvd.intro _ rfl
  have hδ' : ∀ y ∈ D.Λ, q ^ r • δ⁻¹ • y ∈ D.Λ ∧ q ^ r • δ⁻¹⁻¹ • y ∈ D.Λ := fun y hy => by
    rw [inv_inv]; exact (hδ y hy).symm
  have e₂ : n * q ^ (4 * r) = n * q ^ (2 * r) * q ^ (2 * r) := by ring
  refine ⟨n * q ^ (2 * r), n * q ^ (4 * r), 2 + 7 * r, hM₁, hM₂, ?_, fun a ha => ?_, fun a ha => ?_, fun a ha b hb => ?_,
    fun a ha b hb => ?_, fun a ha => ?_, fun a ha => ?_, ?_⟩
  · rw [show q ^ r * (n * q ^ (2 * r)) * (n * q ^ (4 * r)) = n ^ 2 * q ^ (7 * r) by ring, pow_add]
    exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hqn _)
  · rw [mem_full h3 h4 hM₁ hd₁] at ha
    exact (mem_lev h3 h4).2 (principalCongruenceSubgroup_anti hd₁ ha)
  · rw [mem_full h3 h4 hM₂ hd₂] at ha
    exact (mem_full h3 h4 hM₁ hd₁).2 (principalCongruenceSubgroup_anti ⟨q ^ (2 * r), e₂⟩ ha)
  · rw [mem_lev h3 h4] at ha
    rw [mem_full h3 h4 hM₁ hd₁] at hb ⊢
    exact normal ha hb
  · rw [mem_lev h3 h4] at ha
    rw [mem_full h3 h4 hM₂ hd₂] at hb ⊢
    exact normal ha hb
  · rw [mem_full h3 h4 hM₁ hd₁] at ha
    have := conj_mem hq0 hδ' ha
    rw [inv_inv] at this
    exact (mem_lev h3 h4).2 this
  · rw [mem_full h3 h4 hM₂ hd₂, e₂] at ha
    exact (mem_full h3 h4 hM₁ hd₁).2 (conj_mem hq0 hδ ha)
  · intro Δ _ _ π hπ hk hpΔ
    have : Fact q.Prime := ⟨hq⟩
    have hG : IsPGroup q Δ := fun d => by
      obtain ⟨a, rfl⟩ := hπ d
      refine ⟨4 * r, ?_⟩
      rw [← map_pow, hk]
      exact (mem_full h3 h4 hM₂ hd₂).2 (pow_pow_mem hqn ((mem_lev h3 h4).1 a.2) _)
    obtain ⟨s, hs⟩ := IsPGroup.iff_card.1 hG
    rw [hs] at hpΔ
    exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow hpΔ)).symm
end MiddleDegreeVanishing.SG
end
end
section
open NumberField Matrix
noncomputable section
namespace MiddleDegreeVanishing.SG
namespace LatticeDenominatorBound
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem bound (c : MiddleDegreeVanishing.UnitarySimilitudeSetting F) (x : MiddleDegreeVanishing.GUa F) (Λ : Submodule (𝓞 F) (UnitaryLift.EvenUnitaryIndex 2 → F))
    (hΛ : (Λ : Set (UnitaryLift.EvenUnitaryIndex 2 → F)) = MiddleDegreeVanishing.rationalAdelicLatticeSet c x)
    (hdn : ∀ y ∈ c.D.Λ, ∀ N : ℕ, 0 < N → ∃ v ∈ Λ, ∃ z ∈ c.D.Λ,
      y = c.eV.symm ((x⁻¹ : MiddleDegreeVanishing.GUa F).1.val *ᵥ MiddleDegreeVanishing.rationalToAdelicVector₂ v) + N • z)
    (b : GL (UnitaryLift.EvenUnitaryIndex 2) F) (d : c.D.G) (hd : (c.eG d).1 = (x.1)⁻¹ * MiddleDegreeVanishing.rationalToAdelicGL₆ b * x.1) (N : ℕ)
    (hN : ∀ v ∈ Λ, N • (b.val *ᵥ v) ∈ Λ) (y : c.D.V) (hy : y ∈ c.D.Λ) : N • d • y ∈ c.D.Λ := by
  obtain ⟨K, hK, hKΛ⟩ := c.D.G_commensurable d
  obtain ⟨v, hv, z, hz, e⟩ := hdn y hy K hK
  have hmem : c.eV.symm ((x⁻¹ : MiddleDegreeVanishing.GUa F).1.val *ᵥ MiddleDegreeVanishing.rationalToAdelicVector₂ (N • (b.val *ᵥ v))) ∈ c.D.Λ := by
    have : N • (b.val *ᵥ v) ∈ (Λ : Set (UnitaryLift.EvenUnitaryIndex 2 → F)) := hN v hv
    rw [hΛ] at this
    exact this
  have e1 : N • d • c.eV.symm ((x⁻¹ : MiddleDegreeVanishing.GUa F).1.val *ᵥ MiddleDegreeVanishing.rationalToAdelicVector₂ v) =
      c.eV.symm ((x⁻¹ : MiddleDegreeVanishing.GUa F).1.val *ᵥ MiddleDegreeVanishing.rationalToAdelicVector₂ (N • (b.val *ᵥ v))) := by
    apply c.eV.injective
    have hr : MiddleDegreeVanishing.rationalToAdelicVector₂ (N • (b.val *ᵥ v)) = N • ((MiddleDegreeVanishing.rationalToAdelicGL₆ b).val *ᵥ MiddleDegreeVanishing.rationalToAdelicVector₂ v) := by
      rw [MiddleDegreeVanishing.UniformisationExists₃.rat_mulVec]; funext i; simp [MiddleDegreeVanishing.rationalToAdelicVector₂]
    have hx : x.1.val * (x.1)⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [map_nsmul, c.groupEquiv_smul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hd, hr, mulVec_smul]
    congr 1
    rw [Units.val_mul, Units.val_mul, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc]
    show _ = (x.1)⁻¹.val *ᵥ _
    rw [show (x⁻¹ : MiddleDegreeVanishing.GUa F).1 = (x.1)⁻¹ from rfl, hx, Matrix.mul_one, mulVec_mulVec]
  rw [e, smul_add, smul_add, e1, smul_comm d K z]
  exact c.D.Λ.add_mem hmem (nsmul_mem (hKΛ z hz) _)
end LatticeDenominatorBound
open LatticeDenominatorBound in
theorem latLev_of (hA : RationalLatticeProperties₂) (hB : BoundedElementLevelPropertiesLattice) : LatLev := by
  intro F _ _ _ c p _ hp
  obtain ⟨q₀, hq₀⟩ := hA F c
  obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (q₀ + p + 6)
  refine ⟨q, by omega, hq, by omega, fun n hn hqn x => ?_⟩
  obtain ⟨Λ, hΛ, hfg, hsp, hun, hdn⟩ := hq₀ x
  refine ⟨Λ, hΛ, hfg, hsp, hun q hq (by omega), fun a r ha hb => ?_⟩
  have hU : a⁻¹ ∈ MiddleDegreeVanishing.GUq F := (MiddleDegreeVanishing.GUq F).inv_mem ⟨1, one_pos, by rw [Rat.cast_one, one_smul]; exact ha⟩
  have hm : (x.1)⁻¹ * MiddleDegreeVanishing.rationalToAdelicGL₆ a⁻¹ * x.1 ∈ MiddleDegreeVanishing.GUa F :=
    (MiddleDegreeVanishing.GUa F).mul_mem ((MiddleDegreeVanishing.GUa F).mul_mem ((MiddleDegreeVanishing.GUa F).inv_mem x.2) (MiddleDegreeVanishing.NegativeFrameRationalAction.rat_mem ⟨a⁻¹, hU⟩)) x.2
  obtain ⟨δ, hd⟩ : ∃ δ : c.D.G, (c.eG δ).1 = (x.1)⁻¹ * MiddleDegreeVanishing.rationalToAdelicGL₆ a⁻¹ * x.1 :=
    ⟨c.eG.symm ⟨_, hm⟩, by rw [MulEquiv.apply_symm_apply]⟩
  have hd' : (c.eG δ⁻¹).1 = (x.1)⁻¹ * MiddleDegreeVanishing.rationalToAdelicGL₆ a * x.1 := by
    have hr : MiddleDegreeVanishing.rationalToAdelicGL₆ a⁻¹ = (MiddleDegreeVanishing.rationalToAdelicGL₆ a)⁻¹ := map_inv _ _
    rw [map_inv, Subgroup.coe_inv, hd, hr]; group
  have hbd : ∀ y ∈ c.D.Λ, q ^ r • δ • y ∈ c.D.Λ ∧ q ^ r • δ⁻¹ • y ∈ c.D.Λ := fun y hy =>
    ⟨bound c x Λ hΛ hdn a⁻¹ δ hd _ (fun v hv => (hb v hv).2) y hy,
      bound c x Λ hΛ hdn a δ⁻¹ hd' _ (fun v hv => (hb v hv).1) y hy⟩
  obtain ⟨M₁, M₂, e, h₁, h₂, hdiv, c1, c2, c3, c4, c5, c6, c7⟩ :=
    hB c.k c.D p q n r (by omega) (by omega) δ hp hq (by omega) hqn hbd
  exact ⟨δ, q ^ r, M₁, M₂, e, h₁, h₂, hd, pow_pos hq.pos r, hdiv, hbd, c1, c2, c3, c4, c5, c6, c7⟩
end MiddleDegreeVanishing.SG
end
end
