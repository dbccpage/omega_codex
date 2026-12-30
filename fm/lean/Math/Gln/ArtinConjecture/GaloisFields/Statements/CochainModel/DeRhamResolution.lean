import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.RootVectors
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)
abbrev EmbeddingsInPhi : Type := {ι : D.K →+* ℂ // Phi D j ι}
abbrev RealLieAlgebraCoordinates : Type := EmbeddingsInPhi D j → Fin D.N → Fin D.N → ℂ
def rl (Y : RealLieAlgebraCoordinates D j) : ComplexLieAlgebraCoordinates D := fun ι => if h : Phi D j ι then Matrix.of (Y ⟨ι, h⟩)
  else if h' : Phi D j (cj D ι) then -(Matrix.of (Y ⟨cj D ι, h'⟩))ᴴ else 0
def IsInfM (m : (D.K →+* ℂ) → Matrix (Fin D.N) (Fin D.N) ℂ) (h : RamanujanSelberg.G D.K D.N) : Prop :=
  (∀ a b, (h.val a b).2 = if a = b then 1 else 0) ∧ ∀ ι, (twistedInfiniteCoordinate D j ι h : Matrix (Fin D.N) (Fin D.N) ℂ) = m ι
def ex (Y : RealLieAlgebraCoordinates D j) : RamanujanSelberg.G D.K D.N := Classical.epsilon (IsInfM D j (fun ι => NormedSpace.exp (rl D j Y ι)))
def IsSmoothAtInfinity₂ (F : RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  ∀ x, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : RealLieAlgebraCoordinates D j => F (x * ex D j Y))
def rightDerivative₃ (F : RamanujanSelberg.G D.K D.N → ℂ) (Y : RealLieAlgebraCoordinates D j) (x : RamanujanSelberg.G D.K D.N) : ℂ :=
  fderiv ℝ (fun Y' : RealLieAlgebraCoordinates D j => F (x * ex D j Y')) 0 Y
def Y1 (Z : ComplexLieAlgebraCoordinates D) : RealLieAlgebraCoordinates D j := fun ι a b => ((Z ι.1 - (Z (cj D ι.1))ᴴ) a b) / 2
def Y2 (Z : ComplexLieAlgebraCoordinates D) : RealLieAlgebraCoordinates D j := fun ι a b => ((Z ι.1 + (Z (cj D ι.1))ᴴ) a b) / (2 * Complex.I)
def dC (F : RamanujanSelberg.G D.K D.N → ℂ) (Z : ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) : ℂ :=
  rightDerivative₃ D j F (Y1 D j Z) x + Complex.I * rightDerivative₃ D j F (Y2 D j Z) x
def complexLieBracket (X Y : ComplexLieAlgebraCoordinates D) : ComplexLieAlgebraCoordinates D := fun ι => X ι * Y ι - Y ι * X ι
end ArtinGalois.HarmonicFormComparison

namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)
def chevalleyEilenbergPairTerm {V : Type} [AddCommGroup V] [Module ℂ V] : (k : ℕ) → Alt D V k → (Fin (k + 1) → ComplexLieAlgebraCoordinates D) → RamanujanSelberg.G D.K D.N → V
  | 0, _, _, _ => 0
  | k' + 1, ω, X, x => ∑ i : Fin (k' + 2), ∑ m : Fin (k' + 2), if i < m then
      ((-1 : ℂ) ^ ((i : ℕ) + (m : ℕ))) • ω (Fin.cons (complexLieBracket D (X i) (X m))
        (Fin.removeNth ⟨(m : ℕ) - 1, by have := m.isLt; omega⟩ (Fin.removeNth i X))) x else 0
def eU (A : Matrix (Fin D.N) (Fin D.N) ℂ) : GL (Fin D.N) ℂ :=
  Classical.epsilon (fun u : GL (Fin D.N) ℂ => (u : Matrix (Fin D.N) (Fin D.N) ℂ) = NormedSpace.exp A)
def dRho {V : Type} [AddCommGroup V] [Module ℂ V] (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V)
    (Z : ComplexLieAlgebraCoordinates D) (w : V) (ℓ : Module.Dual ℂ V) : ℂ :=
  deriv (fun s : ℂ => ℓ (ρi (fun ι => eU D (s • Z ι)) w)) 0
def diagonalChevalleyEilenbergValue {V : Type} [AddCommGroup V] [Module ℂ V] (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V)
    (k : ℕ) (ω : Alt D V k) (X : Fin (k + 1) → ComplexLieAlgebraCoordinates D) (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) : ℂ :=
  (∑ i : Fin (k + 1), (-1 : ℂ) ^ (i : ℕ) * (dC D j (fun y => ℓ (ω (Fin.removeNth i X) y)) (X i) x +
      dRho D ρi (X i) (ω (Fin.removeNth i X) x) ℓ)) + ℓ (chevalleyEilenbergPairTerm D k ω X x)
def Om {V : Type} [AddCommGroup V] [Module ℂ V] (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V)
    (U : Subgroup (FiniteAdelicGL₁₁ D)) (k : ℕ) : Submodule ℂ (Alt D V k) where
  carrier := {ω | (∀ X : Fin k → ComplexLieAlgebraCoordinates D, (∃ m, ∀ ι, X m (cj D ι) = X m ι) → ω X = 0) ∧
    (∀ X (ℓ : Module.Dual ℂ V), IsSmoothAtInfinity₂ D j (fun x => ℓ (ω X x))) ∧
    (∀ X, ∀ u ∈ U, ∀ h x, IsFinPartA D u h → ω X (x * h) = ω X x) ∧
    (∀ κ, InUnitaryCompactSubgroup D κ → ∀ h, IsInfK D j κ h → ∀ X x, ω (fun m => ad D κ (X m)) x = ρi κ (ω X (x * h)))}
  add_mem' {a b} ha hb := by
    refine ⟨fun X hX => by simp [ha.1 X hX, hb.1 X hX], fun X ℓ x => ?_, fun X u hu h x hh => by
      simp [ha.2.2.1 X u hu h x hh, hb.2.2.1 X u hu h x hh], fun κ hk h hh X x => by
      simp [ha.2.2.2 κ hk h hh X x, hb.2.2.2 κ hk h hh X x]⟩
    have := (ha.2.1 X ℓ x).add (hb.2.1 X ℓ x)
    convert this using 1; funext Y; simp
  zero_mem' := ⟨fun _ _ => rfl, fun X ℓ x => by simpa using (contDiff_const (c := (0 : ℂ))),
    fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => by simp⟩
  smul_mem' c a ha := by
    refine ⟨fun X hX => by simp [ha.1 X hX], fun X ℓ x => ?_, fun X u hu h x hh => by
      simp [ha.2.2.1 X u hu h x hh], fun κ hk h hh X x => by simp [ha.2.2.2 κ hk h hh X x]⟩
    have := (ha.2.1 X ℓ x).const_smul c
    convert this using 1; funext Y; simp
def rationalPointsToAdelic : GL (Fin D.N) D.K →* RamanujanSelberg.G D.K D.N := Matrix.GeneralLinearGroup.map (algebraMap D.K (AdeleRing (𝓞 D.K) D.K))
def adelicFinitePart : RamanujanSelberg.G D.K D.N →* FiniteAdelicGL₁₁ D := Matrix.GeneralLinearGroup.map (RingHom.snd _ _)
def RationalLeftTranslation {V : Type} [AddCommGroup V] [Module ℂ V] (k : ℕ) (γ : GL (Fin D.N) D.K) : Alt D V k →ₗ[ℂ] Alt D V k where
  toFun ω := (LinearMap.funLeft ℂ V (fun x : RamanujanSelberg.G D.K D.N => (rationalPointsToAdelic D γ)⁻¹ * x)).compAlternatingMap ω
  map_add' a b := by ext; simp
  map_smul' c a := by ext; simp
def IsAug {V : Type} [AddCommGroup V] [Module ℂ V] (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V)
    (U : Subgroup (FiniteAdelicGL₁₁ D)) (aug : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U → Alt D V 0) : Prop :=
  ∀ f X x, aug f X x = ρi (fun ι => twistedInfiniteCoordinate D j ι x)⁻¹ ((f : FiniteAdelicGL₁₁ D → V) (adelicFinitePart D x))
end ArtinGalois.HarmonicFormComparison

namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)
def DifferentialFormsRep {V : Type} [AddCommGroup V] [Module ℂ V] (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V)
    (U : Subgroup (FiniteAdelicGL₁₁ D)) (k : ℕ) :
    @Representation ℂ (GL (Fin D.N) D.K) (Om D j ρi U k) _ _ AddCommGroup.toAddCommMonoid _ where
  toFun γ := (RationalLeftTranslation D k γ).restrict (p := Om D j ρi U k) (q := Om D j ρi U k) (fun ω hω => by
    refine ⟨fun X hX => ?_, fun X ℓ x => ?_, fun X u hu h x hh => ?_, fun κ hk h hh X x => ?_⟩
    · funext x; simp [RationalLeftTranslation, hω.1 X hX]
    · simpa [RationalLeftTranslation, mul_assoc] using hω.2.1 X ℓ ((rationalPointsToAdelic D γ)⁻¹ * x)
    · simp only [RationalLeftTranslation, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.compAlternatingMap_apply, LinearMap.funLeft_apply]
      rw [← mul_assoc]; exact hω.2.2.1 X u hu h _ hh
    · simp only [RationalLeftTranslation, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.compAlternatingMap_apply, LinearMap.funLeft_apply]
      rw [← mul_assoc]; exact hω.2.2.2 κ hk h hh X _)
  map_one' := LinearMap.ext fun ω => Subtype.ext (by ext X x; simp [RationalLeftTranslation])
  map_mul' γ γ' := LinearMap.ext fun ω => Subtype.ext (by ext X x; simp [RationalLeftTranslation, mul_assoc])
end ArtinGalois.HarmonicFormComparison
