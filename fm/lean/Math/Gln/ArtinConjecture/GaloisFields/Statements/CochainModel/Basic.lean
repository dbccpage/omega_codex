import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.DeRhamHypotheses
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} (D : Datum B)
abbrev ComplexLieAlgebraCoordinates : Type := (D.K →+* ℂ) → Matrix (Fin D.N) (Fin D.N) ℂ
def cj (ι : D.K →+* ℂ) : D.K →+* ℂ := (starRingEnd ℂ).comp ι
def Phi (j : DworkFamily.St.Qb →+* ℂ) (ι : D.K →+* ℂ) : Prop := ∀ x : D.K, (x : DworkFamily.St.Qb) ∈ B.E → ι x = j x
def ext (ι : D.K →+* ℂ) : (InfinitePlace.mk ι).Completion →+* ℂ :=
  if (InfinitePlace.mk ι).embedding = ι then InfinitePlace.Completion.extensionEmbedding (InfinitePlace.mk ι)
  else (starRingEnd ℂ).comp (InfinitePlace.Completion.extensionEmbedding (InfinitePlace.mk ι))
def twistedInfiniteCoordinate (j : DworkFamily.St.Qb →+* ℂ) (ι : D.K →+* ℂ) (h : RamanujanSelberg.G D.K D.N) : GL (Fin D.N) ℂ :=
  if Phi D j ι then Matrix.GeneralLinearGroup.map
      ((ext D ι).comp ((Pi.evalRingHom _ (InfinitePlace.mk ι)).comp (RingHom.fst _ _))) h
  else inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map
      ((ext D ι).comp ((Pi.evalRingHom _ (InfinitePlace.mk ι)).comp (RingHom.fst _ _))) h)
def InUnitaryCompactSubgroup (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) : Prop :=
  ∀ ι, k (cj D ι) = k ι ∧ (k ι : Matrix (Fin D.N) (Fin D.N) ℂ) ∈ Matrix.unitaryGroup (Fin D.N) ℂ
def IsInfK (j : DworkFamily.St.Qb →+* ℂ) (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (h : RamanujanSelberg.G D.K D.N) : Prop :=
  (∀ a b, (h.val a b).2 = if a = b then 1 else 0) ∧ ∀ ι, twistedInfiniteCoordinate D j ι h = k ι
def ad (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (X : ComplexLieAlgebraCoordinates D) : ComplexLieAlgebraCoordinates D :=
  fun ι => (k ι : Matrix (Fin D.N) (Fin D.N) ℂ) * X ι * (((k ι)⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ)
def IsArchimedeanExtension (j : DworkFamily.St.Qb →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin D.N) D.K) V) (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) : Prop :=
  (∀ γ, σ γ = ρi (fun ι => if Phi D j ι then Matrix.GeneralLinearGroup.map ι γ
      else inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map ι γ))) ∧
  ∀ v : V, ∀ ℓ : Module.Dual ℂ V, ∃ P : MvPolynomial ((D.K →+* ℂ) × Fin D.N × Fin D.N) ℂ, ∃ m : ℕ,
    ∀ k, ℓ (ρi k v) = MvPolynomial.eval (fun x => ((k x.1 : Matrix (Fin D.N) (Fin D.N) ℂ) x.2.1 x.2.2)) P /
      ∏ ι, ((k ι : Matrix (Fin D.N) (Fin D.N) ℂ).det) ^ m
def Coch (j : DworkFamily.St.Qb →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (U : Subgroup (FiniteAdelicGL₁₁ D)) (φ : RamanujanSelberg.G D.K D.N → ℂ) (i : ℕ) :
    Submodule ℂ (ComplexLieAlgebraCoordinates D [⋀^Fin i]→ₗ[ℂ] (RamanujanSelberg.G D.K D.N → V)) where
  carrier := {ω | (∀ X : Fin i → ComplexLieAlgebraCoordinates D, (∃ m, ∀ ι, X m (cj D ι) = X m ι) → ω X = 0) ∧
    (∀ X (ℓ : Module.Dual ℂ V), (fun x => ℓ (ω X x)) ∈ SatakeSpan φ) ∧
    (∀ X, ∀ u ∈ U, ∀ h x, IsFinPartA D u h → ω X (x * h) = ω X x) ∧
    (∀ k, InUnitaryCompactSubgroup D k → ∀ h, IsInfK D j k h → ∀ X x, ω (fun m => ad D k (X m)) x = ρi k (ω X (x * h)))}
  add_mem' {a b} ha hb := by
    refine ⟨fun X hX => by simp [ha.1 X hX, hb.1 X hX], fun X ℓ => ?_, fun X u hu h x hh => by
      simp [ha.2.2.1 X u hu h x hh, hb.2.2.1 X u hu h x hh], fun k hk h hh X x => by
      simp [ha.2.2.2 k hk h hh X x, hb.2.2.2 k hk h hh X x]⟩
    have := (SatakeSpan φ).add_mem (ha.2.1 X ℓ) (hb.2.1 X ℓ)
    convert this using 1; funext x; simp
  zero_mem' := ⟨fun _ _ => rfl, fun X ℓ => by convert (SatakeSpan φ).zero_mem using 1; funext x; simp,
    fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => by simp⟩
  smul_mem' c a ha := by
    refine ⟨fun X hX => by simp [ha.1 X hX], fun X ℓ => ?_, fun X u hu h x hh => by
      simp [ha.2.2.1 X u hu h x hh], fun k hk h hh X x => by simp [ha.2.2.2 k hk h hh X x]⟩
    have := (SatakeSpan φ).smul_mem c (ha.2.1 X ℓ)
    convert this using 1; funext x; simp
end ArtinGalois.HarmonicFormComparison
