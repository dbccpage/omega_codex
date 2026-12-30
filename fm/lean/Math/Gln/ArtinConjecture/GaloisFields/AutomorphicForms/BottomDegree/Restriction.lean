import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.ClassMap
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BottomDegree.CharacterisingProperty
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.BottomDegreeCharacterisation
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs

def CochainHeckeStability : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B), IsGalois D.F D.K →
  ∀ (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin D.N) D.K) V) (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V),
    ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N), Lev D U Uw S → Sph f.φ → UnitaryTraceFormula.RegAlg f → IsInv (D := D) (hn ▸ f.φ) →
  (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → (∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) →
  ∀ (t : FiniteAdelicGL₁₁ D) (i : ℕ) (ω ω' : Alt D V i), ω ∈ Coch D j ρi U (hn ▸ f.φ) i → IsHeckeImageCochain D U t ω ω' →
    ω' ∈ Coch D j ρi U (hn ▸ f.φ) i

def ResGam' : Prop := ∀ {B : Base} (D : Datum B), IsGalois D.F D.K → ∀ (j : DworkFamily.St.Qb →+* ℂ) (U : Subgroup (FiniteAdelicGL₁₁ D)) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V) (g : DworkFamily.St.AbsGaloisRat) α Ah J ψ,
  IsGamDat D U σ g α Ah J ψ → ∀ gK a, IsGamA D g gK Ah a →
  ∃ ε : ℂ, ∀ (k : ℕ) (ω : Alt D V (D.β + k)) (t : Fin k → T0 D),
    res D j k (GaloisActionOnCochains D (D.β + k) gK (AhA D g a) J ω) t =
      ε • fun x => J (res D j k ω (fun m => GaloisActionOnTorusAlgebra D gK (t m)) (AhA D g a x))

section
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]

theorem res1_eq (ω : Alt D V (D.β + 1)) (t : T0 D) :
    res D j 1 ω (fun _ => t) = ω (Function.update (Fin.snoc (positiveRootVector D j) 0) (Fin.last D.β) (dg D t)) := by
  rw [Fin.update_snoc_last]
  unfold res
  rw [Fin.append_right_eq_snoc]

theorem torusDiagonal_add (t s : T0 D) : dg D (t + s) = dg D t + dg D s := by
  funext ι; simp [dg, Matrix.diagonal_add]

theorem torusDiagonal_smul (c : ℂ) (t : T0 D) : dg D (c • t) = c • dg D t := by
  funext ι; simp [dg, Matrix.diagonal_smul]

def r0 : Alt D V D.β →ₗ[ℂ] (RamanujanSelberg.G D.K D.N → V) where
  toFun ω := res D j 0 ω Fin.elim0
  map_add' a b := rfl
  map_smul' c a := rfl

def r1 : Alt D V (D.β + 1) →ₗ[ℂ] T0 D →ₗ[ℂ] (RamanujanSelberg.G D.K D.N → V) where
  toFun ω :=
    { toFun := fun t => res D j 1 ω (fun _ => t)
      map_add' := fun t s => by simp only [res1_eq, torusDiagonal_add, AlternatingMap.map_update_add]
      map_smul' := fun c t => by simp only [res1_eq, torusDiagonal_smul, AlternatingMap.map_update_smul, RingHom.id_apply] }
  map_add' a b := rfl
  map_smul' c a := rfl

theorem r0_apply (ω : Alt D V D.β) : r0 D j (V := V) ω = res D j 0 ω Fin.elim0 := rfl
theorem r1_apply (ω : Alt D V (D.β + 1)) (t : T0 D) : r1 D j (V := V) ω t = res D j 1 ω (fun _ => t) := rfl
end

instance (B : Base) (D : Datum B) : FiniteDimensional ℂ (T0 D) := inferInstance

end ArtinGaloisProofs.BottomDegreeCharacterisation
