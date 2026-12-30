import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.Basic
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeCohomologyComparison
open ArtinGalois.Fam
open DworkFamily.St (Ql)
open NumberField IsDedekindDomain

theorem pow_semi {R S : Type} [Field R] [Field S] {τ : R →+* S} {X Y : Type} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module S Y] (E : X →ₛₗ[τ] Y) (Ap : X →ₗ[R] X) (A : Y →ₗ[S] Y)
    (hA : ∀ z, A (E z) = E (Ap z)) (s : R) (k : ℕ) (z : X) :
    ((A - τ s • 1) ^ k) (E z) = E (((Ap - s • 1) ^ k) z) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have h1 : (A - τ s • 1) (E z) = E ((Ap - s • 1) z) := by
      simp [hA, map_sub, LinearMap.map_smulₛₗ]
    rw [pow_succ, Module.End.mul_apply, h1, ih, pow_succ, Module.End.mul_apply]

theorem pow_mat {L X : Type} [Field L] [AddCommGroup X] [Module L X] {r : ℕ} (M : Matrix (Fin r) (Fin r) L)
    (Z : Submodule L (Fin r → L)) (g : (Fin r → L) →ₗ[L] X) (Ap : X →ₗ[L] X)
    (hZ : ∀ x ∈ Z, M *ᵥ x ∈ Z ∧ g (M *ᵥ x) = Ap (g x)) (s : L) (k : ℕ) :
    ∀ x ∈ Z, (M - s • (1 : Matrix (Fin r) (Fin r) L)) ^ k *ᵥ x ∈ Z ∧
      g ((M - s • (1 : Matrix (Fin r) (Fin r) L)) ^ k *ᵥ x) = ((Ap - s • 1) ^ k) (g x) := by
  induction k with
  | zero => intro x hx; simp [hx]
  | succ k ih =>
    intro x hx
    obtain ⟨h1, h2⟩ := ih x hx
    set y := (M - s • (1 : Matrix (Fin r) (Fin r) L)) ^ k *ᵥ x
    have hy : (M - s • (1 : Matrix (Fin r) (Fin r) L)) ^ (k + 1) *ᵥ x = M *ᵥ y - s • y := by
      rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.sub_mulVec]
      simp [Matrix.smul_mulVec]
      rw [← Matrix.mulVec_mulVec]
    obtain ⟨h3, h4⟩ := hZ y h1
    refine ⟨?_, ?_⟩
    · rw [hy]; exact Z.sub_mem h3 (Z.smul_mem s h1)
    · rw [hy, map_sub, map_smul, h4, h2, pow_succ', Module.End.mul_apply]
      simp

theorem ev_zero {B : Base} (D : Datum B) (w : RamanujanSelberg.Pl D.K) (a : Multiset ℂ) : ArtinGalois.CohomologicalHeckeSystems.ev D w 0 a = 1 := by
  simp [ArtinGalois.CohomologicalHeckeSystems.ev, Multiset.esymm]

theorem loc_zero {B : Base} (D : Datum B) (w : RamanujanSelberg.Pl D.K) (ϖ : (w.adicCompletion D.K)ˣ) (t : FiniteAdelicGL₁₁ D)
    (ht : ArtinGalois.CohomologicalHeckeSystems.IsLoc D w 0 ϖ t) : t = 1 := by
  ext a b w'
  have := ht a b w'
  simp only [ArtinGalois.CohomologicalHeckeSystems.comp] at this
  rw [this]
  by_cases hab : a = b
  · subst hab; simp; rfl
  · simp [hab, Matrix.one_apply_ne hab]; rfl

end ArtinGaloisProofs.HeckeCohomologyComparison
