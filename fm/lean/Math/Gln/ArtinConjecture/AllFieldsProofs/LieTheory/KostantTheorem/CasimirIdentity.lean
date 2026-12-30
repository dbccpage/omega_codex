import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.CasimirIdentityStatement
import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.AbstractCasimirIdentity
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsLemmas.KostantCasimirIdentity
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosA ArtinAllFieldsProofs.P3_11.KosM

variable {V : Type} [AddCommGroup V] [Module ℂ V] {d : ℕ}

def epsL (j : Fin d) : Module.End ℂ (Finset (Fin d) → V) where
  toFun := eps j
  map_add' := fun p q => by
    funext S
    by_cases h : j ∈ S <;> simp [eps, h, smul_add]
  map_smul' := fun c p => by
    funext S
    by_cases h : j ∈ S <;> simp [eps, h, smul_comm (sgn j S) c]

def contractionEnd (j : Fin d) : Module.End ℂ (Finset (Fin d) → V) where
  toFun := iota j
  map_add' := fun p q => by
    funext S
    by_cases h : j ∈ S <;> simp [iota, h, smul_add]
  map_smul' := fun c p => by
    funext S
    by_cases h : j ∈ S <;> simp [iota, h, smul_comm (sgn j (insert j S)) c]

def pwR : Module.End ℂ V →+* Module.End ℂ (Finset (Fin d) → V) where
  toFun A :=
    { toFun := pw A
      map_add' := fun p q => by funext S; simp [pw]
      map_smul' := fun c p => by funext S; simp [pw] }
  map_one' := rfl
  map_mul' := fun _ _ => rfl
  map_zero' := rfl
  map_add' := fun _ _ => rfl

@[simp] theorem wedgeEnd_apply (j : Fin d) (φ : Finset (Fin d) → V) : epsL j φ = eps j φ := rfl
@[simp] theorem contractionEnd_apply (j : Fin d) (φ : Finset (Fin d) → V) : contractionEnd j φ = iota j φ := rfl
@[simp] theorem pointwiseRingHom_apply (A : Module.End ℂ V) (φ : Finset (Fin d) → V) : pwR A φ = pw A φ := rfl

theorem pointwise_mul (A B : Module.End ℂ V) (φ : Finset (Fin d) → V) : pw (A * B) φ = pw A (pw B φ) := rfl

theorem pointwise_sub (A B : Module.End ℂ V) (φ : Finset (Fin d) → V) : pw (A - B) φ = pw A φ - pw B φ := rfl

theorem pwR_casimir {n : ℕ} (E : Fin n → Fin n → Module.End ℂ V) :
    pwR (d := d) (cas E) = ∑ k, ∑ l, pwR (E k l) * pwR (E l k) := by
  simp [cas, map_sum, map_mul]

variable {r a b : ℕ} (E : Fin r → Fin (a + b) → Fin (a + b) → Module.End ℂ V) (t : Fin r)

def eB (x : Fin a) (y : Fin b) : Module.End ℂ (Finset (Fin (r * (a * b))) → V) := epsL (rootVectorIndex t x y)
def iB (x : Fin a) (y : Fin b) : Module.End ℂ (Finset (Fin (r * (a * b))) → V) := contractionEnd (rootVectorIndex t x y)

theorem firstLeviOperator_eq_apply (x x' : Fin a) (φ : Finset (Fin (r * (a * b))) → V) :
    GxM E t x x' φ =
      (pwR (d := r * (a * b)) (E t (Fin.castAdd b x) (Fin.castAdd b x')) + FX (eB (V := V) t) (iB t) x x' :
        Module.End ℂ (Finset (Fin (r * (a * b))) → V)) φ := by
  funext S
  simp [GxM, FX, eB, iB, pw, sub_eq_add_neg, Module.End.mul_apply]

theorem secondLeviOperator_eq_apply (y y' : Fin b) (φ : Finset (Fin (r * (a * b))) → V) :
    GyM E t y y' φ =
      (pwR (d := r * (a * b)) (E t (Fin.natAdd a y) (Fin.natAdd a y')) + CliffordPartSecondLevi (eB (V := V) t) (iB t) y y' :
        Module.End ℂ (Finset (Fin (r * (a * b))) → V)) φ := by
  funext S
  simp [GyM, CliffordPartSecondLevi, eB, iB, pw, Module.End.mul_apply]

theorem main (hcar : CanonicalAnticommutationRelations) (h : GlRel (E t)) (φ : Finset (Fin (r * (a * b))) → V) :
    (2 : ℂ) • homotopyLaplacianBlock E t φ = pw (cas (E t)) φ - leviCasimirBlock E t φ := by
  have hA : ∀ k l m p, pwR (d := r * (a * b)) (E t k l) * pwR (E t m p) - pwR (E t m p) * pwR (E t k l) =
      (if l = m then pwR (E t k p) else 0) - (if p = k then pwR (E t m l) else 0) := by
    intro k l m p
    rw [← map_mul, ← map_mul, ← map_sub, h k l m p, map_sub]
    congr 1 <;> split_ifs <;> simp
  have hinj : ∀ (x : Fin a) (y : Fin b) (x' : Fin a) (y' : Fin b), rootVectorIndex t x y = rootVectorIndex t x' y' ↔ x = x' ∧ y = y' := by
    intro x y x' y'
    simp [rootVectorIndex]
  have hei : ∀ (x : Fin a) (y : Fin b) (x' : Fin a) (y' : Fin b), eB (V := V) t x y * iB t x' y' + iB t x' y' * eB t x y =
      if x = x' ∧ y = y' then 1 else 0 := by
    intro x y x' y'
    refine LinearMap.ext fun p => ?_
    simp only [LinearMap.add_apply, Module.End.mul_apply, eB, iB, wedgeEnd_apply, contractionEnd_apply,
      (hcar.1 V _ (rootVectorIndex t x y) (rootVectorIndex t x' y') p 0).2.2.1, hinj]
    split_ifs <;> simp
  have hii : ∀ (x : Fin a) (y : Fin b) (x' : Fin a) (y' : Fin b), iB (V := V) t x y * iB t x' y' = -(iB t x' y' * iB t x y) := by
    intro x y x' y'
    exact LinearMap.ext fun p => (hcar.1 V _ (rootVectorIndex t x y) (rootVectorIndex t x' y') p 0).2.1
  have hAe : ∀ k l (x : Fin a) (y : Fin b), Commute (pwR (E t k l)) (eB t x y) := by
    intro k l x y
    exact LinearMap.ext fun p => ((hcar.1 V _ (rootVectorIndex t x y) (rootVectorIndex t x y) p (E t k l)).2.2.2.1).symm
  have hAi : ∀ k l (x : Fin a) (y : Fin b), Commute (pwR (E t k l)) (iB t x y) := by
    intro k l x y
    exact LinearMap.ext fun p => ((hcar.1 V _ (rootVectorIndex t x y) (rootVectorIndex t x y) p (E t k l)).2.2.2.2.1).symm
  have key := congrArg (fun T : Module.End ℂ (Finset (Fin (r * (a * b))) → V) => T φ)
    (ident (fun k l => pwR (E t k l)) (eB t) (iB t) hA hei hii hAe hAi)
  rw [← pwR_casimir] at key
  simp only [two_nsmul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply,
    Module.End.mul_apply] at key
  simp only [homotopyLaplacianBlock, leviCasimirBlock, firstLeviOperator_eq_apply, secondLeviOperator_eq_apply, two_smul ℂ, pointwise_mul, pointwise_sub]
  simpa [eB, iB, Module.End.mul_apply] using key

end ArtinAllFieldsLemmas.KostantCasimirIdentity

theorem ArtinAllFieldsProofs.P3_11.kosHom2M_holds : ArtinAllFieldsProofs.P3_11.KosHom2M := by
  unfold ArtinAllFieldsProofs.P3_11.KosHom2M
  intro hcar V _ _ r a b E t h φ
  exact ArtinAllFieldsLemmas.KostantCasimirIdentity.main E t hcar h φ

end
