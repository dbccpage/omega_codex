import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.ElementHomotopy
import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.MatrixHomotopy
set_option autoImplicit false
open CategoryTheory ArtinGalois.Fam Matrix
open ArtinGaloisProofs.CochainHomotopyLifting (Hq ev dd nx)
noncomputable section
namespace ArtinGaloisProofs.CochainReductionModIdeal
variable {A A' : Type} [CommRing A] [CommRing A'] {σ : A →+* A'}

structure Red (σ : A →+* A') (X : CochainComplex (ModuleCat.{0} A) ℕ) (Y : CochainComplex (ModuleCat.{0} A') ℕ) where
  q : ∀ i, X.X i →+ Y.X i
  σsurj : Function.Surjective σ
  surj : ∀ i, Function.Surjective (q i)
  smul : ∀ i (a : A) (x : X.X i), q i (a • x) = σ a • q i x
  comm : ∀ i j (x : X.X i), q j (dd X i j x) = dd Y i j (q i x)
  kernelLe : ∀ i (x : X.X i), q i x = 0 → x ∈ RingHom.ker σ • (⊤ : Submodule A (X.X i))

variable {X X₂ X₃ : CochainComplex (ModuleCat.{0} A) ℕ} {Y Y₂ Y₃ : CochainComplex (ModuleCat.{0} A') ℕ}

theorem Red.q_ker (r : Red σ X Y) (i : ℕ) (x : X.X i) (hx : x ∈ RingHom.ker σ • (⊤ : Submodule A (X.X i))) :
    r.q i x = 0 := by
  refine Submodule.smul_induction_on hx (fun a ha y _ => ?_) (fun a b ha hb => ?_)
  · rw [r.smul, RingHom.mem_ker.1 ha, zero_smul]
  · rw [map_add, ha, hb, add_zero]

theorem Red.well (r : Red σ X Y) (r₂ : Red σ X₂ Y₂) {i j : ℕ} (L : X.X i →ₗ[A] X₂.X j) {x x' : X.X i}
    (h : r.q i x = r.q i x') : r₂.q j (L x) = r₂.q j (L x') := by
  have h1 := r.kernelLe i (x - x') (by rw [map_sub, h, sub_self])
  have h2 : L (x - x') ∈ RingHom.ker σ • (⊤ : Submodule A (X₂.X j)) := by
    have h3 := Submodule.mem_map_of_mem (f := L) h1
    rw [Submodule.map_smul''] at h3
    exact Submodule.smul_mono le_rfl le_top h3
  exact sub_eq_zero.1 (by rw [← map_sub, ← map_sub]; exact r₂.q_ker j _ h2)

def Red.desc (r : Red σ X Y) (r₂ : Red σ X₂ Y₂) {i j : ℕ} (L : X.X i →ₗ[A] X₂.X j) : Y.X i →ₗ[A'] Y₂.X j where
  toFun y := r₂.q j (L (Function.surjInv (r.surj i) y))
  map_add' y y' := by
    rw [← map_add (r₂.q j), ← map_add L]
    exact r.well r₂ L (by simp only [map_add, Function.surjInv_eq (r.surj i)])
  map_smul' a y := by
    obtain ⟨a, rfl⟩ := r.σsurj a
    rw [RingHom.id_apply, ← r₂.smul, ← map_smul L]
    exact r.well r₂ L (by simp only [r.smul, Function.surjInv_eq (r.surj i)])

theorem Red.desc_q (r : Red σ X Y) (r₂ : Red σ X₂ Y₂) {i j : ℕ} (L : X.X i →ₗ[A] X₂.X j) (x : X.X i) :
    r.desc r₂ L (r.q i x) = r₂.q j (L x) :=
  r.well r₂ L (Function.surjInv_eq (r.surj i) _)

def Red.descHom (r : Red σ X Y) (r₂ : Red σ X₂ Y₂) (φ : X ⟶ X₂) : Y ⟶ Y₂ where
  f i := ModuleCat.ofHom (r.desc r₂ (ev φ i))
  comm' i j _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    obtain ⟨x, rfl⟩ := r.surj i y
    show dd Y₂ i j (r.desc r₂ (ev φ i) (r.q i x)) = r.desc r₂ (ev φ j) (dd Y i j (r.q i x))
    rw [r.desc_q, ← r.comm, r.desc_q, ← r₂.comm, ArtinGaloisProofs.CochainHomotopyLifting.ev_d]

theorem Red.descHom_q (r : Red σ X Y) (r₂ : Red σ X₂ Y₂) (φ : X ⟶ X₂) (i : ℕ) (x : X.X i) :
    ev (r.descHom r₂ φ) i (r.q i x) = r₂.q i (ev φ i x) :=
  r.desc_q r₂ (ev φ i) x

def Over (r : Red σ X Y) (r₂ : Red σ X₂ Y₂) (φ : X ⟶ X₂) (φ' : Y ⟶ Y₂) : Prop :=
  ∀ i x, ev φ' i (r.q i x) = r₂.q i (ev φ i x)

theorem Over.comp {r : Red σ X Y} {r₂ : Red σ X₂ Y₂} {r₃ : Red σ X₃ Y₃} {φ : X ⟶ X₂} {φ' : Y ⟶ Y₂}
    {ψ : X₂ ⟶ X₃} {ψ' : Y₂ ⟶ Y₃} (h : Over r r₂ φ φ') (h' : Over r₂ r₃ ψ ψ') : Over r r₃ (φ ≫ ψ) (φ' ≫ ψ') := by
  intro i x
  show ev ψ' i (ev φ' i (r.q i x)) = r₃.q i (ev ψ i (ev φ i x))
  rw [h, h']

theorem Over.id (r : Red σ X Y) : Over r r (𝟙 X) (𝟙 Y) := fun _ _ => rfl

theorem Over.hq {r : Red σ X Y} {r₂ : Red σ X₂ Y₂} {φ ψ : X ⟶ X₂} {φ' ψ' : Y ⟶ Y₂}
    (h : Over r r₂ φ φ') (h' : Over r r₂ ψ ψ') : Hq φ ψ → Hq φ' ψ' := by
  rintro ⟨k, e⟩
  refine ⟨fun j => r.desc r₂ (k j), fun j y => ?_⟩
  obtain ⟨x, rfl⟩ := r.surj j y
  show _ = dd Y₂ (j - 1) j (r.desc r₂ (k j) (r.q j x)) + r.desc r₂ (nx k j) (dd Y j (j + 1) (r.q j x))
  rw [h, h', ← map_sub, e, r.desc_q, ← r.comm, r.desc_q, map_add, r₂.comm]

section matrices
variable {a : ℕ → ℕ} {d : ∀ i, Matrix (Fin (a (i + 1))) (Fin (a i)) A} {hd : ∀ i, d (i + 1) * d i = 0}

def matrixComplexDescent (hs : Function.Surjective σ) (hd' : ∀ i, (d (i + 1)).map σ * (d i).map σ = 0) :
    Red σ (toCC a d hd) (toCC a (fun i => (d i).map σ) hd') where
  q i := σ.toAddMonoidHom.compLeft (Fin (a i))
  σsurj := hs
  surj i := hs.comp_left
  smul i r x := funext fun k => map_mul σ r ((show Fin (a i) → A from x) k)
  comm i j x := by
    by_cases hj : i + 1 = j
    · subst hj
      refine (congrArg (σ.toAddMonoidHom.compLeft (Fin (a (i + 1)))) (ArtinGaloisProofs.CochainHomotopyLifting.differential_toCochainComplex (hd := hd) i x)).trans ?_
      refine Eq.trans ?_ (ArtinGaloisProofs.CochainHomotopyLifting.differential_toCochainComplex (hd := hd') i _).symm
      funext k
      exact RingHom.map_mulVec σ (d i) x k
    · have h1 : (toCC a d hd).d i j = 0 := (toCC a d hd).shape i j hj
      have h2 : (toCC a (fun i => (d i).map σ) hd').d i j = 0 := (toCC a (fun i => (d i).map σ) hd').shape i j hj
      simp only [dd, h1, h2]
      exact map_zero _
  kernelLe i x hx := by
    classical
    show (show Fin (a i) → A from x) ∈ RingHom.ker σ • (⊤ : Submodule A (Fin (a i) → A))
    rw [pi_eq_sum_univ (show Fin (a i) → A from x)]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem_smul (RingHom.mem_ker.2 (congrFun hx k)) trivial

end matrices
end ArtinGaloisProofs.CochainReductionModIdeal
