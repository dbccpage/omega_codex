import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli

def Series (G : Type) (n : ℕ) (A : Type) [CommRing A] : Type := G × Fin n → LaurentSeries A

namespace Series
variable {G G' : Type} {n : ℕ} {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

instance instCommRing : CommRing (Series G n A) := inferInstanceAs (CommRing (G × Fin n → LaurentSeries A))

instance instAlgebra : Algebra A (Series G n A) :=
  @Pi.algebra (G × Fin n) A (fun _ => LaurentSeries A) _ _ fun _ => HahnSeries.instAlgebra

def mk : (G × Fin n → LaurentSeries A) ≃+* Series G n A := .refl _

def sheet (i : G × Fin n) : Series G n A →+* LaurentSeries A := Pi.evalRingHom _ i

@[simp] theorem sheet_mk (f : G × Fin n → LaurentSeries A) (i) : sheet i (mk f) = f i := rfl

@[simp] theorem sheet_algebraMap (i : G × Fin n) (a : A) :
    sheet i (algebraMap A _ a) = HahnSeries.C a := rfl

def coeff (i : G × Fin n) (j : ℤ) : Series G n A →ₗ[A] A where
  toFun f := (sheet i f).coeff j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coeff_apply (i j) (f : Series G n A) : coeff i j f = (sheet i f).coeff j := rfl

theorem ext_sheet {f h : Series G n A} (e : ∀ i, sheet i f = sheet i h) : f = h := funext e

@[ext] theorem ext {f h : Series G n A} (e : ∀ i j, coeff i j f = coeff i j h) : f = h :=
  ext_sheet fun i => HahnSeries.ext (funext (e i))

def coord : Series G n A := mk fun _ => HahnSeries.single (-1) 1

@[simp] theorem sheet_coord (i : G × Fin n) :
    sheet i (coord : Series G n A) = HahnSeries.single (-1) 1 := rfl

abbrev poly : Polynomial A →ₐ[A] Series G n A := Polynomial.aeval coord

variable (G n A) in
def degreeLE (m : ℤ) : Submodule A (Series G n A) where
  carrier := {f | ∀ i, ∀ j < -m, coeff i j f = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hf hh i j hj := by simp [hf i j hj, hh i j hj]
  smul_mem' a f hf i j hj := by simp [hf i j hj]

theorem mem_degreeLE {m : ℤ} {f : Series G n A} :
    f ∈ degreeLE G n A m ↔ ∀ i, ∀ j < -m, coeff i j f = 0 := .rfl

def mapCoeff (δ : A →+ B) : Series G n A →+ Series G n B where
  toFun f := mk fun i => (sheet i f).map δ
  map_zero' := ext fun _ _ => δ.map_zero
  map_add' _ _ := ext fun _ _ => δ.map_add _ _

@[simp] theorem coeff_mapCoeff (δ : A →+ B) (i j) (f : Series G n A) :
    coeff i j (mapCoeff δ f) = δ (coeff i j f) := rfl

def map (φ : A →+* B) : Series G n A →+* Series G n B where
  __ := mapCoeff φ.toAddMonoidHom
  map_one' := ext_sheet fun _ => HahnSeries.map_one φ.toMonoidWithZeroHom
  map_mul' _ _ := ext_sheet fun _ => HahnSeries.map_mul φ.toNonUnitalRingHom

@[simp] theorem coeff_map (φ : A →+* B) (i j) (f : Series G n A) :
    coeff i j (map φ f) = φ (coeff i j f) := rfl

@[simp] theorem map_id (f : Series G n A) : map (.id A) f = f := rfl

theorem map_map (φ : A →+* B) (ψ : B →+* C) (f : Series G n A) :
    map ψ (map φ f) = map (ψ.comp φ) f := rfl

@[simp] theorem map_coord (φ : A →+* B) : map φ (coord : Series G n A) = coord := by
  ext i j; rw [coeff_map]; simp [coeff_apply, HahnSeries.coeff_single, apply_ite φ]

@[simp] theorem map_const_smul (φ : A →+* B) (a : A) (f : Series G n A) :
    map φ (a • f) = φ a • map φ f := by ext; simp

@[simp] theorem map_algebraMap (φ : A →+* B) (a : A) :
    map φ (algebraMap A (Series G n A) a) = algebraMap B _ (φ a) := by
  simp [Algebra.algebraMap_eq_smul_one]

def comap (π : G' → G) : Series G n A →ₐ[A] Series G' n A where
  toFun f := mk fun i => sheet (π i.1, i.2) f
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem coeff_comap (π : G' → G) (i j) (f : Series G n A) :
    coeff i j (comap π f) = coeff (π i.1, i.2) j f := rfl

def deriv : Series G n A →ₗ[A] Series G n A where
  toFun f := mk fun i => HahnSeries.single 2 (-1) * LaurentSeries.derivative A (sheet i f)
  map_add' _ _ := ext_sheet fun _ => by simp only [map_add, sheet_mk, mul_add]
  map_smul' a f := by
    ext i j
    rw [map_smul]
    simp only [coeff_apply, sheet_mk, HahnSeries.coeff_single_mul, LaurentSeries.derivative_apply,
      LaurentSeries.hasseDeriv_coeff]
    simp only [← coeff_apply, map_smul, smul_eq_mul, zsmul_eq_mul, RingHom.id_apply]
    ring

@[simp] theorem coeff_deriv (i j) (f : Series G n A) :
    coeff i j (deriv f) = (1 - j) * coeff i (j - 1) f := by
  simp only [deriv, LinearMap.coe_mk, AddHom.coe_mk, coeff_apply, sheet_mk, HahnSeries.coeff_single_mul,
    LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [show j - 2 + 1 = j - 1 by ring]; ring

def residue [Fintype G] : Series G n A →ₗ[A] A := ∑ i, coeff i 1

variable [Group G]

instance instMulSemiringAction : MulSemiringAction G (Series G n A) where
  smul γ f := comap (γ⁻¹ * ·) f
  one_smul f := ext fun i j => by change coeff (1⁻¹ * i.1, i.2) j f = _; simp
  mul_smul γ γ' f := ext fun i j => by
    change coeff ((γ * γ')⁻¹ * i.1, i.2) j f = coeff (γ'⁻¹ * (γ⁻¹ * i.1), i.2) j f
    simp [mul_assoc]
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

instance instSMulCommClass : SMulCommClass G A (Series G n A) := ⟨fun _ _ _ => rfl⟩

@[simp] theorem sheet_smul (γ : G) (i) (f : Series G n A) :
    sheet i (γ • f) = sheet (γ⁻¹ * i.1, i.2) f := rfl

@[simp] theorem coeff_smul (γ : G) (i j) (f : Series G n A) :
    coeff i j (γ • f) = coeff (γ⁻¹ * i.1, i.2) j f := rfl

@[simp] theorem smul_coord (γ : G) : γ • (coord : Series G n A) = coord := rfl

@[simp] theorem map_group_smul (φ : A →+* B) (γ : G) (f : Series G n A) :
    map φ (γ • f) = γ • map φ f := rfl

variable (G n A) in
def invariants : Submodule A (Series G n A) := (FixedPoints.subalgebra A (Series G n A) G).toSubmodule

theorem mem_invariants {f : Series G n A} : f ∈ invariants G n A ↔ ∀ γ : G, γ • f = f := .rfl

end Series
end MainClauses.AnabelianReciprocity.Forms.Moduli
