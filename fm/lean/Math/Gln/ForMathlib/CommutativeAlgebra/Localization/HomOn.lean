import Gln.ForMathlib.Compatibility02.Lemmas

variable {R K F S ι : Type*} [CommRing R] [SetLike S K]

structure IsRingHomOn [CommRing K] [CommRing F] (z : K → F) (A : S) : Prop where
  map_one : z 1 = 1
  map_add {f g : K} : f ∈ A → g ∈ A → z (f + g) = z f + z g
  map_mul {f g : K} : f ∈ A → g ∈ A → z (f * g) = z f * z g

variable (R) in
structure IsAlgHomOn [CommRing K] [CommRing F] [Algebra R K] [Algebra R F] (z : K → F) (A : S) :
    Prop extends IsRingHomOn z A where
  algebraMap_mem (c : R) : algebraMap R K c ∈ A
  map_algebraMap (c : R) : z (algebraMap R K c) = algebraMap R F c

namespace IsRingHomOn

section Ring

variable [CommRing K] [CommRing F] [SubringClass S K] {z : K → F} {A : S} {f g : K}

theorem of_ringHom (ψ : A →+* F) (eq : ∀ a : A, z a = ψ a) : IsRingHomOn z A where
  map_one := (eq 1).trans ψ.map_one
  map_add {f g} hf hg := by rw [eq ⟨f, hf⟩, eq ⟨g, hg⟩, ← ψ.map_add, ← eq, AddMemClass.coe_add]
  map_mul {f g} hf hg := by rw [eq ⟨f, hf⟩, eq ⟨g, hg⟩, ← ψ.map_mul, ← eq, MulMemClass.coe_mul]

variable (h : IsRingHomOn z A)

def toRingHom : A →+* F :=
  RingHom.mk' ⟨⟨fun f ↦ z f, h.map_one⟩, fun f g ↦ h.map_mul f.2 g.2⟩ fun f g ↦ h.map_add f.2 g.2

@[simp] theorem toRingHom_apply (f : A) : h.toRingHom f = z f := rfl

include h

theorem map_zero : z 0 = 0 :=
  h.toRingHom.map_zero

theorem map_neg (hf : f ∈ A) : z (-f) = -z f :=
  h.toRingHom.map_neg ⟨f, hf⟩

theorem map_sub (hf : f ∈ A) (hg : g ∈ A) : z (f - g) = z f - z g :=
  h.toRingHom.map_sub ⟨f, hf⟩ ⟨g, hg⟩

theorem map_pow (hf : f ∈ A) (n : ℕ) : z (f ^ n) = z f ^ n :=
  h.toRingHom.map_pow ⟨f, hf⟩ n

theorem map_sum {I : Finset ι} {u : ι → K} (hu : ∀ i ∈ I, u i ∈ A) :
    z (∑ i ∈ I, u i) = ∑ i ∈ I, z (u i) := by
  rw [← I.sum_coe_sort, ← I.sum_coe_sort]
  simpa only [toRingHom_apply, AddSubmonoidClass.coe_finsetSum] using
    _root_.map_sum h.toRingHom (fun i : I ↦ ⟨u i, hu i i.2⟩) Finset.univ

theorem map_sum_mul [Fintype ι] {u v : ι → K} (hu : ∀ i, u i ∈ A) (hv : ∀ i, v i ∈ A) :
    z (∑ i, u i * v i) = ∑ i, z (u i) * z (v i) := by
  simp only [h.map_sum fun i _ ↦ mul_mem (hu i) (hv i), h.map_mul (hu _) (hv _)]

theorem map_det [Fintype ι] [DecidableEq ι] {M : Matrix ι ι K} (hM : ∀ i j, M i j ∈ A) :
    z M.det = (M.map z).det := by
  let N : Matrix ι ι A := .of fun i j ↦ ⟨M i j, hM i j⟩
  calc z M.det = z (N.det : A) := congrArg z ((SubringClass.subtype A).map_det N).symm
    _ = (M.map z).det := h.toRingHom.map_det N

theorem map_eval₂ {φ : R →+* K} {ψ : R →+* F} (mem : ∀ c, φ c ∈ A) (eq : ∀ c, z (φ c) = ψ c)
    (hf : f ∈ A) (P : Polynomial R) : z (P.eval₂ φ f) = P.eval₂ ψ (z f) := by
  simp [Polynomial.eval₂_eq_sum_range, h.map_sum fun i _ ↦ mul_mem (mem (P.coeff i)) (pow_mem hf i),
    h.map_mul (mem _) (pow_mem hf _), h.map_pow hf, eq]

theorem isAlgHomOn_int [Algebra ℤ K] [Algebra ℤ F] : IsAlgHomOn ℤ z A where
  __ := h
  algebraMap_mem c := by simp
  map_algebraMap c := by
    rw [eq_intCast, eq_intCast, ← map_intCast h.toRingHom c, toRingHom_apply,
      SubringClass.coe_intCast]

end Ring

section Field

variable [Field K] [Field F] [SubringClass S K] {z : K → F} {A : S} {f g : K} (h : IsRingHomOn z A)
include h

omit [SubringClass S K] in
theorem map_mul_map_inv (hf : f ∈ A) (inv : f⁻¹ ∈ A) (ne : f ≠ 0) : z f * z f⁻¹ = 1 := by
  rw [← h.map_mul hf inv, mul_inv_cancel₀ ne, h.map_one]

omit [SubringClass S K] in
theorem map_ne_zero (hf : f ∈ A) (inv : f⁻¹ ∈ A) (ne : f ≠ 0) : z f ≠ 0 :=
  left_ne_zero_of_mul_eq_one (h.map_mul_map_inv hf inv ne)

theorem map_inv (hf : f ∈ A) (inv : f⁻¹ ∈ A) : z f⁻¹ = (z f)⁻¹ := by
  obtain rfl | ne := eq_or_ne f 0
  · rw [inv_zero, h.map_zero, inv_zero]
  · exact eq_inv_of_mul_eq_one_right (h.map_mul_map_inv hf inv ne)

theorem map_div (hf : f ∈ A) (hg : g ∈ A) (inv : g⁻¹ ∈ A) : z (f / g) = z f / z g := by
  rw [div_eq_mul_inv, h.map_mul hf inv, h.map_inv hg inv, div_eq_mul_inv]

theorem map_zpow (hf : f ∈ A) (inv : f⁻¹ ∈ A) (n : ℤ) : z (f ^ n) = z f ^ n := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using h.map_pow hf n
  · simpa [h.map_inv hf inv] using h.map_pow inv n

end Field

end IsRingHomOn

namespace IsAlgHomOn

variable [CommRing K] [CommRing F] [SubringClass S K] {z : K → F} {A : S} {f : K}

section Ring

variable [Algebra R K] [Algebra R F]

theorem of_algHom {A : Subalgebra R K} (ψ : A →ₐ[R] F) (eq : ∀ a : A, z a = ψ a) :
    IsAlgHomOn R z A where
  __ := IsRingHomOn.of_ringHom ψ.toRingHom eq
  algebraMap_mem := A.algebraMap_mem
  map_algebraMap c := (eq (algebraMap R A c)).trans (ψ.commutes c)

variable (h : IsAlgHomOn R z A)

def subalgebra : Subalgebra R K := { Subring.ofClass A with algebraMap_mem' := h.algebraMap_mem }

def toAlgHom {B : Subalgebra R K} (le : (B : Set K) ⊆ A) : B →ₐ[R] F where
  toFun f := z f
  map_one' := h.map_one
  map_mul' f g := h.map_mul (le f.2) (le g.2)
  map_zero' := h.map_zero
  map_add' f g := h.map_add (le f.2) (le g.2)
  commutes' := h.map_algebraMap

@[simp] theorem toAlgHom_apply {B : Subalgebra R K} (le : (B : Set K) ⊆ A) (f : B) :
    h.toAlgHom le f = z f := rfl

include h

omit [SubringClass S K] in
theorem restrictScalars (R₀ : Type*) [CommRing R₀] [Algebra R₀ R] [Algebra R₀ K] [Algebra R₀ F]
    [IsScalarTower R₀ R K] [IsScalarTower R₀ R F] : IsAlgHomOn R₀ z A where
  __ := h.toIsRingHomOn
  algebraMap_mem c := IsScalarTower.algebraMap_apply R₀ R K c ▸ h.algebraMap_mem _
  map_algebraMap c := by
    rw [IsScalarTower.algebraMap_apply R₀ R K, h.map_algebraMap, ← IsScalarTower.algebraMap_apply]

theorem smul_mem (c : R) (hf : f ∈ A) : c • f ∈ A :=
  Algebra.smul_def c f ▸ mul_mem (h.algebraMap_mem c) hf

omit [SubringClass S K] in
theorem map_smul (c : R) (hf : f ∈ A) : z (c • f) = c • z f := by
  rw [Algebra.smul_def, h.map_mul (h.algebraMap_mem c) hf, h.map_algebraMap, Algebra.smul_def]

theorem map_sum_smul {I : Finset ι} (c : ι → R) {u : ι → K} (hu : ∀ i ∈ I, u i ∈ A) :
    z (∑ i ∈ I, c i • u i) = ∑ i ∈ I, c i • z (u i) := by
  rw [h.map_sum fun i hi ↦ h.smul_mem (c i) (hu i hi)]
  exact Finset.sum_congr rfl fun i hi ↦ h.map_smul (c i) (hu i hi)

open MvPolynomial

theorem aeval_mem {u : ι → K} (hu : ∀ i, u i ∈ A) (P : MvPolynomial ι R) : aeval u P ∈ A :=
  eval₂_mem (fun _ _ ↦ h.algebraMap_mem _) hu

theorem map_aeval {u : ι → K} (hu : ∀ i, u i ∈ A) (P : MvPolynomial ι R) :
    z (aeval u P) = aeval (fun i ↦ z (u i)) P := by
  let u' (i) : h.subalgebra := ⟨u i, hu i⟩
  calc z (aeval u P) = z (aeval u' P : h.subalgebra) :=
        congrArg z (comp_aeval_apply u' h.subalgebra.val P).symm
    _ = aeval (fun i ↦ z (u i)) P := comp_aeval_apply u' (h.toAlgHom subset_rfl) P

end Ring

end IsAlgHomOn
