import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallinePair.SubrepresentationOfSum

set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.PairCrystallineBlockSum

section
variable {E : Type} [Field E] {A : Type} [CommRing A] [IsLocalRing A] [Algebra E A]
  (hres : ∀ a : A, ∃ e : E, a - algebraMap E A e ∈ IsLocalRing.maximalIdeal A)

theorem alg_mem_max {e : E} (h : algebraMap E A e ∈ IsLocalRing.maximalIdeal A) : e = 0 := by
  by_contra he
  exact (IsLocalRing.mem_maximalIdeal _).1 h ((isUnit_iff_ne_zero.2 he).map (algebraMap E A))

def residueFun (a : A) : E := Classical.choose (hres a)

theorem residueFun_spec (a : A) : a - algebraMap E A (residueFun hres a) ∈ IsLocalRing.maximalIdeal A :=
  Classical.choose_spec (hres a)

theorem residueFun_eq {a : A} {e : E} (h : a - algebraMap E A e ∈ IsLocalRing.maximalIdeal A) : residueFun hres a = e := by
  have := sub_mem h (residueFun_spec hres a)
  rw [sub_sub_sub_cancel_left, ← map_sub] at this
  exact sub_eq_zero.1 (alg_mem_max this)

def residueAlgHom : A →ₐ[E] E where
  toFun := residueFun hres
  map_one' := residueFun_eq hres (by simp)
  map_mul' a b := residueFun_eq hres (by
    have e : a * b - algebraMap E A (residueFun hres a * residueFun hres b) = (a - algebraMap E A (residueFun hres a)) * b +
        algebraMap E A (residueFun hres a) * (b - algebraMap E A (residueFun hres b)) := by rw [map_mul]; ring
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ (residueFun_spec hres a)) (Ideal.mul_mem_left _ _ (residueFun_spec hres b)))
  map_zero' := residueFun_eq hres (by simp)
  map_add' a b := residueFun_eq hres (by
    have e : a + b - algebraMap E A (residueFun hres a + residueFun hres b) = (a - algebraMap E A (residueFun hres a)) +
        (b - algebraMap E A (residueFun hres b)) := by rw [map_add]; ring
    rw [e]
    exact add_mem (residueFun_spec hres a) (residueFun_spec hres b))
  commutes' e := residueFun_eq hres (by simp)

theorem residueAlgHom_eq {a : A} {e : E} (h : a - algebraMap E A e ∈ IsLocalRing.maximalIdeal A) : residueAlgHom hres a = e :=
  residueFun_eq hres h

theorem residueAlgHom_eq_zero_of_mem {a : A} (h : a ∈ IsLocalRing.maximalIdeal A) : residueAlgHom hres a = 0 :=
  residueAlgHom_eq hres (by simpa using h)

variable (η : A)

def congruentPairs₂ : Subalgebra E (A × A) where
  carrier := {x | ∃ a : A, x.2 - x.1 = η * a}
  mul_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨x.2 * b + a * y.1, by simp only [Prod.snd_mul, Prod.fst_mul]; linear_combination x.2 * hb + y.1 * ha⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by simp only [Prod.snd_add, Prod.fst_add]; linear_combination ha + hb⟩
  algebraMap_mem' e := ⟨0, by simp⟩

theorem mem_congruentPairs {x : A × A} : x ∈ congruentPairs₂ (E := E) η ↔ ∃ a : A, x.2 - x.1 = η * a := Iff.rfl

def congruentPairsFst : congruentPairs₂ (E := E) η →ₐ[E] A := (AlgHom.fst E A A).comp (congruentPairs₂ η).val
def congruentPairsSnd : congruentPairs₂ (E := E) η →ₐ[E] A := (AlgHom.snd E A A).comp (congruentPairs₂ η).val

theorem congruentPairsFst_apply (x : congruentPairs₂ (E := E) η) : congruentPairsFst η x = x.1.1 := rfl
theorem congruentPairsSnd_apply (x : congruentPairs₂ (E := E) η) : congruentPairsSnd η x = x.1.2 := rfl

theorem pair_inj (x y : congruentPairs₂ (E := E) η) (h₁ : congruentPairsFst η x = congruentPairsFst η y) (h₂ : congruentPairsSnd η x = congruentPairsSnd η y) : x = y :=
  Subtype.ext (Prod.ext h₁ h₂)

variable {η} (hη0 : η ≠ 0) (hηm : η ∈ IsLocalRing.maximalIdeal A)
  (hkill : ∀ m ∈ IsLocalRing.maximalIdeal A, η * m = 0)
include hkill

theorem eta_mul (a : A) : η * a = η * algebraMap E A (residueAlgHom hres a) := by
  have := hkill _ (residueFun_spec hres a)
  rwa [mul_sub, sub_eq_zero] at this

omit hkill in
include hη0 in
theorem eta_inj {e e' : E} (h : η * algebraMap E A e = η * algebraMap E A e') : e = e' := by
  by_contra hne
  have hu : IsUnit (algebraMap E A (e - e')) := (isUnit_iff_ne_zero.2 (sub_ne_zero.2 hne)).map _
  apply hη0
  have : η * algebraMap E A (e - e') = 0 := by rw [map_sub, mul_sub, h, sub_self]
  exact hu.mul_left_eq_zero.1 this

omit hkill in
def dOf (x : congruentPairs₂ (E := E) η) : E := residueAlgHom hres (Classical.choose ((mem_congruentPairs η).1 x.2))

include hη0 in
theorem dOf_eq (x : congruentPairs₂ (E := E) η) {a : A} (h : x.1.2 - x.1.1 = η * a) : dOf hres x = residueAlgHom hres a := by
  have hc := Classical.choose_spec ((mem_congruentPairs η).1 x.2)
  refine eta_inj (E := E) hη0 ?_
  rw [dOf, ← eta_mul hres hkill, ← eta_mul hres hkill, ← hc, h]

include hη0 hηm in
def congruentPairsToDualNumber : congruentPairs₂ (E := E) η →+* DualNumber E where
  toFun x := TrivSqZeroExt.inl (residueAlgHom hres x.1.1) + TrivSqZeroExt.inr (dOf hres x)
  map_one' := by
    rw [dOf_eq hres hη0 hkill 1 (a := 0) (by simp)]
    simp
  map_mul' x y := by
    obtain ⟨a, ha⟩ := (mem_congruentPairs η).1 x.2
    obtain ⟨b, hb⟩ := (mem_congruentPairs η).1 y.2
    have hxy : (x * y).1.2 - (x * y).1.1 = η * (x.1.2 * b + a * y.1.1) := by
      simp only [Subalgebra.coe_mul, Prod.snd_mul, Prod.fst_mul]; linear_combination x.1.2 * hb + y.1.1 * ha
    have h2 : residueAlgHom hres x.1.2 = residueAlgHom hres x.1.1 := by
      have : x.1.2 = x.1.1 + η * a := by rw [← ha]; ring
      rw [this, map_add, map_mul, residueAlgHom_eq_zero_of_mem hres hηm, zero_mul, add_zero]
    rw [dOf_eq hres hη0 hkill _ hxy, dOf_eq hres hη0 hkill _ ha, dOf_eq hres hη0 hkill _ hb]
    ext
    · simp
    · simp [h2]
  map_zero' := by
    rw [dOf_eq hres hη0 hkill 0 (a := 0) (by simp)]
    simp
  map_add' x y := by
    obtain ⟨a, ha⟩ := (mem_congruentPairs η).1 x.2
    obtain ⟨b, hb⟩ := (mem_congruentPairs η).1 y.2
    have hxy : (x + y).1.2 - (x + y).1.1 = η * (a + b) := by
      simp only [Subalgebra.coe_add, Prod.snd_add, Prod.fst_add]; linear_combination ha + hb
    rw [dOf_eq hres hη0 hkill _ hxy, dOf_eq hres hη0 hkill _ ha, dOf_eq hres hη0 hkill _ hb]
    ext <;> simp

include hη0 hηm in
theorem pairFrobenius_apply (x : congruentPairs₂ (E := E) η) {a : A} (h : x.1.2 - x.1.1 = η * a) :
    congruentPairsToDualNumber hres hη0 hηm hkill x = TrivSqZeroExt.inl (residueAlgHom hres x.1.1) + TrivSqZeroExt.inr (residueAlgHom hres a) := by
  rw [← dOf_eq hres hη0 hkill _ h]
  rfl

include hη0 hηm in
theorem pairFrobenius_algebraMap (e : E) : congruentPairsToDualNumber hres hη0 hηm hkill (algebraMap E (congruentPairs₂ (E := E) η) e) = algebraMap E (DualNumber E) e := by
  rw [pairFrobenius_apply hres hη0 hηm hkill _ (a := (0 : A)) (by simp)]
  ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

omit hkill

def fibreProductFstRingHom : congruentPairs₂ (E := E) η →+* A := (congruentPairsFst η).toRingHom
def sndR : congruentPairs₂ (E := E) η →+* A := (congruentPairsSnd η).toRingHom

theorem fibreProduct_matrix_ext {n : ℕ} {M N : Matrix (Fin n) (Fin n) (congruentPairs₂ (E := E) η)} (h₁ : M.map (fibreProductFstRingHom (η := η)) = N.map fibreProductFstRingHom)
    (h₂ : M.map (sndR (η := η)) = N.map sndR) : M = N := by
  refine Matrix.ext fun i j => ?_
  exact pair_inj η _ _ (congrFun (congrFun h₁ i) j) (congrFun (congrFun h₂ i) j)

def pairUnit {n : ℕ} (X Y : GL (Fin n) A) (h : ∀ i j, ∃ a, Y.val i j - X.val i j = η * a)
    (h' : ∀ i j, ∃ a, (Y⁻¹).val i j - (X⁻¹).val i j = η * a) : GL (Fin n) (congruentPairs₂ (E := E) η) where
  val := Matrix.of fun i j => ⟨(X.val i j, Y.val i j), h i j⟩
  inv := Matrix.of fun i j => ⟨((X⁻¹).val i j, (Y⁻¹).val i j), h' i j⟩
  val_inv := by
    refine fibreProduct_matrix_ext ?_ ?_ <;> rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    · exact X.mul_inv
    · exact Y.mul_inv
  inv_val := by
    refine fibreProduct_matrix_ext ?_ ?_ <;> rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    · exact X.inv_mul
    · exact Y.inv_mul

end

end ArtinGaloisProofs.PairCrystallineBlockSum
