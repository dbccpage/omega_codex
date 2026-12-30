import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.IntermediateStatements
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.DeformationLinkStatements
noncomputable section
namespace ArtinGaloisProofs.ObstructionCocycle
variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B]

abbrev mp (f : A →+* B) : GL (Fin n) A →* GL (Fin n) B := Matrix.GeneralLinearGroup.map f

lemma mp_iff (I : Ideal A) (X Y : GL (Fin n) A) :
    mp (Ideal.Quotient.mk I) X = mp (Ideal.Quotient.mk I) Y ↔ ∀ i j, X.val i j - Y.val i j ∈ I := by
  constructor
  · intro h i j
    have := congrArg (fun Z : GL (Fin n) (A ⧸ I) => Z.val i j) h
    exact Ideal.Quotient.eq.1 (by simpa using this)
  · intro h
    ext i j
    simpa using Ideal.Quotient.eq.2 (h i j)

lemma eq_of_both {I J : Ideal A} (h : J ⊓ I = ⊥) {X Y : GL (Fin n) A}
    (hJ : mp (Ideal.Quotient.mk J) X = mp (Ideal.Quotient.mk J) Y)
    (hI : mp (Ideal.Quotient.mk I) X = mp (Ideal.Quotient.mk I) Y) : X = Y := by
  ext i j
  have : X.val i j - Y.val i j ∈ J ⊓ I := ⟨(mp_iff J X Y).1 hJ i j, (mp_iff I X Y).1 hI i j⟩
  rw [h] at this
  exact sub_eq_zero.1 (by simpa using this)

lemma inverseTranspose_mul_distrib (X Y : GL (Fin n) A) : inverseTranspose₆ (X * Y) = inverseTranspose₆ X * inverseTranspose₆ Y := by
  apply Units.ext; simp [inverseTranspose₆, mul_inv_rev, Matrix.transpose_mul]

lemma inverseTranspose_involutive (X : GL (Fin n) A) : inverseTranspose₆ (inverseTranspose₆ X) = X := by
  apply Units.ext
  show ((inverseTranspose₆ X)⁻¹).valᵀ = X.val
  simp [inverseTranspose₆]

lemma th_mul (u : ℤˣ) (X Y : GL (Fin n) A) : th u (X * Y) = th u X * th u Y := by
  unfold th; split_ifs <;> simp [inverseTranspose_mul_distrib]

lemma th_one (u : ℤˣ) : th u (1 : GL (Fin n) A) = 1 := by
  have h := th_mul u (1 : GL (Fin n) A) 1
  rw [one_mul] at h
  exact left_eq_mul.1 h

lemma th_th (u v : ℤˣ) (X : GL (Fin n) A) : th u (th v X) = th (u * v) X := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
    simp [th, inverseTranspose_involutive]

lemma th_mp (f : A →+* B) (u : ℤˣ) (X : GL (Fin n) A) : mp f (th u X) = th u (mp f X) := by
  unfold th; split_ifs
  · rfl
  · ext i j
    simp [inverseTranspose₆, ← map_inv]

variable {J : Ideal A}

lemma co_mul (h : J * J = ⊥) (x y : Matrix (Fin n) (Fin n) J) :
    (x.map fun a => (a : A)) * (y.map fun a => (a : A)) = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have := Ideal.mul_mem_mul (x i k).2 (y k j).2
  rw [h] at this
  simpa using this

lemma op_mul (h : J * J = ⊥) (x y : Matrix (Fin n) (Fin n) J) : op J x * op J y = op J (x + y) := by
  have e : (x + y).map (fun a => (a : A)) = x.map (fun a => (a : A)) + y.map (fun a => (a : A)) := by
    ext i j; simp
  rw [op, op, op, e, add_mul, one_mul, mul_add, mul_one, co_mul h]
  abel

lemma op_zero : op J (0 : Matrix (Fin n) (Fin n) J) = 1 := by
  ext i j; simp [op]

def W (h : J * J = ⊥) (x : Matrix (Fin n) (Fin n) J) : GL (Fin n) A :=
  ⟨op J x, op J (-x), by rw [op_mul h, add_neg_cancel, op_zero], by rw [op_mul h, neg_add_cancel, op_zero]⟩

lemma W_mul (h : J * J = ⊥) (x y : Matrix (Fin n) (Fin n) J) : W h x * W h y = W h (x + y) :=
  Units.ext (op_mul h x y)

lemma W_inj (h : J * J = ⊥) {x y : Matrix (Fin n) (Fin n) J} (e : W h x = W h y) : x = y := by
  ext i j
  have := congrArg (fun Z : GL (Fin n) A => Z.val i j) e
  simpa [W, op] using this

lemma W_red (h : J * J = ⊥) (x : Matrix (Fin n) (Fin n) J) : mp (Ideal.Quotient.mk J) (W h x) = 1 := by
  rw [← map_one (mp (n := n) (Ideal.Quotient.mk J)), mp_iff]
  intro i j
  simp [W, op]

def cof (J : Ideal A) (X : GL (Fin n) A) : Matrix (Fin n) (Fin n) J :=
  fun i j => if h : (X.val - 1) i j ∈ J then ⟨_, h⟩ else 0

lemma cof_spec (h : J * J = ⊥) {X : GL (Fin n) A} (e : mp (Ideal.Quotient.mk J) X = 1) :
    W h (cof J X) = X := by
  rw [← map_one (mp (n := n) (Ideal.Quotient.mk J)), mp_iff] at e
  ext i j
  have m : (X.val - 1) i j ∈ J := by simpa using e i j
  show op J (cof J X) i j = _
  simp only [op, Matrix.add_apply, Matrix.map_apply, cof, dif_pos m]
  simp

lemma conj_W (h : J * J = ⊥) (δ : Qb) (σ : Rep n A) (g : G) (x : Matrix (Fin n) (Fin n) J) :
    σ g * th (chi δ g) (W h x) * (σ g)⁻¹ = W h (adM δ σ g x) := by
  apply Units.ext
  let X : Matrix (Fin n) (Fin n) A := Matrix.of fun k l => if g δ = δ then (x k l : A) else -(x l k : A)
  have e : (th (chi δ g) (W h x)).val = 1 + X := by
    by_cases hg : g δ = δ
    · ext i j; simp [th, chi, hg, W, op, X]
    · ext i j; simp [th, chi, hg, W, op, X, inverseTranspose₆, Matrix.one_apply, eq_comm]
  have e2 : (adM δ σ g x).map (fun a => (a : A)) = (σ g).val * X * (σ g)⁻¹.val := by
    ext i j
    simp only [adM, Matrix.map_apply, Matrix.mul_apply, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases hg : g δ = δ <;> simp [X, hg] <;> ring
  show _ = op J (adM δ σ g x)
  rw [op, e2]
  simp [e, mul_add, add_mul]

lemma adjointAction_neg (δ : Qb) (σ : Rep n A) (g : G) (x : Matrix (Fin n) (Fin n) J) :
    adM δ σ g (-x) = -adM δ σ g x := by
  ext i j
  by_cases hg : g δ = δ <;> simp [adM, hg]

variable (I : Ideal A)

lemma lift_ex (x : A ⧸ J) : ∃ b : A, Ideal.Quotient.mk J b = x ∧
    b - Function.surjInv (Ideal.Quotient.mk_surjective (I := J ⊔ I))
      (Ideal.Quotient.factor (le_sup_left : J ≤ J ⊔ I) x) ∈ I := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.factor_mk]
  set s := Function.surjInv (Ideal.Quotient.mk_surjective (I := J ⊔ I)) (Ideal.Quotient.mk _ a)
  have : a - s ∈ J ⊔ I := Ideal.Quotient.eq.1 (Function.surjInv_eq _ _).symm
  obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.1 this
  refine ⟨a - u, ?_, ?_⟩
  · simp [Ideal.Quotient.eq_zero_iff_mem.2 hu]
  · have : a - u - s = v := by linear_combination -e
    rwa [this]

def lf (x : A ⧸ J) : A := (lift_ex I x).choose
lemma mk_quotientSection (x : A ⧸ J) : Ideal.Quotient.mk J (lf I x) = x := (lift_ex I x).choose_spec.1

lemma lf_sub_lf_mem (hI : J ⊓ I = ⊥) {Q : Ideal A} (hQ : Q ≤ I) {x y : A ⧸ J}
    (e : Ideal.Quotient.factor (le_sup_left : J ≤ J ⊔ Q) x = Ideal.Quotient.factor le_sup_left y) :
    lf I x - lf I y ∈ Q := by
  have e1 : lf I x - lf I y ∈ J ⊔ Q := by
    rw [← Ideal.Quotient.eq]
    rwa [← mk_quotientSection I x, ← mk_quotientSection I y, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk] at e
  obtain ⟨u, hu, v, hv, euv⟩ := Submodule.mem_sup.1 e1
  have e2 : Ideal.Quotient.factor (le_sup_left : J ≤ J ⊔ I) x = Ideal.Quotient.factor le_sup_left y := by
    rw [← mk_quotientSection I x, ← mk_quotientSection I y, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk]
    exact Ideal.Quotient.eq.2 (sup_le_sup_left hQ J e1)
  have hx : lf I x - _ ∈ I := (lift_ex I x).choose_spec.2
  have hy : lf I y - _ ∈ I := (lift_ex I y).choose_spec.2
  have d : lf I x - lf I y ∈ I := by
    have := sub_mem hx hy
    rwa [congrArg (Function.surjInv (Ideal.Quotient.mk_surjective (I := J ⊔ I))) e2, sub_sub_sub_cancel_right] at this
  have : u ∈ J ⊓ I := ⟨hu, by rw [eq_sub_of_add_eq euv]; exact sub_mem d (hQ hv)⟩
  rw [hI] at this
  simp only [Ideal.mem_bot] at this
  rw [← euv, this, zero_add]; exact hv

lemma unit_of_mk (h : J * J = ⊥) {a : A} (ha : IsUnit (Ideal.Quotient.mk J a)) : IsUnit a := by
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have m : a * b - 1 ∈ J := Ideal.Quotient.eq.1 (by simpa using hb)
  have n0 : IsNilpotent (a * b - 1) := ⟨2, by
    have := Ideal.mul_mem_mul m m
    rw [h] at this
    simpa [sq] using this⟩
  have := n0.isUnit_one_add
  rw [add_sub_cancel] at this
  exact isUnit_of_mul_isUnit_left this

lemma lift_unit (h : J * J = ⊥) (Y : GL (Fin n) (A ⧸ J)) : IsUnit (Y.val.map (lf I)) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  refine unit_of_mk h ?_
  rw [RingHom.map_det]
  have : (Ideal.Quotient.mk J).mapMatrix (Y.val.map (lf I)) = Y.val := by
    ext i j; simp [mk_quotientSection]
  rw [this]
  exact (Matrix.isUnit_iff_isUnit_det _).1 Y.isUnit

def lg (h : J * J = ⊥) (Y : GL (Fin n) (A ⧸ J)) : GL (Fin n) A :=
  (lift_unit I h Y).unit * ((lift_unit I h (1 : GL (Fin n) (A ⧸ J))).unit)⁻¹

lemma generalLinearSection_one (h : J * J = ⊥) : lg I h (1 : GL (Fin n) (A ⧸ J)) = 1 := mul_inv_cancel _

lemma map_mk_generalLinearSection (h : J * J = ⊥) (Y : GL (Fin n) (A ⧸ J)) : mp (Ideal.Quotient.mk J) (lg I h Y) = Y := by
  have e : ∀ Z : GL (Fin n) (A ⧸ J), mp (Ideal.Quotient.mk J) (lift_unit I h Z).unit = Z := fun Z => by
    ext i j; simp [mk_quotientSection]
  rw [lg, map_mul, map_inv, e, e, inv_one, mul_one]

lemma mp_mk_lg_eq_of_factor_eq (h : J * J = ⊥) (hI : J ⊓ I = ⊥) {Q : Ideal A} (hQ : Q ≤ I) {Y Z : GL (Fin n) (A ⧸ J)}
    (e : mp (Ideal.Quotient.factor (le_sup_left : J ≤ J ⊔ Q)) Y = mp (Ideal.Quotient.factor le_sup_left) Z) :
    mp (Ideal.Quotient.mk Q) (lg I h Y) = mp (Ideal.Quotient.mk Q) (lg I h Z) := by
  simp only [lg, map_mul, map_inv]
  congr 1
  rw [mp_iff]
  intro i j
  have := congrArg (fun Z : GL (Fin n) (A ⧸ J ⊔ Q) => Z.val i j) e
  simpa using lf_sub_lf_mem I hI hQ (by simpa using this)

end ArtinGaloisProofs.ObstructionCocycle
