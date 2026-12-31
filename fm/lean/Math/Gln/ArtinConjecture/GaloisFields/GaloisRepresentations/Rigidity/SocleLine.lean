import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Rigidity.SquareZeroLine
import Gln.ForMathlib.Compatibility.MemLp

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped Matrix
open IsLocalRing LocalLiftingRing CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace ArtinGaloisProofs.SquareZeroLineRigidity

section loc
variable {E A : Type} [Field E] [CommRing A] [IsLocalRing A] [Algebra E A]

theorem alg_mem_max {e : E} (h : algebraMap E A e ∈ maximalIdeal A) : e = 0 := by
  by_contra hne
  exact (mem_maximalIdeal _).1 h ((isUnit_iff_ne_zero.2 hne).map _)

theorem res_unique {a : A} {e e' : E} (h : a - algebraMap E A e ∈ maximalIdeal A)
    (h' : a - algebraMap E A e' ∈ maximalIdeal A) : e = e' := by
  apply sub_eq_zero.1
  apply alg_mem_max (A := A)
  have := sub_mem h' h
  rw [map_sub]
  convert this using 1
  ring

def lineEta (η : A) (hη0 : η ≠ 0) (hηm : η ∈ maximalIdeal A) (hηk : ∀ m ∈ maximalIdeal A, η * m = 0) :
    Line E A where
  k := { toFun := fun x => η * algebraMap E A x, map_zero' := by simp, map_add' := fun x y => by simp [mul_add] }
  sq x y := by
    show η * algebraMap E A x * (η * algebraMap E A y) = 0
    have := hηk η hηm
    calc _ = (η * η) * (algebraMap E A x * algebraMap E A y) := by ring
      _ = 0 := by rw [this, zero_mul]
  lin x y := by
    show η * algebraMap E A x * algebraMap E A y = η * algebraMap E A (x * y)
    rw [map_mul, mul_assoc]
  inj x y h := by
    have h0 : η * algebraMap E A x = η * algebraMap E A y := h
    have h' : η * algebraMap E A (x - y) = 0 := by rw [map_sub, mul_sub]; exact sub_eq_zero.2 h0
    by_contra hne
    exact hη0 ((IsUnit.mul_left_eq_zero ((isUnit_iff_ne_zero.2 (sub_ne_zero.2 hne)).map (algebraMap E A))).1 h')

theorem lineEta_k (η : A) (hη0 : η ≠ 0) (hηm : η ∈ maximalIdeal A) (hηk : ∀ m ∈ maximalIdeal A, η * m = 0) (x : E) :
    (lineEta (E := E) η hη0 hηm hηk).k x = η * algebraMap E A x := rfl

theorem Md_lineEta_of_sub_mem_maximalIdeal (η : A) (hη0 : η ≠ 0) (hηm : η ∈ maximalIdeal A) (hηk : ∀ m ∈ maximalIdeal A, η * m = 0)
    {n : Type} {R : Matrix n n A} {r : Matrix n n E}
    (h : ∀ i j, R i j - algebraMap E A (r i j) ∈ maximalIdeal A) : CongruentOnLine (lineEta η hη0 hηm hηk) R r := by
  intro x i j
  show η * algebraMap E A x * R i j = η * algebraMap E A (x * r i j)
  have := hηk _ (h i j)
  calc η * algebraMap E A x * R i j
      = algebraMap E A x * (η * (R i j - algebraMap E A (r i j))) + η * algebraMap E A (x * r i j) := by
        rw [map_mul]; ring
    _ = _ := by rw [this, mul_zero, zero_add]

end loc

def lineEps (E : Type) [Field E] : Line E (DualNumber E) where
  k := (TrivSqZeroExt.inrHom E E).toAddMonoidHom
  sq x y := by simp
               all_goals (first | (simp_all; done) | measurability | linarith | (push_cast; ring1) | (field_simp; done) | (field_simp; ring1) | (simp; ring1) | (norm_cast; done) | (congr 2; done) | (congr!; done) | (ext; rfl) | (funext; simp; done) | (dsimp only; rfl) | cat_disch | tauto | grind | aesop | with_unfolding_all rfl)
  lin x y := by
    show TrivSqZeroExt.inr x * algebraMap E (DualNumber E) y = TrivSqZeroExt.inr (x * y)
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl, mul_comm]
  inj := TrivSqZeroExt.inr_injective

theorem lineEps_k (E : Type) [Field E] (x : E) : (lineEps E).k x = TrivSqZeroExt.inr x := rfl

section oe
variable {p : ℕ} [Fact p.Prime]

theorem mem_Ol' (x : Ql p) : x ∈ Ol p ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe]
  simp

theorem norm_coe_integer_le_one₁₁ {E : Cf p} (o : OE E) : ‖(o : Ql p)‖ ≤ 1 := (mem_Ol' _).1 o.2.2

theorem norm_p' : ‖(p : Ql p)‖ < 1 := by
  have : (p : Ql p) = ((p : ℚ_[p]) : Ql p) := by simp
  rw [this, PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one

def toE (E : Cf p) : OE E →+* E where
  toFun o := ⟨o, o.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem integersToField_apply (E : Cf p) (o : OE E) : toE E o = ⟨o, o.2.1⟩ := rfl

theorem integersToField_injective₅ (E : Cf p) : Function.Injective (toE E) := fun a b h =>
  Subtype.ext (congrArg (fun x : E => (x : Ql p)) h)

theorem integers_padically_separated {E : Cf p} {x : OE E} (h : ∀ j : ℕ, x ∈ Ideal.span {(p : OE E) ^ j}) : x = 0 := by
  by_contra hx
  have hx' : (x : Ql p) ≠ 0 := fun e => hx (Subtype.ext e)
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hx') (norm_p' (p := p))
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (h j)
  have e : (x : Ql p) = (y : Ql p) * (p : Ql p) ^ j := by rw [← hy]; push_cast; rfl
  have : ‖(x : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ j := by
    rw [e, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (norm_coe_integer_le_one₁₁ y)
  exact absurd hj (not_lt.2 this)

theorem red_const {E : Cf p} {A : Type} [CommRing A] [IsLocalRing A] [Algebra E A] {n : Type}
    {R : Matrix n n A} {r : Matrix n n (OE E)}
    (h : ∀ j : ℕ, ∀ᶠ _ in (Filter.hyperfilter ℕ : Filter ℕ), ∀ a b, ∃ o : OE E,
      o - r a b ∈ Ideal.span {(p : OE E) ^ j} ∧ R a b - algebraMap E A ⟨o, o.2.1⟩ ∈ maximalIdeal A) :
    ∀ a b, R a b - algebraMap E A (toE E (r a b)) ∈ maximalIdeal A := by
  intro a b
  have hj : ∀ j : ℕ, ∀ a b, ∃ o : OE E, o - r a b ∈ Ideal.span {(p : OE E) ^ j} ∧
      R a b - algebraMap E A ⟨o, o.2.1⟩ ∈ maximalIdeal A := fun j => (h j).exists.choose_spec
  choose o ho1 ho2 using fun j => hj j a b
  have hall : ∀ j, o j = o 0 := fun j => integersToField_injective₅ E (res_unique (ho2 j) (ho2 0))
  have : o 0 - r a b = 0 := integers_padically_separated fun j => hall j ▸ ho1 j
  rw [sub_eq_zero] at this
  have := ho2 0
  rwa [‹o 0 = r a b›] at this

end oe
end ArtinGaloisProofs.SquareZeroLineRigidity
