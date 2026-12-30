import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.MatrixCoefficientDefs
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials
open IsLocalRing
open MonoidAlgebra (single)
variable {P B : Type*} [Monoid P] {U R R' : Type} [CommRing U] [CommRing R] [CommRing R'] [Ring B] [Algebra R B]

section
variable {v : P → R} {g : MonoidAlgebra R P} (x : U →+* R) (φ : R →+* R')
theorem ev_apply : ev v g = g.coeff.sum fun T a => a * v T := rfl
@[simp] theorem ev_single (T a) : ev v (single T a) = a * v T := by simp [ev_apply]
@[simp] theorem ev_one : ev v 1 = v 1 := (ev_single 1 1).trans (one_mul _)
@[simp] theorem mp_single (T : P) (a) : mp x (single T a) = single T (x a) := MonoidAlgebra.mapRingHom_single ..
@[simp] theorem coeff_mp (g : MonoidAlgebra U P) (T) : (mp x g).coeff T = x (g.coeff T) := by simp [mp]
theorem mp_mp (g : MonoidAlgebra U P) : mp φ (mp x g) = mp (φ.comp x) g := by ext; simp
theorem mp_smul (a : U) (g : MonoidAlgebra U P) : mp x (a • g) = x a • mp x g := by ext; simp
theorem ev_mp (g) : ev (φ ∘ v) (mp φ g) = φ (ev v g) := by
  induction g using MonoidAlgebra.induction_linear <;> simp [*]
theorem ev_sum (g : MonoidAlgebra U P) : ev v (mp x g) = g.coeff.sum fun T a => x a * v T := by
  rw [ev_apply, show (mp x g).coeff = g.coeff.mapRange x x.map_zero by ext; simp, Finsupp.sum_mapRange_index (by simp)]
theorem mp_aeval (g : MonoidAlgebra U P) (Q : Polynomial U) : mp x (Polynomial.aeval g Q) = Polynomial.aeval (mp x g) (Q.map x) :=
  Polynomial.map_aeval_eq_aeval_map (RingHom.ext fun _ => by simp) _ _

theorem slim_ev_of_rank_one_identity (u : IsUnit (ev v g)) (h : ∀ T T' : P, ev v (single T 1 * g * single T' 1) * ev v g = ev v (single T 1 * g) * ev v (g * single T' 1)) : IsRankOneElement (ev v) g := by
  refine ⟨u, fun x y => ?_⟩
  induction x using MonoidAlgebra.induction_on with
  | of T =>
    induction y using MonoidAlgebra.induction_on with
    | of T' => exact h T T'
    | add _ _ a b => simp only [mul_add, map_add, add_mul, a, b]
    | smul r _ a => simp only [mul_smul_comm, map_smul, smul_mul_assoc, a]
  | add _ _ a b => simp only [map_add, add_mul, a, b]
  | smul r _ a => simp only [map_smul, smul_mul_assoc, a]

theorem isCoef_of [IsLocalRing R] (o : v 1 = 1) (h : ∀ T T', residue R (v (T * T')) = residue R (v T) * residue R (v T')) : IsCoef (ev v) := by
  refine ⟨ev_one.trans o, fun x y => ?_⟩
  induction x using MonoidAlgebra.induction_linear with
  | single T a =>
    induction y using MonoidAlgebra.induction_linear with
    | single T' c => simp only [MonoidAlgebra.single_mul_single, ev_single, map_mul, h]; ring
    | add _ _ a b => simp only [mul_add, map_add, a, b]
    | zero => simp
  | add _ _ a b => simp only [map_add, add_mul, a, b]
  | zero => simp

theorem IsRankOneElement.map (h : IsRankOneElement (ev v) g) : IsRankOneElement (ev (φ ∘ v)) (mp φ g) := slim_ev_of_rank_one_identity (ev_mp φ g ▸ h.1.map φ) fun T T' => by
  simpa only [map_mul, ← ev_mp, mp_single, map_one] using congrArg φ (h.2 (single T 1) (single T' 1))
theorem IsRankOneElement.of_map {φ : R →+* R'} (h : IsRankOneElement (ev (φ ∘ v)) (mp φ g)) (i : Function.Injective φ) (u : IsUnit (ev v g)) : IsRankOneElement (ev v) g :=
  ⟨u, fun x y => i (by simpa only [map_mul, ← ev_mp] using h.2 _ _)⟩
end

variable {v v' : B →ₗ[R] R} {g g' F f : B}
theorem form_spec (u : IsUnit (v (g * g))) (T) : form v g T * v (g * g) = v (g * T * g) := Ring.inverse_mul_cancel_right _ _ u
theorem form_iff (u : IsUnit (v (g * g))) (T) (a c : R) : c * form v g T = a ↔ c * v (g * T * g) = a * v (g * g) := by
  rw [← form_spec u T, ← mul_assoc, u.mul_left_inj]
theorem form_one (u : IsUnit (v (g * g))) : form v g 1 = 1 := by rw [form, mul_one, Ring.mul_inverse_cancel _ u]
theorem form_add (T T') : form v g (T + T') = form v g T + form v g T' := by simp only [form, mul_add, add_mul, map_add]
theorem form_smul (a : R) (T) : form v g (a • T) = a * form v g T := by simp [form, mul_assoc]
theorem form_map {v : P → R} {g} (φ : R →+* R') (u : IsUnit (ev v (g * g))) (T) : form (ev (φ ∘ v)) (mp φ g) (mp φ T) = φ (form (ev v) g T) := by
  have k := u.map φ
  refine k.mul_left_inj.1 ?_
  rw [← map_mul, form_spec u]
  simp only [← ev_mp, map_mul] at k ⊢
  exact form_spec k _

theorem IsRankOneElement.rankOne_sandwich_mul (h : IsRankOneElement v g) (x T y) : v (x * (g * T * g) * y) * v g = v (g * T * g) * v (x * g * y) := h.1.mul_left_inj.1 <| by
  have a := h.2 x (T * g * y); have b := h.2 (g * T) y; have c := h.2 x y
  simp only [mul_assoc] at a b c ⊢
  linear_combination v g * a + v (x * g) * b - v (g * (T * g)) * c
theorem IsRankOneElement.cross (h : IsRankOneElement v g) (x y x' y') : v (x * g * y) * v (x' * g * y') = v (x * g * y') * v (x' * g * y) := (h.1.mul h.1).mul_left_inj.1 <| by
  rw [mul_mul_mul_comm, h.2, h.2, mul_mul_mul_comm _ _ (v g), h.2, h.2]; ring

variable [IsLocalRing R] (c : IsCoef v)
include c
theorem IsCoef.unit_mul (a : IsUnit (v g)) (b : IsUnit (v g')) : IsUnit (v (g * g')) := .of_map (residue R) _ (c.mul _ _ ▸ (a.map _).mul (b.map _))
def IsCoef.hom : B →+* ResidueField R := ⟨⟨⟨fun x => residue R (v x), by simp [c.one]⟩, c.mul⟩, by simp, by simp⟩
theorem IsCoef.res_aeval (f : B) (Q : Polynomial R) : residue R (v (Polynomial.aeval f Q)) = residue R (Q.eval (v f)) := by
  induction Q using Polynomial.induction_on' with
  | add _ _ a b => simp only [map_add, Polynomial.eval_add, a, b]
  | monomial k a => rw [Polynomial.aeval_monomial, ← Algebra.smul_def, map_smul, Polynomial.eval_monomial, smul_eq_mul, map_mul, map_mul, RingHom.map_pow]; exact congrArg _ (map_pow c.hom f k)
theorem IsCoef.res_form (u : IsUnit (v g)) (T) : residue R (form v g T) = residue R (v T) := ((c.unit_mul u u).map (residue R)).mul_left_inj.1 <| by
  rw [← map_mul, form_spec (c.unit_mul u u)]; simp only [c.mul]; ring
theorem IsRankOneElement.sq (h : IsRankOneElement v g) : IsUnit (v (g * g)) := c.unit_mul h.1 h.1

theorem IsRankOneElement.form_eq (h : IsRankOneElement v g) (x T y) : v (x * (g * T * g) * y) = form v g T * v (x * (g * g) * y) := h.1.mul_left_inj.1 <| by
  have := h.rankOne_sandwich_mul x 1 y
  rw [mul_one] at this
  rw [h.rankOne_sandwich_mul, mul_assoc (form ..), this, ← mul_assoc, form_spec (h.sq c)]

theorem IsRankOneElement.mul (h : IsRankOneElement v g) (u : IsUnit (v F)) : IsRankOneElement v (F * g * F) :=
  ⟨c.unit_mul (c.unit_mul u h.1) u, fun x y => by simpa only [mul_assoc] using h.cross (x * F) (F * y) F F⟩
theorem IsRankOneElement.form_mul (h : IsRankOneElement v g) (u : IsUnit (v F)) (T) : form v g (F * F) * form v (F * g * F) T = form v g (F * T * F) := by
  rw [form_iff ((h.mul c u).sq c)]
  have a := h.form_eq c F (F * T * F) F; have b := h.form_eq c F (F * F) F
  simp only [mul_assoc] at a b ⊢
  rw [a, b]; ring

theorem IsRankOneElement.form_comm (h : IsRankOneElement v g) (h' : IsRankOneElement v g') (k : Commute g g') (T) : form v g T = form v g' T :=
  (c.unit_mul (c.unit_mul h'.1 (h.sq c)) h'.1).mul_left_inj.1 <| by
    have a := h.form_eq c g' T g'; have b := h'.form_eq c g T g
    simp only [mul_assoc, k.left_comm, k.eq] at a b ⊢
    rw [← a, b]

theorem IsRankOneElement.form_eigen (h : IsRankOneElement v g) (k : Commute g f) (T) : form v g (f * T) = form v g f * form v g T ∧ form v g (T * f) = form v g f * form v g T := by
  have u := c.unit_mul h.1 (h.sq c)
  have a := h.form_eq c g (f * T) 1; have b := h.form_eq c 1 f (T * g); have d := h.form_eq c g T 1
  have a' := h.form_eq c 1 (T * f) g; have b' := h.form_eq c (g * T) f 1; have d' := h.form_eq c 1 T g
  simp only [mul_assoc, one_mul, mul_one, k.left_comm, k.eq] at a b d a' b' d'
  exact ⟨u.mul_left_inj.1 (by rw [← a, b, d, mul_assoc]), u.mul_left_inj.1 (by rw [← a', b', d', mul_assoc])⟩

variable (k : Akin v v') (o : v' 1 = 1)
include k o
theorem Akin.res (T) : residue R (v' T) = residue R (v T) := by
  obtain ⟨α, β, k⟩ := k
  have := congrArg (residue R) o
  simp only [k, mul_one, c.mul, map_one] at this ⊢
  linear_combination residue R (v T) * this
theorem Akin.isCoef : IsCoef v' := ⟨o, by simpa only [k.res c o] using c.mul⟩
theorem Akin.isRankOneElement_and_form_eq (h : IsRankOneElement v g) : IsRankOneElement v' g ∧ ∀ T, form v' g T = form v g T := by
  have u : IsUnit (v' g) := .of_map (residue R) _ (k.res c o g ▸ h.1.map _)
  have u₂ := (k.isCoef c o).unit_mul u u
  obtain ⟨α, β, k⟩ := k
  refine ⟨⟨u, fun x y => by simpa only [k, mul_assoc] using h.cross (α * x) (y * β) α β⟩, fun T => u₂.mul_left_inj.1 ?_⟩
  rw [form_spec u₂, k, k, h.form_eq c]

end ArtinAllFields.EF.Rat.ThinPolynomials
