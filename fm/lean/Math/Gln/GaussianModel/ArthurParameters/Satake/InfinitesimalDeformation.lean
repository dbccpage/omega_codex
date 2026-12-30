import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Ideal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Nilpotent.Exp

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix
variable {m : Type} {B B' : Type*} [Fintype m] [DecidableEq m] [CommRing B] [Algebra ℂ B] [CommRing B'] [Algebra ℂ B'] (S : Submodule ℂ (Matrix m m ℂ))

variable (B) in
def pointsOf : Submodule B (Matrix m m B) where
  carrier := {Z | ∀ l : B →ₗ[ℂ] ℂ, Z.map l ∈ S}
  zero_mem' := by simp
  add_mem' p q l := Matrix.map_add l (map_add l) .. ▸ add_mem (p l) (q l)
  smul_mem' b _ p l := p (l ∘ₗ .mulLeft ℂ b)

variable (B) in
abbrev lift : Matrix m m ℂ →ₐ[ℂ] Matrix m m B := (Algebra.ofId ℂ B).mapMatrix

variable {S} {X Y Z e : Matrix m m B} {g : m → ℂ} {q : ℂ} {n : ℕ} {I J : Ideal B}

theorem map_lift_mul (l : B →ₗ[ℂ] ℂ) (A : Matrix m m ℂ) : (lift B A * Z).map l = A * Z.map l ∧ (Z * lift B A).map l = Z.map l * A := by
  constructor <;> ext <;> simp [mul_apply, mul_comm (Z _ _), mul_comm (l _), ← Algebra.smul_def]

theorem lift_mem {A} (h : A ∈ S) : lift B A ∈ pointsOf B S := fun l => by convert S.smul_mem (l 1) h; ext; simp [Algebra.algebraMap_eq_smul_one, mul_comm]

variable (S) in
theorem exists_span : ∃ A : m × m → S, ∀ Z ∈ pointsOf B S, Z = ∑ k, Z k.1 k.2 • lift B (A k) := by
  obtain ⟨π, e⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  refine ⟨fun k => π (single k.1 k.2 1), fun Z h => Matrix.ext fun a b => Module.eval_apply_injective ℂ (LinearMap.ext fun l => ?_)⟩
  have : (π (Z.map l)).1 = Z.map l := congr(($e ⟨_, h l⟩).1)
  nth_rw 1 [show Z.map l = ∑ k : m × m, l (Z k.1 k.2) • single k.1 k.2 1 by simpa [Fintype.sum_prod_type] using matrix_eq_sum_single (Z.map l)] at this
  simpa [Matrix.sum_apply, mul_comm (Z _ _), mul_comm (l _), ← Algebra.smul_def, -smul_single] using congr($this a b).symm

theorem over_le (f : Matrix m m B →ₗ[B] Matrix m m B) (h : ∀ A ∈ S, f (lift B A) ∈ pointsOf B S) (k : Z ∈ pointsOf B S) : f Z ∈ pointsOf B S := by
  obtain ⟨A, e⟩ := exists_span (B := B) S
  rw [e Z k, map_sum]; exact sum_mem fun k _ => map_smul f _ _ ▸ Submodule.smul_mem _ _ (h _ (A k).2)

theorem over_pow (h : ∀ A ∈ S, A ^ n = 0) (k : Z ∈ pointsOf B S) : Z ^ n = 0 := by
  obtain ⟨A, e⟩ := exists_span (B := B) S
  let Y := ∑ k, (.X k : MvPolynomial (m × m) ℂ) • lift (MvPolynomial (m × m) ℂ) (A k).1
  have : Y ^ n = 0 := Matrix.ext fun a b => MvPolynomial.funext fun x => by
    have : (MvPolynomial.eval x).mapMatrix (Y ^ n) = 0 := by
      rw [map_pow]; apply h; convert (∑ k, x k • A k).2; ext; simp [Y, Matrix.sum_apply]
    exact congr($this a b).trans (by simp)
  rw [show Z = (MvPolynomial.aeval fun k : m × m => Z k.1 k.2).mapMatrix Y from (e Z k).trans (by ext; simp [Y, Matrix.sum_apply]), ← map_pow, this, map_zero]

theorem scale_mem (h : ∀ A ∈ S, of (fun a b => g a / g b * A a b) ∈ S) (f : ℂ → ℂ) {A} (k : A ∈ S) : of (fun a b => f (g a / g b) * A a b) ∈ S := by
  have e (a b) := (Lagrange.eval_interpolate_at_node (v := id) f (Set.injOn_id _) (Finset.mem_image_of_mem (fun k : m × m => g k.1 / g k.2) (Finset.mem_univ (a, b)))).symm
  generalize Lagrange.interpolate _ id f = p at e
  simp only [id] at e; simp only [e]; clear e
  induction p using Polynomial.induction_on with
  | C c => convert S.smul_mem c k; ext; simp
  | add _ _ p q => convert add_mem p q; ext; simp [add_mul]
  | monomial _ _ p => convert h _ p using 4; simp; ring

theorem mul_mem_matrix (p : X ∈ I.matrix m) (q : Y ∈ J.matrix m) : X * Y ∈ (I * J).matrix m ∧ Y * X ∈ (I * J).matrix m :=
  ⟨fun _ _ => sum_mem fun _ _ => Ideal.mul_mem_mul (p ..) (q ..), fun _ _ => sum_mem fun _ _ => Ideal.mul_mem_mul_rev (p ..) (q ..)⟩

theorem right_mem_matrix (p : X ∈ I.matrix m) (Y) : X * Y ∈ I.matrix m := fun _ _ => sum_mem fun _ _ => I.mul_mem_right _ (p ..)

theorem conj_near (le : I ≤ J) (u : (Matrix m m B)ˣ) (p : u.1 - 1 ∈ I.matrix m) (q : u.1 - 1 - Y ∈ (I * J).matrix m) (r : X - Z ∈ J.matrix m) :
    u * X * u⁻¹ - X - (Y * Z - Z * Y) ∈ (I * J).matrix m := by
  have k := mul_mem_matrix p r
  convert sub_mem (add_mem (sub_mem k.1 k.2) (sub_mem (right_mem_matrix q Z) (Ideal.mul_mem_left _ Z q)))
    (mul_mem_matrix (sub_mem (right_mem_matrix p X) (Ideal.mul_mem_left _ X p)) (Ideal.matrix_monotone m le (right_mem_matrix p u⁻¹.1))).1 using 1
  linear_combination (norm := noncomm_ring) (X + u * X - X * u) * u.mul_inv

variable (B S) in
def normaliser : Subgroup (Matrix m m B)ˣ where
  carrier := {u | ∀ Z ∈ pointsOf B S, u * Z * u⁻¹ ∈ pointsOf B S ∧ u⁻¹ * Z * u ∈ pointsOf B S}
  one_mem' := by simp
  inv_mem' p Z h := (p Z h).symm
  mul_mem' p q Z h := by simpa only [_root_.mul_inv_rev, Units.val_mul, mul_assoc] using And.intro (p _ (q Z h).1).1 (q _ (p Z h).2).2

open IsNilpotent in
theorem exists_exp (nil : IsNilpotent Y) (h : ∀ Z ∈ pointsOf B S, Y * Z - Z * Y ∈ pointsOf B S) : ∃ u ∈ normaliser B S, ∃ R, u.1 - 1 - Y = R * (Y * Y) := by
  let : Algebra ℚ B := ((algebraMap ℂ B).comp (Rat.castHom ℂ)).toAlgebra
  have key {Y : Matrix m m B} (nil : IsNilpotent Y) (h : ∀ Z ∈ pointsOf B S, Y * Z - Z * Y ∈ pointsOf B S) {Z} (k : Z ∈ pointsOf B S) : exp Y * Z * exp (-Y) ∈ pointsOf B S := by
    have e := congr($(exp_add_of_commute (LinearMap.commute_mulLeft_right (R := ℚ) Y (-Y)) ((LinearMap.isNilpotent_mulLeft_iff ℚ _).2 nil)
      ((LinearMap.isNilpotent_mulRight_iff ℚ _).2 nil.neg)) Z)
    have side {Y : Matrix m m B} (nil : IsNilpotent Y) (Z) : exp (LinearMap.mulLeft ℚ Y) Z = exp Y * Z ∧ exp (LinearMap.mulRight ℚ Y) Z = Z * exp Y := by
      obtain ⟨k, nil⟩ := nil
      rw [exp_eq_sum nil, exp_eq_sum (k := k) (by simp [nil]), exp_eq_sum (k := k) (by simp [nil])]; simp [Finset.mul_sum, Finset.sum_mul]
    rw [Module.End.mul_apply, (side nil _).1, (side nil.neg _).2, ← mul_assoc] at e
    rw [← e, exp, LinearMap.sum_apply]
    exact sum_mem fun i _ => Submodule.smul_mem ((pointsOf B S).restrictScalars ℚ) (i.factorial : ℚ)⁻¹ (Module.End.pow_apply_mem_of_forall_mem (p := (pointsOf B S).restrictScalars ℚ) (f' := LinearMap.mulLeft ℚ Y + LinearMap.mulRight ℚ (-Y)) i (by simpa [sub_eq_add_neg] using h) _ k)
  obtain ⟨k, z⟩ := id nil
  refine ⟨⟨_, _, exp_mul_exp_neg_self nil, exp_neg_mul_exp_self nil⟩, fun Z k => ⟨key nil h k, ?_⟩, ∑ i ∈ .range k, ((i + 2).factorial : ℚ)⁻¹ • Y ^ i, ?_⟩
  · simpa using key nil.neg (fun Z k => by simpa [neg_add_eq_sub] using neg_mem (h Z k)) k
  · simp [exp_eq_sum (pow_eq_zero_of_le (k.le_add_right 2) z), Finset.sum_range_succ', Finset.sum_mul, _root_.pow_succ, mul_assoc]

variable (S g q n) in
structure Short : Prop where
  ne (a) : g a ≠ 0
  stable : ∀ A ∈ S, of (fun a b => g a / g b * A a b) ∈ S
  pow : ∀ A ∈ S, (∀ a b, g a ≠ q * g b → A a b = 0) → A ^ n = 0

theorem Short.artin (h : Short S g q n) {N} (nil : J ^ N = ⊥) {X} (normal : X ∈ normaliser B S) (near : X.1 - lift B (diagonal g) ∈ J.matrix m)
    (mem : e ∈ pointsOf B S) (rel : X * e = q • (e * X)) : e ^ n = 0 := by
  suffices ∀ j, N ≤ j + N → (∀ a b, g a ≠ g b → X.1 a b ∈ J ^ (j + 1)) → e ^ n = 0 from
    this 0 (by simp) fun a b ne => by simpa [ne_of_apply_ne g ne] using near a b
  intro j
  generalize hk : j + N = k; obtain ⟨k, rfl⟩ : ∃ i, k = j + i := ⟨N, hk.symm⟩; clear hk
  induction k generalizing j X e with
  | zero =>
    intro le off
    have off (a b) (ne : (X.1 - lift B (diagonal g)) a b ≠ 0) : g a = g b := by
      contrapose! ne; simpa [nil, ne_of_apply_ne g ne] using Ideal.pow_le_pow_right (show N ≤ j + 1 by omega) (off a b ne)
    have z (k a b) (ne : g a ≠ q * g b) : e a b ∈ J ^ k := by
      induction k generalizing a b with
      | zero => simp
      | succ k ih =>
      have : lift B (diagonal g) * e - q • (e * lift B (diagonal g)) = q • (e * (X - lift B (diagonal g))) - (X - lift B (diagonal g)) * e := by
        rw [mul_sub, sub_mul, rel]; module
      generalize X.1 - _ = D at this off near
      rw [← Submodule.smul_mem_iff' _ (Units.mk0 _ (sub_ne_zero.2 ne))]
      convert show (q • (e * D) - D * e) a b ∈ J ^ (k + 1) from sub_mem (Submodule.smul_of_tower_mem _ q (sum_mem fun c _ => ?_)) (sum_mem fun c _ => ?_)
      · rw [← this]; simp; simp [Algebra.smul_def]; ring
      · by_cases z : D c b = 0; simp [z]; exact Ideal.mul_mem_mul (ih a c (off c b z ▸ ne)) (near c b)
      · by_cases z : D a c = 0; simp [z]; exact Ideal.mul_mem_mul_rev (ih c b (off a c z ▸ ne)) (near a c)
    exact over_pow (S := S ⊓ ⨅ (a) (b) (_ : g a ≠ q * g b), (entryLinearMap ℂ ℂ a b).ker) (by simpa using h.pow) fun l =>
      ⟨mem l, by simp +contextual [show ∀ a b, g a ≠ q * g b → e a b = 0 by simpa [nil] using z N]⟩
  | succ k ih =>
  intro le off
  have sub : J ^ (j + 1) ≤ J := Ideal.pow_le_self j.succ_ne_zero
  have ne := h.ne
  let G : (Matrix m m B)ˣ := .map (lift B).toMonoidHom ⟨diagonal g, diagonal g⁻¹, by simp [ne], by simp [ne]⟩
  have hG : G ∈ normaliser B S := fun Z k => ⟨over_le (.mulLeftRight B (G.1, G⁻¹.1)) (fun A k => by
      convert lift_mem (B := B) (h.stable A k); ext; simp [G, div_eq_mul_inv]; ring) k,
    over_le (.mulLeftRight B (G⁻¹.1, G.1)) (fun A k => by convert lift_mem (B := B) (scale_mem h.stable (·⁻¹) k); ext; simp [G, div_eq_mul_inv]; ring) k⟩
  let T : Submodule ℂ (Matrix m m ℂ) := ⨅ A ∈ S, S.comap (.mulRight ℂ A - .mulLeft ℂ A)
  have hT (Y) : Y ∈ T ↔ ∀ A ∈ S, Y * A - A * Y ∈ S := by simp [T]
  let D := (G * X * G⁻¹).1 - X
  have eD (a b) : D a b = (g a / g b - 1) • X.1 a b := by simp [D, G, div_eq_mul_inv, Algebra.smul_def]; ring
  have mD : D ∈ (J ^ (j + 1)).matrix m := fun a b => by by_cases z : g a = g b; simp [eD, z, ne]; exact eD a b ▸ Submodule.smul_of_tower_mem _ _ (off a b z)
  obtain ⟨r, kill, keep⟩ : ∃ r : B →ₗ[ℂ] B, (∀ b ∈ J ^ (j + 1) * J, r b = 0) ∧ ∀ b, r b - b ∈ J ^ (j + 1) * J := by
    let K := (J ^ (j + 1) * J).restrictScalars ℂ
    obtain ⟨s, e⟩ := K.mkQ.exists_rightInverse_of_surjective K.range_mkQ
    exact ⟨s ∘ₗ K.mkQ, fun b k => by simp [(Submodule.Quotient.mk_eq_zero K).2 k], fun b => (Submodule.Quotient.eq K).1 congr($e (K.mkQ b))⟩
  have lie (l : B →ₗ[ℂ] ℂ) : (G⁻¹.1 * D).map (l ∘ₗ r) ∈ T := (hT _).2 fun A k => by
    have e : (X⁻¹ * (G * X * G⁻¹)).1 - 1 = X⁻¹.1 * D := by simp [D, mul_sub]
    have p := conj_near sub (Y := G⁻¹.1 * D) (X := lift B A) (Z := lift B A) _ (e ▸ Ideal.mul_mem_left _ _ mD) (by
      convert (mul_mem_matrix mD (Ideal.mul_mem_left _ (-X⁻¹.1) (right_mem_matrix (X := X.1 - G.1) near G⁻¹.1))).2 using 1
      simp only [e, sub_mul, mul_sub, neg_mul, Units.mul_inv, Units.inv_mul_cancel_left, mul_one]; abel) (by simp)
    convert sub_mem (mul_mem (inv_mem normal) (mul_mem (mul_mem hG normal) (inv_mem hG)) _ (lift_mem k)).1 (lift_mem k) (l ∘ₗ r) using 1
    rw [← (map_lift_mul ..).1, ← (map_lift_mul ..).2, ← Matrix.map_sub _ (map_sub _)]
    exact Matrix.ext fun a b => congrArg l (sub_eq_zero.1 ((map_sub r ..).symm.trans (kill _ (p a b)))).symm
  let W : Matrix m m B := of fun a b => (g a - g b)⁻¹ • r (X.1 a b)
  have hW : W ∈ pointsOf B T := fun l => by
    convert scale_mem (g := g) (fun Y p => (hT _).2 fun A k => ?_) (fun z => z / (z - 1) ^ 2) (lie l)
    · ext a b; simp [W, G, ← Algebra.smul_def, eD]
      have := ne a; have := ne b; by_cases z : g a - g b = 0; simp [sub_eq_zero.1 z, ne]; field_simp
    convert h.stable _ ((hT _).1 p _ (scale_mem h.stable (·⁻¹) k)); ext a b
    simp only [Matrix.sub_apply, mul_apply, of_apply, mul_sub, Finset.mul_sum]; congr! 2 with c _ c <;> field_simp [ne]
  have mW : W ∈ (J ^ (j + 1)).matrix m := fun a b => by
    by_cases z : g a = g b; simp [W, z]; exact Submodule.smul_of_tower_mem _ _ (by simpa using add_mem (Ideal.mul_le_left (keep (X.1 a b))) (off a b z))
  have pow (k : ℕ) : W ^ k ∈ (J ^ k).matrix m := by
    induction k with
    | zero => simp
    | succ k ih => exact (mul_mem_matrix ih (Ideal.matrix_monotone m sub mW)).1
  obtain ⟨u, hu, R, eu⟩ := exists_exp (S := S) (Y := W) ⟨N, by simpa [nil] using pow N⟩ fun Z => over_le (LinearMap.mulLeft B W - LinearMap.mulRight B W) fun A k l => by
    convert (hT _).1 (hW l) A k; rw [← (map_lift_mul ..).1, ← (map_lift_mul ..).2, ← Matrix.map_sub _ (map_sub _)]; rfl
  have mu : u.1 - 1 - W ∈ (J ^ (j + 1) * J).matrix m := eu ▸ Ideal.mul_mem_left _ R (mul_mem_matrix mW (Ideal.matrix_monotone m sub mW)).1
  have c := conj_near sub u (by simpa using add_mem (Ideal.matrix_monotone m Ideal.mul_le_left mu) mW) mu near
  have mW := Ideal.matrix_monotone m sub mW
  have := ih (X := u * X * u⁻¹) (e := u * e * u⁻¹) (mul_mem (mul_mem hu normal) (inv_mem hu)) (by
      convert add_mem (add_mem (Ideal.matrix_monotone m Ideal.mul_le_right c) near) (sub_mem (right_mem_matrix mW (lift B (diagonal g))) (Ideal.mul_mem_left _ (lift B (diagonal g)) mW)) using 1
      simp only [Units.val_mul]; abel) (hu e mem).1 (by simpa [mul_assoc, -coe_units_inv] using congr(u * $rel * u⁻¹)) (j + 1) (by omega) fun a b n => by
    rw [pow_succ J (j + 1)]; convert Ideal.sub_mem (J ^ (j + 1) * J) (c a b) (keep (X.1 a b)) using 1
    have : (W * lift B (diagonal g) - lift B (diagonal g) * W) a b = -((g a - g b) • W a b) := by simp [Algebra.smul_def (g a - g b)]; ring
    rw [Matrix.sub_apply, this]; simp [W, sub_ne_zero.2 n]; ring
  rwa [Units.conj_pow, Units.mul_left_eq_zero, Units.mul_right_eq_zero] at this

variable (S q) in
structure Solves (X e : Matrix m m B) : Prop where
  normal : ∀ A ∈ S, X.det • (X * lift B A * X.adjugate) ∈ pointsOf B S ∧ X.det • (X.adjugate * lift B A * X) ∈ pointsOf B S
  mem : e ∈ pointsOf B S
  rel : X * e = q • (e * X)

theorem solves_map (f : B →ₐ[ℂ] B') : (Solves S q X e → Solves S q (f.mapMatrix X) (f.mapMatrix e)) ∧
    (Function.Injective f → Solves S q (f.mapMatrix X) (f.mapMatrix e) → Solves S q X e) := by
  have eq (Y Z : Matrix m m B) (A : Matrix m m ℂ) : (f.mapMatrix X).det • (f.mapMatrix Y * lift B' A * f.mapMatrix Z) = f.mapMatrix (X.det • (Y * lift B A * Z)) := by
    rw [← f.map_det]; ext; simp [mul_apply]
  refine ⟨fun h => ?_, fun inj h => ?_⟩
  · have map {Z} (k : Z ∈ pointsOf B S) : f.mapMatrix Z ∈ pointsOf B' S := fun l => k (l ∘ₗ f.toLinearMap)
    exact ⟨fun A k => by simpa only [← f.map_adjugate, eq] using (h.normal A k).imp map map, map h.mem, by simp only [← map_mul, h.rel, map_smul]⟩
  obtain ⟨r, k⟩ := f.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  have map {Z} (h : f.mapMatrix Z ∈ pointsOf B' S) : Z ∈ pointsOf B S := fun l => by convert h (l ∘ₗ r) using 1; ext a b; exact congr(l ($k (Z a b))).symm
  exact ⟨fun A k => And.imp map map (by simpa only [← f.map_adjugate, eq] using h.normal A k), map h.mem,
    map_injective inj (show f.mapMatrix _ = f.mapMatrix _ by simp only [map_mul, h.rel, map_smul])⟩

theorem Short.mem_pow (h : Short S g q n) (s : Solves S q X e) (near : ∀ a b, (X - lift B (diagonal g)) a b ∈ J) (a b) (N : ℕ) : (e ^ n) a b ∈ J ^ N := by
  let f := Ideal.Quotient.mkₐ ℂ (J ^ N)
  have nil : J.map f ^ N = ⊥ := (Ideal.map_pow ..).symm.trans (Ideal.map_quotient_self _)
  have near : f.mapMatrix X - lift _ (diagonal g) ∈ (J.map f).matrix m := fun a b => Ideal.mem_map_of_mem f (near a b)
  have s := (solves_map (B' := B ⧸ J ^ N) f).1 s
  generalize f.mapMatrix X = Y at near s
  have unit : IsUnit Y.det := (IsNilpotent.isUnit_quotient_mk_iff (I := J.map f) ⟨N, nil⟩).1 <| by
    rw [RingHom.map_det, show (Ideal.Quotient.mk _).mapMatrix Y = lift _ (diagonal g) from Matrix.ext fun a b => Ideal.Quotient.eq.2 (near a b), ← AlgHom.map_det]
    exact .map _ (by simp [Finset.prod_eq_zero_iff, h.ne])
  obtain ⟨Y, rfl⟩ := (isUnit_iff_isUnit_det _).2 unit
  have adj : Y.1.adjugate = Y.1.det • Y⁻¹.1 := by rw [← Y.inv_mul_cancel_left (adjugate _), mul_adjugate]; simp
  have k := s.normal
  simp only [adj, mul_smul_comm, smul_mul_assoc, Submodule.smul_mem_iff_of_isUnit _ unit] at k
  have := h.artin nil (fun Z p => ⟨over_le (.mulLeftRight _ (Y.1, Y⁻¹.1)) (fun A p => (k A p).1) p, over_le (.mulLeftRight _ (Y⁻¹.1, Y.1)) (fun A p => (k A p).2) p⟩) near s.mem s.rel
  rw [← map_pow] at this; exact Ideal.Quotient.eq_zero_iff_mem.1 congr($this a b)

theorem Short.exists_poly (h : Short S g q n) (s : Solves S q X e) :
    ∃ f : MvPolynomial (m × m) ℂ, f.aeval (fun k => diagonal g k.1 k.2) ≠ 0 ∧ f.aeval (fun k => X k.1 k.2) • e ^ n = 0 := by
  let R := MvPolynomial (m × m ⊕ m × m) ℂ
  let φ : R →ₐ[ℂ] Polynomial B := MvPolynomial.aeval (Sum.elim (fun k => .C (X k.1 k.2)) fun k => .X * .C (e k.1 k.2))
  let z : R →ₐ[ℂ] MvPolynomial (m × m) ℂ := MvPolynomial.aeval (Sum.elim .X 0)
  let π := Ideal.Quotient.mkₐ ℂ (RingHom.ker φ)
  let J := (RingHom.ker ((MvPolynomial.aeval fun k : m × m => diagonal g k.1 k.2).comp z)).map π
  let X' : Matrix m m _ := of fun a b => π (.X (.inl (a, b))); let e' : Matrix m m _ := of fun a b => π (.X (.inr (a, b)))
  have he : (Ideal.kerLiftAlg φ).mapMatrix e' = (.X : Polynomial B) • (IsScalarTower.toAlgHom ℂ B _).mapMatrix e := by ext : 1; simp [e', π, φ, R, -Polynomial.X_mul_C]
  have s : Solves S q X' e' := (solves_map _).2 (Ideal.kerLiftAlg_injective φ) <| by
    have s := (solves_map (IsScalarTower.toAlgHom ℂ B (Polynomial B))).1 s
    rw [he, show (Ideal.kerLiftAlg φ).mapMatrix X' = (IsScalarTower.toAlgHom ℂ B _).mapMatrix X by ext : 1; simp [X', π, φ, R]]
    exact ⟨s.normal, Submodule.smul_mem _ _ s.mem, by rw [mul_smul_comm, s.rel, smul_mul_assoc, smul_comm]⟩
  have near (a b) : (X' - lift (R ⧸ RingHom.ker φ) (diagonal g)) a b ∈ J := Ideal.mem_map_of_mem π (x := .X (.inl (a, b)) - .C (diagonal g a b)) (by simp [z, R])
  have small := h.mem_pow s near
  have key (k : m × m) : ∃ f : MvPolynomial (m × m) ℂ, f.aeval (fun k => diagonal g k.1 k.2) ≠ 0 ∧ f.aeval (fun k => X k.1 k.2) * (e ^ n) k.1 k.2 = 0 := by
    obtain ⟨⟨r, p⟩, eq⟩ := (J.mem_iInf_smul_pow_eq_bot_iff ((e' ^ n) k.1 k.2)).1 (by simpa using small k.1 k.2)
    obtain ⟨r, p, rfl⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).1 p
    have c : (φ r).coeff 0 = (z r).aeval fun k => X k.1 k.2 := by
      clear * -
      induction r using MvPolynomial.induction_on with
      | C => simp [φ, z, R]
      | add _ _ p q => simp [p, q]
      | mul_X _ k p => simp only [map_mul, Polynomial.mul_coeff_zero, p]; cases k <;> simp [φ, z, R]
    clear_value e'
    have v : Ideal.kerLiftAlg φ ((e' ^ n) k.1 k.2) = .X ^ n * .C ((e ^ n) k.1 k.2) := by
      have := congr($he ^ n); rw [smul_pow, ← map_pow, ← map_pow] at this; exact congr($this k.1 k.2)
    have := congr((Ideal.kerLiftAlg φ $eq).coeff n)
    exact ⟨z r - 1, by simp_all only [RingHom.mem_ker, AlgHom.comp_apply, map_sub, map_one]; simp, by
      simpa [v, π, ← mul_assoc, Polynomial.coeff_mul_X_pow', c, sub_mul, sub_eq_zero] using this⟩
  choose f p z using key
  exact ⟨∏ k, f k, by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun k _ => p k, Matrix.ext fun a b => by
    simp [← Finset.prod_erase_mul _ _ (Finset.mem_univ (a, b)), mul_assoc, z (a, b)]⟩

end ArthurParameters.Satake
