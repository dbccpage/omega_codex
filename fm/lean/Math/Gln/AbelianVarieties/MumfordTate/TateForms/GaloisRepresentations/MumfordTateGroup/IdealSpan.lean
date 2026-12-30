import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorForms.SubspaceAsLine

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

section
open Polynomial
variable {J : Type} [Fintype J] [DecidableEq J]

theorem der_ev_eq_sum {S : Type} [CommRing S] (w : Ten S J n) (R Y : Mat S n) (I : J → Fin n) :
    der Y (ev w R) I = ∑ i : J → Fin n, w i * ∑ s,
      (∏ t ∈ Finset.univ.erase s, R (i t) (I t)) * (R * Y) (i s) (I s) := by
  have e : ∀ (s : J) (a : Fin n) (i : J → Fin n), ∏ t, R (i t) (Function.update I s a t)
      = (∏ t ∈ Finset.univ.erase s, R (i t) (I t)) * R (i s) a := fun s a i => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ s), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun t ht => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
  simp only [der, ev, e, Finset.sum_mul, Finset.mul_sum, mul_apply, mul_assoc]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (J → Fin n)))]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_comm

theorem ev_one_add_smul_mem_of_idempotent {T : Type} [Finite T] (Z : Submodule ℂ (T → Ten ℂ J n)) {E : Mat ℂ n}
    (hE : E * E = E) (h : ∀ w ∈ Z, (fun c => der E (w c)) ∈ Z) (t : ℂ) :
    ∀ w ∈ Z, (fun c => ev (w c) (1 + t • E)) ∈ Z := by
  intro w hw
  let R : Mat ℂ[X] n := 1 + (X : ℂ[X]) • E.map C
  let F : T → Ten ℂ[X] J n := fun c => ev (fun i => C (w c i)) R
  have hR : ∀ a b, (R * E.map C) a b = (1 + X) * derivative (R a b) := fun a b => by
    have : R * E.map C = (1 + X : ℂ[X]) • E.map C := by
      rw [add_mul, one_mul, smul_mul_assoc, ← Matrix.map_mul, hE, add_smul, one_smul]
    rw [this]
    by_cases e : a = b <;> simp [R, one_apply, e]
  have ode : ∀ c I, der (E.map C) (F c) I = (1 + X) * derivative (F c I) := fun c I => by
    rw [der_ev_eq_sum]
    simp only [F, ev, hR, derivative_sum, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_prod_finset, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by ring
  have evl : ∀ (x : ℂ) c I, (F c I).eval x = ev (w c) (1 + x • E) I := fun x c I => by
    have := congrFun (ev_map (evalRingHom x) (fun i => C (w c i)) R) I
    refine this.trans ?_
    congr 1
    · funext i
      simp
    · ext a b
      by_cases e : a = b <;> simp [R, one_apply, e] <;> ring
  have co : ∀ k : ℕ, (fun c I => (F c I).coeff k) ∈ Z := by
    intro k
    induction k with
    | zero =>
      convert hw using 3 with c I
      rw [coeff_zero_eq_eval_zero, evl, zero_smul, add_zero, ev_one]
    | succ k ih =>
      have k0 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      convert Z.smul_mem ((k : ℂ) + 1)⁻¹ (Z.sub_mem (h _ ih) (Z.smul_mem (k : ℂ) ih)) using 3
        with c I
      have e1 : (der (E.map C) (F c) I).coeff k = der E (fun I => (F c I).coeff k) I := by
        simp [der]
      have e2 : (X * derivative (F c I)).coeff k = k * (F c I).coeff k := by
        cases k <;> simp [coeff_derivative, mul_comm]
      rw [ode, add_mul, one_mul, coeff_add, e2, coeff_derivative] at e1
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← e1]
      field_simp
      ring
  obtain ⟨N, hN⟩ := (Set.finite_range fun x : T × (J → Fin n) => (F x.1 x.2).natDegree).bddAbove
  convert Z.sum_mem (t := Finset.range (N + 1)) fun k _ => Z.smul_mem (t ^ k) (co k) using 1
  funext c I
  rw [← evl, eval_eq_sum_range' (Nat.lt_succ_of_le (hN ⟨(c, I), rfl⟩))]
  simp [Finset.sum_apply, mul_comm]
end

variable {δ : ℕ}

abbrev tensorFamily (S : Type) (δ n : ℕ) := (Fin δ → Fin (n + 1)) → Ten S (Fin δ) (n + 1)

noncomputable def tensorFamilyDerivation {S : Type} [CommRing S] : Mat S n →ₗ[S] tensorFamily S δ n →ₗ[S] tensorFamily S δ n :=
  LinearMap.mk₂ S (fun X w c => der (plus X 0) (w c))
    (fun X Y w => by
      have := plus_add X Y 0 0
      rw [add_zero] at this
      funext c I
      simp [this, der, mul_add, Finset.sum_add_distrib])
    (fun t X w => by
      have := plus_smul t X 0
      rw [mul_zero] at this
      funext c I
      simp [this, der, Finset.mul_sum, mul_left_comm])
    (fun X w w' => by
      funext c I
      simp [der, add_mul, Finset.sum_add_distrib])
    (fun t X w => by
      funext c I
      simp [der, Finset.mul_sum, mul_assoc])

noncomputable def tensorFamilyFunctional (S : Type) [Field S] [CharZero S] :
    List (Mat ℚ n) → tensorFamily S δ n →ₗ[S] S
  | [] =>
    { toFun := fun w => ∑ c, w c c
      map_add' := fun _ _ => by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [Finset.mul_sum] }
  | X :: l => tensorFamilyFunctional S l ∘ₗ tensorFamilyDerivation (X.map (↑))

theorem tensorFamilyFunctional_ratCast (S : Type) [Field S] [CharZero S] (l : List (Mat ℚ n)) :
    ∀ y : tensorFamily ℚ δ n, tensorFamilyFunctional S l (fun c i => (y c i : S)) = (tensorFamilyFunctional ℚ l y : ℚ) := by
  induction l with
  | nil => intro y; simp [tensorFamilyFunctional]
  | cons X l ih =>
    intro y
    refine Eq.trans ?_ (ih (tensorFamilyDerivation (S := ℚ) (X.map Rat.cast) y))
    rw [tensorFamilyFunctional, LinearMap.comp_apply]
    refine congrArg (tensorFamilyFunctional S l) (funext fun c => ?_)
    have := der_map (Rat.castHom S) (y c) (plus X 0)
    rw [plus_map, map_zero] at this
    exact this.symm

noncomputable def tensorFamilyCoefficient (l : List (Mat ℚ n)) (x : (Fin δ → Fin (n + 1)) × (Fin δ → Fin (n + 1))) :
    ℚ := tensorFamilyFunctional ℚ l (Pi.single x.1 (Pi.single x.2 1))

theorem sum_tensorFamilyCoefficient_mul (S : Type) [Field S] [CharZero S] (l : List (Mat ℚ n)) (w : tensorFamily S δ n) :
    ∑ x : (Fin δ → Fin (n + 1)) × (Fin δ → Fin (n + 1)),
      (tensorFamilyCoefficient l x : S) * w x.1 x.2 = tensorFamilyFunctional S l w := by
  simp only [tensorFamilyCoefficient, ← tensorFamilyFunctional_ratCast S, mul_comm _ (w _ _), ← smul_eq_mul, ← map_smul, ← map_sum]
  congr 1
  funext c i
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single (c, i)]
  · simp
  · rintro ⟨a, b⟩ - hx
    by_cases e : a = c
    · subst e
      have : i ≠ b := fun e => hx (by rw [e])
      simp [this]
    · simp [Pi.single_eq_of_ne (Ne.symm e)]
  · simp

theorem mem_mumfordTateVanishingIdeal_of_functional_eq_zero {ξ : Mat ℝ n} (hξ : ξ * ξ = -1) {M : Set (Mat ℚ n)} (h1 : 1 ∈ M)
    (hM : ξ ∈ Submodule.span ℝ (qr '' M)) {y : tensorFamily ℚ δ n}
    (hy : ∀ l : List (Mat ℚ n), (∀ X ∈ l, X ∈ M) → tensorFamilyFunctional ℚ l y = 0) : pw y ∈ MumfordTateVanishingIdeal ξ := by
  let Z : Submodule ℂ (tensorFamily ℂ δ n) :=
    { carrier := {w | ∀ l : List (Mat ℚ n), (∀ X ∈ l, X ∈ M) → tensorFamilyFunctional ℂ l w = 0}
      add_mem' := fun ha hb l hl => by rw [map_add, ha l hl, hb l hl, add_zero]
      zero_mem' := fun l _ => map_zero _
      smul_mem' := fun t w hw l hl => by rw [map_smul, hw l hl, smul_zero] }
  let A : Submodule ℂ (Mat ℂ n) :=
    { carrier := {X | ∀ w ∈ Z, tensorFamilyDerivation X w ∈ Z}
      add_mem' := fun ha hb w hw => by
        rw [map_add]; exact Z.add_mem (ha w hw) (hb w hw)
      zero_mem' := fun w _ => by rw [map_zero]; exact Z.zero_mem
      smul_mem' := fun t X hX w hw => by
        rw [map_smul]; exact Z.smul_mem t (hX w hw) }
  have hA : ∀ X ∈ M, X.map (↑) ∈ A := fun X hX w hw l hl =>
    hw (X :: l) (List.forall_mem_cons.2 ⟨hX, hl⟩)
  have one : (1 : Mat ℂ n) ∈ A := by
    convert hA 1 h1 using 1
    exact (Matrix.map_one _ (by simp) (by simp)).symm
  have idem : ∀ E ∈ A, E * E = E → ∀ t : ℂ, ∀ w ∈ Z,
      (fun c => ev (w c) (plus (1 + t • E) 1)) ∈ Z := fun E hE k t w hw => by
    have e : plus (1 + t • E) 1 = 1 + t • plus E 0 := by
      rw [← plus_smul, ← plus_one, ← plus_add, mul_zero, add_zero]
    rw [e]
    exact ev_one_add_smul_mem_of_idempotent Z (by rw [plus_mul, k, mul_zero]) hE t w hw
  have mul : ∀ T T' : Mat ℂ n, (∀ w ∈ Z, (fun c => ev (w c) (plus T 1)) ∈ Z) →
      (∀ w ∈ Z, (fun c => ev (w c) (plus T' 1)) ∈ Z) →
      ∀ w ∈ Z, (fun c => ev (w c) (plus (T * T') 1)) ∈ Z := fun T T' k k' w hw => by
    simpa only [ev_mul, plus_mul, mul_one] using k' _ (k w hw)
  have st : ∀ T ∈ MumfordTateMonoid ξ, ∀ w ∈ Z, (fun c => ev (w c) (plus T 1)) ∈ Z := by
    intro T hT
    induction hT using Submonoid.closure_induction with
    | one => intro w hw; simpa only [plus_one, ev_one] using hw
    | mul x y _ _ hx hy => exact mul x y hx hy
    | mem x hx =>
      obtain ⟨σ, a, b, -, rfl⟩ := hx
      let f : ℝ →+* ℂ := (σ : ℂ →+* ℂ).comp ofRealHom
      have hη : ξ.map f ∈ A := by
        clear hξ
        induction hM using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨X, hX, rfl⟩ := hx
          convert hA X hX using 1
          ext i j
          simp [qr]
        | zero => convert A.zero_mem using 1; ext i j; simp
        | add x y _ _ hx hy => convert A.add_mem hx hy using 1; ext i j; simp
        | smul t x _ hx => convert A.smul_mem (f t) hx using 1; ext i j; simp
      have sq : ξ.map f * ξ.map f = -1 := by
        rw [← Matrix.map_mul, hξ]
        ext i j
        by_cases e : i = j <;> simp [one_apply, e]
      have e0 : (cx (a • 1 + b • ξ)).map σ = f a • 1 + f b • ξ.map f := by
        ext i j
        by_cases e : i = j <;> simp [cx, one_apply, e, f]
      rw [e0]
      generalize ξ.map f = η at hη sq
      have pr : ∀ u v u' v' : ℂ, (u • (1 : Mat ℂ n) + v • η) * (u' • 1 + v' • η)
          = (u * u' - v * v') • 1 + (u * v' + v * u') • η := fun u v u' v' => by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sq]
        module
      have hE : ∀ s : ℂ, s * s = -1 → ∀ t : ℂ, ∀ w ∈ Z,
          (fun c => ev (w c) (plus ((1 + t) • 1 + (t * s) • η) 1)) ∈ Z := fun s hs t => by
        have := idem ((1 / 2 : ℂ) • 1 + (s / 2) • η)
          (A.add_mem (A.smul_mem _ one) (A.smul_mem _ hη)) (by
            rw [pr]
            congr 2
            · linear_combination (-1 / 4) * hs
            · ring) (2 * t)
        have e : 1 + (2 * t) • ((1 / 2 : ℂ) • (1 : Mat ℂ n) + (s / 2) • η)
            = (1 + t) • 1 + (t * s) • η := by
          match_scalars <;> ring
        rwa [e] at this
      have := mul _ _ (hE I I_mul_I ((f a - f b * I - 1) / 2))
        (hE (-I) (by rw [neg_mul_neg, I_mul_I]) ((f a + f b * I - 1) / 2))
      rw [pr] at this
      have e1 : (1 + (f a - f b * I - 1) / 2) * (1 + (f a + f b * I - 1) / 2)
          - (f a - f b * I - 1) / 2 * I * ((f a + f b * I - 1) / 2 * -I) = f a := by
        linear_combination ((f a - f b * I - 1) / 2 * ((f a + f b * I - 1) / 2)) * I_mul_I
      have e2 : (1 + (f a - f b * I - 1) / 2) * ((f a + f b * I - 1) / 2 * -I)
          + (f a - f b * I - 1) / 2 * I * (1 + (f a + f b * I - 1) / 2) = f b := by
        linear_combination (-f b) * I_mul_I
      rwa [e1, e2] at this
  intro T hT
  have hyZ : (fun c i => (y c i : ℂ)) ∈ Z := fun l hl => by rw [tensorFamilyFunctional_ratCast, hy l hl, Rat.cast_zero]
  rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map, map_tensorPolynomial, eval_tensorPolynomial]
  exact st T hT _ hyZ [] (by simp)

theorem mem_span_mumfordTateIdeal_of_functional_eq_zero {S : Type} [Field S] [CharZero S] {ξ : Mat ℝ n} (hξ : ξ * ξ = -1)
    {M : Set (Mat ℚ n)} (h1 : 1 ∈ M) (hM : ξ ∈ Submodule.span ℝ (qr '' M)) {w : tensorFamily S δ n}
    (hw : ∀ l : List (Mat ℚ n), (∀ X ∈ l, X ∈ M) → tensorFamilyFunctional S l w = 0) :
    pw w ∈ Ideal.span (MvPolynomial.map (algebraMap ℚ S) '' MumfordTateVanishingIdeal ξ) := by
  have := mem_span_rat (F := S) (I := (Fin δ → Fin (n + 1)) × (Fin δ → Fin (n + 1)))
    (x := fun x => w x.1 x.2) (fun (l : {l : List (Mat ℚ n) // ∀ X ∈ l, X ∈ M}) => tensorFamilyCoefficient l.1)
    fun l => (sum_tensorFamilyCoefficient_mul S l.1 w).trans (hw l.1 l.2)
  generalize hI : Ideal.span (MvPolynomial.map (algebraMap ℚ S) '' MumfordTateVanishingIdeal ξ) = A
  let B : Submodule S ((Fin δ → Fin (n + 1)) × (Fin δ → Fin (n + 1)) → S) :=
    { carrier := {x | pw (Function.curry x) ∈ A}
      add_mem' := fun {x y} hx hy =>
        (congrArg (· ∈ A) (tensorPolynomial_add (Function.curry x) (Function.curry y))).mpr (A.add_mem hx hy)
      zero_mem' := (congrArg (· ∈ A) (tensorPolynomial_zero (S := S) (δ := δ) (n := n))).mpr A.zero_mem
      smul_mem' := fun t x hx =>
        (congrArg (· ∈ A) (tensorPolynomial_smul t (Function.curry x))).mpr (A.mul_mem_left _ hx) }
  have hB : ∀ x, x ∈ B ↔ pw (Function.curry x) ∈ A := fun _ => Iff.rfl
  refine (hB fun x => w x.1 x.2).1 ((Submodule.span_le (p := B)).2 ?_ this)
  rintro _ ⟨y, hy, rfl⟩
  refine (hB _).2 ?_
  have k : pw (Function.curry y) ∈ MumfordTateVanishingIdeal ξ := mem_mumfordTateVanishingIdeal_of_functional_eq_zero hξ h1 hM fun l hl => by
    have := hy ⟨l, hl⟩
    rw [← sum_tensorFamilyCoefficient_mul]
    simpa only [Rat.cast_id, Function.curry_apply] using this
  have k2 : MvPolynomial.map (algebraMap ℚ S) (pw (Function.curry y)) ∈ A :=
    hI ▸ Ideal.subset_span ⟨_, k, rfl⟩
  rw [map_tensorPolynomial] at k2
  simp only [eq_ratCast] at k2
  exact k2

theorem mem_span_mumfordTateIdeal_of_eval_eq_zero {S : Type} [Field S] [CharZero S] {ξ : Mat ℝ n} (hξ : ξ * ξ = -1)
    (P : Submonoid (Mat S n)) (h : Line (P : Set (Mat S n)) ξ) (p : MvPolynomial (Fin n × Fin n) S)
    (hp : ∀ R ∈ P, MvPolynomial.eval (fun s => R s.1 s.2) p = 0) :
    p ∈ Ideal.span (MvPolynomial.map (algebraMap ℚ S) '' MumfordTateVanishingIdeal ξ) := by
  obtain ⟨δ, w, rfl⟩ : ∃ (δ : ℕ) (w : tensorFamily S δ n), pw w = p := ⟨_, exists_tensorPolynomial_eq le_rfl⟩
  let L : Submodule S (tensorFamily S δ n) :=
    { carrier := {w | ∀ R ∈ P, MvPolynomial.eval (fun s => R s.1 s.2) (pw w) = 0}
      add_mem' := fun ha hb R hR => by rw [tensorPolynomial_add, map_add, ha R hR, hb R hR, add_zero]
      zero_mem' := fun R _ => by rw [tensorPolynomial_zero, map_zero]
      smul_mem' := fun t w hw R hR => by rw [tensorPolynomial_smul, map_mul, hw R hR, mul_zero] }
  obtain ⟨T, _, d, e, -, k⟩ := exists_line L
  have k := k S (RingHom.id S)
  simp only [RingHom.id_apply, Set.image_id', Submodule.span_eq] at k
  obtain ⟨k1, -, k3⟩ := k
  obtain ⟨⟨d₀, hd⟩, M, hM, hX⟩ := h T d e fun R hR => k1 R fun v hv R' hR' => by
    rw [eval_tensorPolynomial_mul]
    exact hv _ (P.mul_mem hR hR')
  have st : ∀ X ∈ insert 1 M, ∀ v ∈ L, tensorFamilyDerivation (X.map ((↑) : ℚ → S)) v ∈ L := by
    rintro X (rfl | hX')
    · refine k3 _ d₀ fun t => ?_
      rw [Matrix.map_one _ (by simp) (by simp), der_one]
      show _ • e t = _ • e t
      rcases hd t with e0 | e0
      · rw [e0, smul_zero, smul_zero]
      · rw [Fintype.card_fin, ← e0]
    · obtain ⟨c, hc⟩ := hX X hX'
      exact k3 _ c hc
  have z : ∀ l : List (Mat ℚ n), (∀ X ∈ l, X ∈ insert 1 M) → ∀ v ∈ L, tensorFamilyFunctional S l v = 0 := by
    intro l
    induction l with
    | nil =>
      intro _ v hv
      have := hv 1 P.one_mem
      simp only [eval_tensorPolynomial, plus_one, ev_one] at this
      exact this
    | cons X l ih =>
      intro hl v hv
      obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 hl
      exact ih h2 _ (st X h1 v hv)
  exact mem_span_mumfordTateIdeal_of_functional_eq_zero hξ (Set.mem_insert 1 M)
    (Submodule.span_mono (Set.image_mono (Set.subset_insert _ _)) hM) fun l hl => z l hl w hp

end MumfordTateTateForms
