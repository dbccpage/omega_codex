import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.Main
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.Main
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

noncomputable section

namespace FormsAsCovers.Infinity.Tail

open Newton Finset Matrix
open Capelli (Weights weyl special extend)
open scoped MatrixGroups ContDiff

attribute [-simp] Complex.coe_smul

variable {n k q : ℕ} {ι κ : Type} {s t u : ℝ}

def shiftW (γ : SL(n, ℂ)) (f : Weights n) : Weights n := .of (fun g => f (Newton.times g fun i j => γ i j)) fun g h =>
  ContDiffAt.comp (g := f) g (f.smooth (by rw [of_times, det_mul]; exact mul_ne_zero h (γ.2.trans_ne one_ne_zero))) (by unfold Newton.times; fun_prop)

def rightDer (e : Bool) (a b : Fin n) (f : Weights n) : Weights n := .of (fun g => wirtingerDeriv e f g fun i j => (if b = j then 1 else 0) * g i a) fun g h => by
  have := (f.smooth h).fderiv_right (m := ∞) (by simp)
  exact ((this.clm_apply (by fun_prop)).sub ((this.clm_apply (by fun_prop)).const_smul _)).const_smul _

inductive Coefficient (t : ℝ) : ℕ → (κ → Weights n) → Prop
  | base {q : ℕ} {f : κ → Weights n} :
    Thom.Bdd (invertibles n) (fun a : κ × SL(n, ℂ) => xi t (fun i j => a.2 i j, 0, 0)) (fun a => ⇑(shiftW a.2 (f a.1))) → Coefficient t q f
  | der {q : ℕ} {f : κ → Weights n} (e : Bool) {a b : Fin n} : a ≠ b → Coefficient t q f → Coefficient t (q + 1) fun i => rightDer e a b (f i)
  | add {q : ℕ} {f g : κ → Weights n} : Coefficient t q f → Coefficient t q g → Coefficient t q (f + g)

def Tempered (t : ℝ) (q : ℕ) (ht : Capelli.Mat n → ℝ) (f : Weights n) : Prop :=
  Coefficient t q fun γ : SL(n, ℂ) => (ht (fun i j => γ i j) : ℂ)⁻¹ • shiftW γ f

lemma norms_mul {A : Mat n} {B : ℝ} (o : 0 ≤ B) (a : ∀ i j, ‖A i j‖ ≤ B) {G G' : Fin n → Fin n → ℂ} (e : of G' = A * of G) :
    ‖G'‖ ≤ n * B * ‖G‖ ∧ wedgeNorm G' ≤ (n * B) ^ 2 * wedgeNorm G := by
  have e (i k : Fin n) : G' i k = ∑ a, A i a * G a k := congr($e i k)
  have p : 0 ≤ (n * B) ^ 2 * wedgeNorm G := by unfold wedgeNorm; positivity
  rw [wedgeNorm]; simp only [pi_norm_le_iff_of_nonneg p, pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ n * B * ‖G‖)]
  refine ⟨fun i k => ?_, fun i j k m => ?_⟩
  · simpa [e, mul_assoc] using norm_sum_le_of_le univ fun j _ => norm_mul_le_of_le (a i j) ((norm_le_pi_norm (G j) k).trans (norm_le_pi_norm G j))
  have (F : Fin n → Fin n → Fin n → Fin n → ℂ) (i j) : ‖F i j k m‖ ≤ ‖F‖ :=
    (norm_le_pi_norm (F i j k) m).trans ((norm_le_pi_norm (F i j) k).trans ((norm_le_pi_norm (F i) j).trans (norm_le_pi_norm F i)))
  convert norm_sum_le_of_le univ fun c _ => norm_sum_le_of_le univ fun d _ => norm_mul_le_of_le (norm_mul_le_of_le (a i c) (a j d))
    (this (fun i j k m => G i k * G j m - G i m * G j k) c d) using 1
  · simp only [e, sum_mul_sum, ← sum_sub_distrib]; exact congrArg _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  · simp [wedgeNorm]; ring

lemma xi_moderate [NeZero n] (o : 0 ≤ t) : ∃ N, IsModerate N fun g : Capelli.Mat n => xi t (g, 0, 0) := by
  let M := 2 * (⌈t⌉₊ + (n - 2 + 1) * 2)
  refine ⟨(n + 1) * M, fun _ => xi_nonneg .., (n * n.factorial) ^ M, fun h (m : (of h).det ≠ 0) g _ => ?_⟩
  obtain ⟨X, e⟩ : ∃ X, X = 1 + ‖h‖ + ‖(of h).det‖⁻¹ := ⟨_, rfl⟩
  have d : 0 ≤ ‖(of h).det‖⁻¹ := by positivity
  have one : 1 ≤ X := by linarith [norm_nonneg h]
  have a (i j : Fin n) : ‖h i j‖ ≤ X := by linarith [(norm_le_pi_norm (h i) j).trans (norm_le_pi_norm h i)]
  have big : X ≤ n.factorial * X ^ (n + 1) := (le_self_pow₀ one n.succ_ne_zero).trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast n.factorial_pos))
  have b (i j : Fin n) : ‖(of h)⁻¹ i j‖ ≤ n.factorial * X ^ (n + 1) := by
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, norm_smul, norm_inv, adjugate_apply, pow_succ', mul_left_comm]
    refine mul_le_mul (by linarith [norm_nonneg h]) ?_ (norm_nonneg _) (by positivity)
    refine (det_le (abv := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)) (x := X) fun c d => ?_).trans_eq (by simp)
    change ‖(_ : ℂ)‖ ≤ X; rw [updateRow_apply, Pi.single_apply]; split_ifs; exacts [by simpa, by simp; positivity, a c d]
  have a (i j : Fin n) : ‖of h i j‖ ≤ _ := (a i j).trans big
  have one := one.trans big
  rw [← e, pow_mul X, ← mul_pow, mul_assoc (n : ℝ)]
  generalize n.factorial * X ^ (n + 1) = B at *
  have k : 1 ≤ n * B := one_le_mul_of_one_le_of_one_le (by exact_mod_cast NeZero.one_le) one
  have two {A A' : Mat n} (a : ∀ i j, ‖A i j‖ ≤ B) (b : ∀ i j, ‖A' i j‖ ≤ B) (i : A' * A = 1) {G G'} (e : of G' = A * of G) :
      ‖G'‖ ≤ (n * B) ^ 2 * ‖G‖ ∧ ‖G'‖⁻¹ ≤ (n * B) ^ 2 * ‖G‖⁻¹ ∧ (wedgeNorm G')⁻¹ ≤ (n * B) ^ 2 * (wedgeNorm G)⁻¹ := by
    have p := norms_mul (by positivity) a e
    have q := norms_mul (by positivity) b (G := G') (G' := G) (by rw [e, ← Matrix.mul_assoc, i, Matrix.one_mul])
    have inv {x y K : ℝ} (_ : 0 ≤ K) (z : 0 ≤ x) (w : 0 ≤ y) (p : x ≤ K * y) (q : y ≤ K * x) : x⁻¹ ≤ K * y⁻¹ := by
      rcases z.eq_or_lt with rfl | z; simp; positivity
      rwa [le_mul_inv_iff₀ (pos_of_mul_pos_right (z.trans_le p) ‹_›), inv_mul_le_iff₀' z]
    have l (G : Fin n → Fin n → ℂ) := mul_le_mul_of_nonneg_right (le_self_pow₀ k two_ne_zero) (norm_nonneg G)
    exact ⟨p.1.trans (l _), inv (by positivity) (norm_nonneg _) (norm_nonneg _) (p.1.trans (l _)) (q.1.trans (l _)),
      inv (by positivity) (norm_nonneg _) (norm_nonneg _) p.2 q.2⟩
  obtain ⟨p₁, p₂, -⟩ := two a b (nonsing_inv_mul _ m.isUnit) (G := mat false (g, 0, 0)) (G' := mat false (Newton.times h g, 0, 0)) rfl
  obtain ⟨q₁, q₂, q₃⟩ := two (A := (of h)⁻¹ᵀ) (A' := (of h)ᵀ) (fun i j => b j i) (fun i j => a j i)
    (by rw [← transpose_mul, nonsing_inv_mul _ m.isUnit, transpose_one]) (G := mat true (g, 0, 0)) (G' := mat true (Newton.times h g, 0, 0))
    (show (of h * of g)⁻¹ᵀ = (of h)⁻¹ᵀ * (of g)⁻¹ᵀ by rw [Matrix.mul_inv_rev, transpose_mul])
  have k := one_le_pow₀ (n := 2) k
  have w (G : Fin n → Fin n → ℂ) : 0 ≤ wedgeNorm G := norm_nonneg _
  have := w (mat true (g, 0, 0)); have := w (mat true (Newton.times h g, 0, 0))
  simp only [M, pow_mul (n * B) 2]; generalize (n * B) ^ 2 = K at *
  conv_lhs => unfold xi
  grw [p₂, q₂, q₃, p₁, q₁]
  rw [← mul_add, ← mul_add, Real.mul_rpow (by positivity) (by positivity)]
  grw [Real.rpow_le_rpow_of_exponent_le k (Nat.le_ceil t)]
  rw [Real.rpow_natCast, xi, mul_pow K]; apply le_of_eq; ring

lemma omega_special (π : SmoothingParameters) (j) : π.omega j ∈ special n := by
  have k (δ : ℂ) : K₁ δ ∈ special n := by
    refine K₁_of δ _ Capelli.ops_le_special (Capelli.mem_special.2 fun e a b ne => FormOperator.ext fun W x m => ?_) fun j i e =>
      Capelli.mul_special fun h d x _ => congr(tw e (($((right_K₁ δ ⟨h, d⟩).2.1 x) *ᵥ Pi.single j 1) i))
    let B (v : Flat n) : FormOperator n := .of (fun W x => W (hop (δ • v) x))
      (fun W x m => (contDiffAt_comp_hop W δ (x, v) m).comp (f := fun x => (x, v)) x (by fun_prop)) (by simp) (by simp)
    have ap (v : Flat n) (W : Forms n) (x) (m : x ∈ dom n) : B v W x = W (hop (δ • v) x) := FormOperator.of_apply m
    have c (v : Flat n) : (weyl e).R a b (B v W) = B v ((weyl e).R a b W) := congr($((Capelli.mem_special.1 (Thom.pull_sym (B := B v) _ (.id ℂ _) (ap v)
      (fun _ => flatTranslate_mem_dom _) (fun γ => (right_K₁ δ γ).2.2 _) (by simp) (by simp)).1 e a b ne).eq) W)
    have s : SmoothFam (B · W) := fun z m => (contDiffAt_comp_hop W δ z m).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isOpen_dom.preimage continuous_fst).mem_nhds m) fun y => ap y.2 W y.1)
    rw [Module.End.mul_apply, s.op_integral (Thom.R_diffOps e a b) (newton n) (fun x m => by simp only [avg_apply _ _ _ m, ap _ _ x m]) x m]
    simp only [c, Module.End.mul_apply, avg_apply _ _ _ m, ap _ _ x m]
  have p := Capelli.ops_le_special (d₁_mem (n := n)); have q := Capelli.ops_le_special (d₂_mem (n := n))
  have h {K} (k : K ∈ special n) : hat K ∈ special n :=
    sub_mem (add_mem (sub_mem (mul_mem (mul_mem p q) k) (mul_mem (mul_mem p k) q)) (mul_mem (mul_mem q k) p)) (mul_mem (mul_mem k q) p)
  have s (ε : ℝ) (L) : smoother ε L ∈ special n ∧ homotopy ε L ∈ special n := by
    induction L with
    | nil => exact ⟨one_mem _, zero_mem _⟩
    | cons d L s => exact ⟨mul_mem (sub_mem (one_mem _) (h (k _))) s.1, add_mem s.2 (mul_mem (k _) s.1)⟩
  have z (j : ℕ) : Z j ∈ special n := add_mem (Thom.P_good _).1.1 (mul_mem (mul_mem p q) (sum_mem fun _ _ => (Thom.S_good _).1.1))
  have l (R r : ℝ) : π.link R r ∈ special n := sub_mem (mul_mem (s _ _).1 (s _ _).2) (mul_mem (s _ _).2 (s _ _).1)
  exact add_mem (mul_mem (s _ _).1 (z j)) (mul_mem (mul_mem p q) (sum_mem fun i _ => mul_mem (sub_mem (l _ _) (l _ _)) (z i)))

def bounded (ι n) [Small ι] (q : ℕ) : Set (ι → Forms n) :=
  {W | ∀ D : List _, D.length ≤ q → ∀ L, Bdd fun z : Pt ι n => pw 0 z.1 * word (lam z.1) z.2.1 L (naturalDerivativeProd (lam z.1) D (W z.1) z.2.1)}

lemma bounded_wd [Small ι] {W} (w : W ∈ bounded ι n (q + 1)) (e ξ) : (fun i => wd e (naturalVectorField (lam i) ξ) (W i)) ∈ bounded ι n q :=
  fun D d L => by simpa [naturalDerivativeProd] using w (D ++ [(e, ξ)]) (by simpa) L

lemma Hull.bounded [Small ι] {W} (h : Hull (bounded ι n q) W) : W ∈ bounded ι n q := by
  intro D
  induction D using List.reverseRecOn generalizing W q with
  | nil => exact fun _ => h.bdd fun _ w => w [] (Nat.zero_le _)
  | append_singleton D a p =>
    rcases q with _ | q; simp
    have := p (q := q) (h.derive (T := Tail.bounded ι n q) (fun i => wd a.1 (naturalVectorField (lam i) a.2)) (fun B b => ?_) fun W w =>
      ⟨.mem fun D d => w D (by omega), .mem (bounded_wd w _ _)⟩).2
    · simpa [naturalDerivativeProd] using this
    rcases b.cases_zero rfl with ⟨h, y, rfl⟩ | ⟨o, e, c, rfl⟩
    · simpa [Pi.mul_def, Pi.sub_def, wd_mul] using IsNat.basic (a := 1) (.sym (fun i => (h i).der a.1 (naturalVectorField (lam i) a.2))
        ((y.der a.1 (0, a.2, 0)).congr fun z m => by simp [der_plain y.smooth m, Coef.der_apply, field]))
    obtain ⟨c', q⟩ := der_per o (a.1 != e) c a.2
    convert IsNat.basic (ι := ι) (a := 1) (.cliff o e c') with i
    exact (wd_clOp ..).trans (FormOperator.ext fun W x m => by simp only [clOp_apply]; exact congrArg _ (funext (q _ x m)))

variable {X Y : ℕ → κ → Forms (k + 2)}

lemma Tails.right (h : Tails (q + 1) s X) (e a b) : Tails q s fun j i => (weyl e).R a b (X j i) := by
  refine ⟨h.1.imp fun _ w j i => diffOps_within (Thom.R_diffOps e a b) _ (w j i), fun D d L H => ?_⟩
  let _ : Small (ℕ × κ × Set.Ici (1 : ℝ)) := @Small.mk _ ⟨(·.2.2), (·.2.2.2)⟩ 1 (fun _ => one_pos) fun _ => le_rfl
  let amp (i : ℕ × κ × Set.Ici (1 : ℝ)) : ℝ := (2 ^ i.1) ^ s / lam i ^ (2 * (k + 1))
  have key (i : ℕ × κ × Set.Ici (1 : ℝ)) (x L D) (V : Forms (k + 2)) (C : ℝ) :
      ‖pw 0 i * word (lam i) x L (naturalDerivativeProd (lam i) D ((amp i : ℂ)⁻¹ • V) x)‖ ≤ C ↔ ‖word (lam i) x L (naturalDerivativeProd (lam i) D V x)‖ ≤ C * amp i := by
    have : 0 < amp i := by have := lam_pos i; positivity
    simp [abs_of_pos this, inv_mul_le_iff₀' this]
  have w : (fun i => (amp i : ℂ)⁻¹ • X i.1 i.2.1) ∈ bounded _ (k + 2) (q + 1) := fun D d L H =>
    (h.le D d L H).imp fun C c z w => (key ..).2 (c _ _ _ _ (Scale.one_le z.1) w.1)
  let V : SmoothVectorField (k + 2) := ⟨fun x => Tail.mk (gm x * single a b 1) 0 (x.2.2 ᵥ* single a b 1), fun _ _ => by
    simp only [Tail.mk, Matrix.mul_apply, gm_apply]; unfold vecMul dotProduct; fun_prop⟩
  have p := (linear_hull (S := bounded _ (k + 2) q) (W := fun i => (amp i : ℂ)⁻¹ • X i.1 i.2.1)).field (X := fun _ => V)
    ((IsPointSymbol.mk (.const (single a b 1)) (.const 0) (sym_a.vecMul (.const (single a b 1)))).rough.congr fun z _ => by
      apply point_ext₂ <;> simp [V, aS, smul_vecMul]) e fun _ ⟨ξ, r⟩ => ⟨fun i => naturalVectorField (lam i) ξ, .mem (bounded_wd w e ξ), fun _ => r ▸ rfl⟩
  refine ((p.add (.op (.cliff true e (Pi.single (.inr a) 1)) (.op (.cliff false e (Pi.single (.inr b) 1))
    (.mem (W := fun i => (amp i : ℂ)⁻¹ • X i.1 i.2.1) fun D d => w D (by omega))))).bounded D d L H).imp fun C c j i l x o nat => (key (j, i, ⟨l, o⟩) ..).1 ?_
  refine le_trans (le_of_eq (congrArg (fun V : Forms (k + 2) => ‖_ * word l x L (naturalDerivativeProd l D V x)‖) (Forms.ext fun y m => ?_)))
    (c ((j, i, ⟨l, o⟩), x, 0) ⟨nat, by simpa using (norm_nonneg _).trans (size_parts nat.size).1⟩)
  have v : V y = Capelli.rightField a b y := by
    ext <;> simp [V, Tail.mk, Capelli.rightField, Matrix.mul_apply, gm, vecMul, dotProduct, single_apply, ite_and]
  have z (a : Fin (k + 2)) : (Pi.single (.inr a) 1 : Flat (k + 2)) ∘ .inl = 0 := by ext; simp
  simp only [Pi.add_apply, map_smul, ← smul_add, Forms.smul_apply, Forms.add_apply, Capelli.R_apply e a b _ m, wd_apply m, v]
  simp [clOp_apply, clAt, cl, per_true, per_false, z, Pi.single_apply, apply_ite (tw e)]

lemma Tails.add (a : Tails q s X) (b : Tails q s Y) : Tails q s fun j i => X j i + Y j i := by
  obtain ⟨r, p⟩ := a.1; obtain ⟨r', p'⟩ := b.1
  refine ⟨⟨max r r', fun j i => add_mem (within_mono (by gcongr; exact le_sup_left) (p j i)) (within_mono (by gcongr; exact le_sup_right) (p' j i))⟩,
    fun D d L H => ?_⟩
  obtain ⟨C, c⟩ := a.le D d L H; obtain ⟨E, e⟩ := b.le D d L H
  exact ⟨C + E, fun j i l x o h => by simpa [add_mul] using norm_add_le_of_le (c j i l x o h) (e j i l x o h)⟩

lemma Closes.add (a : Closes q u X) (b : Closes q u Y) : Closes q u fun j i => X j i + Y j i := by
  constructor <;> simp only [map_add, add_sub_add_comm]; exacts [a.1.add b.1, a.2.add b.2, a.3.add b.3, a.4.add b.4, a.5.add b.5]

lemma commute_apply {A B : FormOperator n} (c : Commute A B) (W) : A (B W) = B (A W) := congr($(c.eq) W)

lemma special_apply {B : FormOperator n} (s : B ∈ special n) (e) {a b} (h : a ≠ b) (W) : B ((weyl e).R a b W) = (weyl e).R a b (B W) :=
  congr($((Capelli.mem_special.1 s e a b h).symm.eq) W)

lemma Closes.right (c : Closes (q + 1) u X) (e) {a b} (h : a ≠ b) : Closes q u fun j i => (weyl e).R a b (X j i) := by
  have s {B} (m : B ∈ ops (k + 2)) := special_apply (Capelli.ops_le_special m) e h
  have y (e : Bool) : dyWedgeOperator e ∈ ops (k + 2) := by
    convert mul_mem (isBase_detCoef.mem e) (deg_cov (n := k + 2) e none).mem using 1
    exact FormOperator.ext fun W x _ => by simp [dyWedgeOperator, wedgeOp_apply, cov, kept, smul_sum, mul_smul, -Fintype.sum_sum_type]
  constructor <;> simp only [s d₁_mem, s d₂_mem, s (y _), ← map_sub]
  exacts [c.1.right .., c.2.right .., c.3.right .., c.4.right .., c.5.right ..]

lemma toForm_eq (f : Weights n) {x} (m : x ∈ dom n) : Capelli.toForm f x = f x.1 • exteriorUnit :=
  Set.indicator_of_mem m fun x : Point n => f x.1 • (exteriorUnit : ExteriorFockSpace (Idx n))

lemma W_shift [NeZero n] (γ) (f : Weights n) : Thom.W (shiftW γ f) = right γ (Thom.W f) :=
  (Thom.W_nice.equivariant γ (Thom.right_toForm γ fun _ m => Weights.of_apply m.2)).symm

lemma W_der [NeZero n] (e) {a b} (h : a ≠ b) (f : Weights n) : Thom.W (rightDer e a b f) = (weyl e).R a b (Thom.W f) := by
  simp only [Thom.W, LinearMap.comp_apply, ← special_apply Thom.source_good.1.1 e h]
  refine congrArg _ (Forms.ext fun x m => ?_)
  have d : DifferentiableAt ℝ (fun x : Point n => f x.1) x := DifferentiableAt.comp (g := f) x (f.diff m.2) differentiableAt_fst
  rw [Capelli.R_apply e a b _ m, wirtinger_congr_dom (fun _ => toForm_eq f) m, wirtingerDeriv_smul d (differentiableAt_const _),
    wirtinger_eq_of_eq_on_line (w := (Capelli.rightField a b x).1) d (f.diff m.2) fun _ => rfl]
  simp [toForm_eq _ m, rightDer, Weights.of_apply m.2, Capelli.rightField]

lemma Coefficient.closes {f : κ → Weights (k + 2)} (c : Coefficient t q f) (π : SmoothingParameters) (A : ι → FormOperator (k + 2)) (s : ∀ i, A i ∈ special _) (r : ℕ)
    (h : ∀ f : κ → Weights (k + 2), Thom.Bdd (invertibles _) (fun a : κ × SL(k + 2, ℂ) => xi t (fun i j => a.2 i j, 0, 0)) (fun a => ⇑(shiftW a.2 (f a.1))) →
      Closes (r + q) u fun j (a : κ × ι) => π.omega j (A a.2 (Thom.W (f a.1)))) : Closes r u fun j (a : κ × ι) => π.omega j (A a.2 (Thom.W (f a.1))) := by
  induction c generalizing r with
  | @base q f b =>
    have m {s X} (h : Tails (κ := κ × ι) (k := k) (r + q) s X) : Tails r s X := ⟨h.1, fun D d => h.2 D (by omega)⟩
    have c := h f b
    exact ⟨m c.1, m c.2, m c.3, m c.4, m c.5⟩
  | der e z _ p =>
    simp only [W_der e z, special_apply (s _) e z, special_apply (omega_special π _) e z]
    exact (p (r + 1) (by rwa [add_right_comm])).right e z
  | add _ _ a b => simp only [Pi.add_apply, map_add]; exact (a r h).add (b r h)

attribute [local irreducible] SmoothingParameters.omega in
theorem tails (k q r : ℕ) (o : 0 ≤ t) (h : t < u) : ∃ π : SmoothingParameters, ∀ ht (f : Weights (k + 2)), Tempered t q ht f → ∀ L : Set ℂ, IsCompact L → (∀ b ∈ L, b ≠ 0) →
    (Closes r u fun j (a : SL(k + 2, ℂ) × L) => (ht (fun i j => a.1 i j) : ℂ)⁻¹ • right a.1 (π.omega j (extend a.2 (Thom.W f)))) ∧
    (Convex ℝ L → Closes r u fun j (a : SL(k + 2, ℂ) × L × L) => (ht (fun i j => a.1 i j) : ℂ)⁻¹ •
      right a.1 (π.omega j (((‖a.2.1.1 - a.2.2.1‖⁻¹ : ℝ) : ℂ) • (extend a.2.1 (Thom.W f) - extend a.2.2 (Thom.W f))))) := by
  obtain ⟨N, m⟩ := xi_moderate (n := k + 2) o
  refine (closes k (r + q) o h).imp fun π p ht f c L l z => ?_
  have e (γ : SL(k + 2, ℂ)) (b V) : right γ (extend b V) = extend b (right γ V) := commute_apply (Capelli.right_extend γ b) V
  have w (γ : SL(k + 2, ℂ)) (j V) : right γ (π.omega j V) = π.omega j (right γ V) := commute_apply ((π.fine j).right γ) V
  have s (b : L) (f : Weights (k + 2)) := Capelli.extend_slides (z b b.2) (Thom.W_nice.leaf f).1
  have g (b : ℂ) (f : Weights (k + 2)) : IsDegree (2 * k + 2) (extend b (Thom.W f)) := Capelli.extend_degree (Thom.W_nice.leaf f).2
  have base {f : SL(k + 2, ℂ) → Weights (k + 2)} {v} (b : Thom.Bdd (invertibles _) v fun a : _ × SL(k + 2, ℂ) => ⇑(shiftW a.2 (f a.1))) :
      (Thom.Bdd (dom _) v fun a => ⇑(right a.2 (Thom.W (f a.1)))) ∧ ∃ r, ∀ i, Thom.W (f i) ∈ within _ r := by
    obtain ⟨b, C, c⟩ := Thom.W_nice.bdd b
    simp only [W_shift] at b
    refine ⟨b, C, fun i x m l => ?_⟩
    rw [show f i = shiftW 1 (f i) from Weights.ext fun g h => by rw [shiftW, Weights.of_apply h]; exact congrArg _ (Matrix.mul_one (of g)).symm]
    exact c (i, 1) x m (l.trans_le ((pi_norm_le_iff_of_nonneg (Thom.rho_nonneg x)).2 fun a =>
      (norm_mul_le_of_le (Newton.norm_le_len _ a.1) (Newton.norm_le_len (βC · x) a.2)).trans_eq (mul_comm _ _)))
  refine ⟨?_, fun x => ?_⟩
  · have := c.closes (u := u) π (fun b : L => extend b) (fun b => Capelli.extend_special (z b b.2)) r fun f b => ?_
    · simpa only [map_smul, W_shift, w, e] using this
    obtain ⟨b, r, i⟩ := base b
    exact p _ _ _ (m.tame (fun a => extend_within (i a.1) (z _ a.2.2)) ((Capelli.bdd_extend (b.reindex fun a : (_ × L) × _ => (a.1.1, a.2)) l z
      fun a => a.1.2.2).congr fun a x _ => by rw [e])) (fun _ => s ..) (fun _ => g _ _) fun a => extend_within (i a.1) (z _ a.2.2)
  have := c.closes (u := u) π (fun a : L × L => ((‖a.1.1 - a.2.1‖⁻¹ : ℝ) : ℂ) • (extend a.1 - extend a.2))
    (fun a => Subalgebra.smul_mem _ (sub_mem (Capelli.extend_special (z _ a.1.2)) (Capelli.extend_special (z _ a.2.2))) _) r fun f b => ?_
  · simpa only [map_smul, map_sub, W_shift, w, e, LinearMap.smul_apply, LinearMap.sub_apply] using this
  obtain ⟨b, r, i⟩ := base b
  have i (a : SL(k + 2, ℂ) × L × L) := Submodule.smul_mem _ ((‖a.2.1.1 - a.2.2.1‖⁻¹ : ℝ) : ℂ)
    (sub_mem (extend_within (i a.1) (z _ a.2.1.2)) (extend_within (i a.1) (z _ a.2.2.2)))
  have sl {A B : Forms (k + 2)} (a : Capelli.Slides A) (b : Capelli.Slides B) (c : ℂ) : Capelli.Slides (c • (A - B)) :=
    ⟨isLeafForm_iff.2 (Submodule.smul_mem _ c (sub_mem (isLeafForm_iff.1 a.leaf) (isLeafForm_iff.1 b.leaf))),
      fun x hx t => by simp only [Forms.smul_apply, Forms.sub_apply, a.period x hx, b.period x hx],
      fun x hx t h => by simp only [Forms.smul_apply, Forms.sub_apply]; rw [smul_comm, smul_sub, a.lattice x hx t h, b.lattice x hx t h],
      fun x hx e => by
        simp only [Forms.smul_apply, Forms.sub_apply, map_smul, smul_comm _ c, ← smul_sum]
        simp [smul_sub, a.contract x hx e, b.contract x hx e]⟩
  simp only [LinearMap.smul_apply, LinearMap.sub_apply]
  exact p _ _ _ (m.tame i ((((Capelli.bdd_extend_sub (b.reindex fun a : (_ × L × L) × _ => (a.1.1, a.2)) l x z (fun a => a.1.2.1.2) fun a => a.1.2.2.2).scale
    fun a => ‖a.1.2.1.1 - a.1.2.2.1‖⁻¹).index id 1 fun a => by rw [id, ← mul_assoc, abs_mul]; gcongr; exacts [inv_mul_le_one]).congr fun a x _ => by
      simp only [map_smul, map_sub, e, Forms.smul_apply]; exact Complex.coe_smul _ _)) (fun _ => sl (s ..) (s ..) _)
    (fun _ x s h => by simp only [Forms.smul_apply, Forms.sub_apply, Pi.smul_apply, Pi.sub_apply, g _ _ x s h, sub_self, smul_zero]) i

theorem on_graph [NeZero n] (π : SmoothingParameters) (f : Weights n) {b} (z : b ≠ 0) (j) :
    π.omega j (extend b (Thom.W f)) - (Thom.W f + d₁ (d₂ (π.potential (extend b (Thom.W f))))) ∈ ideal n b 0 := by
  have e := Capelli.extend_sub_mem z (Thom.W f)
  convert add_mem (π.fibre j (W := extend b (Thom.W f)) (by simpa only [map_sub, sub_add_cancel] using add_mem (d₁_ideal e) (Thom.W_closed f z).1)
    (by simpa only [map_sub, sub_add_cancel] using add_mem (d₂_ideal e) (Thom.W_closed f z).2)) e using 1
  abel

end FormsAsCovers.Infinity.Tail
