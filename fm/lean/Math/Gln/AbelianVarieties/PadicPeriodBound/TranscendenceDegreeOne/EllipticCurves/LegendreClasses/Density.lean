import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.LegendreFamily.IsogeniesTransportFrobenius

open Matrix Finset
noncomputable section
namespace MumfordTateTateForms.LG.Sd
section
variable {F V : Type} [Field F] [CharZero F] [AddCommGroup V] [Module F V]
theorem dn_sl {e f h : Module.End F V} {W : Submodule F V} (ef : e * f - f * e = h) (he : h * e - e * h = e + e) (hf : f * h - h * f = f + f)
    (se : ∀ c ∈ W, e c ∈ W) (sf : ∀ c ∈ W, f c ∈ W) (z : ∀ c, h c = 0 → c ∈ W) (N : ℕ) (b : ∀ c (m : ℕ), N ≤ m → h c = (2 * m : F) • c → c = 0)
    (m : ℕ) : ∀ c, h c = (2 * m : F) • c → c ∈ W := by
  have ef' : ∀ v, f (e v) = e (f v) - h v := fun v => by rw [← ef]; simp
  have he' : ∀ v, h (e v) = e (h v) + (e v + e v) := fun v => by
    have := congrArg (· v) he; simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply] at this; rw [← this]; abel
  have hf' : ∀ v, h (f v) = f (h v) - (f v + f v) := fun v => by
    have := congrArg (· v) hf; simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply] at this; rw [← this]; abel
  induction m with
  | zero => exact fun c a => z c (by simpa using a)
  | succ m ih =>
    intro c a
    have w : ∀ n : ℕ, h (e^[n] c) = (2 * (m + 1 + n : ℕ) : F) • e^[n] c := fun n => by
      induction n with
      | zero => simpa using a
      | succ n i => rw [Function.iterate_succ_apply', he', i, map_smul]; push_cast; module
    have q : ∀ n : ℕ, f (e^[n + 1] c) + (((n + 1) * (2 * m + 2 + n) : ℕ) : F) • e^[n] c ∈ W := fun n => by
      induction n with
      | zero =>
        have := se _ (ih (f c) (by rw [hf', a, map_smul]; push_cast; module))
        convert this using 1
        simp only [zero_add, Function.iterate_one, Function.iterate_zero, id, ef', a]; push_cast; module
      | succ n i =>
        convert se _ i using 1
        rw [Function.iterate_succ_apply' e (n + 1), ef', w, map_add, map_smul, ← Function.iterate_succ_apply' e n]; push_cast; module
    have d : ∀ n, e^[n] c ∈ W → c ∈ W := fun n => by
      induction n with
      | zero => exact id
      | succ n i => exact fun t => i ((W.smul_mem_iff (Nat.cast_ne_zero.2 (by positivity))).1 ((W.add_mem_iff_right (sf _ t)).1 (q n)))
    exact d N (by rw [b _ _ (by omega) (w N)]; exact W.zero_mem)
omit [CharZero F] in
theorem dn_diag {I : Type} [Fintype I] {W : Submodule F (I → F)} {u v : I → F} (s : ∀ c ∈ W, u * c ∈ W) (e : ∀ x y, u x = u y → v x = v y) :
    ∀ c ∈ W, v * c ∈ W := by
  classical
  have a : ∀ p : Polynomial F, ∀ c ∈ W, (fun x => p.eval (u x)) * c ∈ W := fun p => by
    induction p using Polynomial.induction_on with
    | C t => intro c m; convert W.smul_mem t m using 1; ext; simp
    | add p q i j => intro c m; convert W.add_mem (i c m) (j c m) using 1; ext; simp [add_mul]
    | monomial n t i => intro c m; convert i _ (s c m) using 1; ext; simp [pow_succ, mul_assoc]
  intro c m
  convert a (Lagrange.interpolate (univ.image u) id (Function.extend u v 0)) c m using 2
  ext x
  have := Lagrange.eval_interpolate_at_node (s := univ.image u) (v := id) (Function.extend u v 0) (Set.injOn_id _) (mem_image_of_mem u (mem_univ x))
  exact ((this.trans (Function.FactorsThrough.extend_apply (fun _ _ => e _ _) _ _))).symm
end
abbrev squareMatrix₁₅ (S : Type) := Matrix (Fin 2) (Fin 2) S
abbrev dV (r : ℕ) (S : Type) := (Fin r → Fin 2) → S
section
variable {S : Type} [CommRing S] {r : ℕ}
def dL (M : Fin r → squareMatrix₁₅ S) : Module.End S (dV r S) := Matrix.toLin' (Matrix.of fun x b => ∏ s, M s (x s) (b s))
theorem tensor_action_apply (M : Fin r → squareMatrix₁₅ S) (c x) : dL M c x = ∑ b, (∏ s, M s (x s) (b s)) * c b := rfl
theorem tensor_action_mul (A B : Fin r → squareMatrix₁₅ S) : dL (A * B) = dL A * dL B := by
  rw [dL, dL, dL, Module.End.mul_eq_comp, ← Matrix.toLin'_mul]; congr 1; ext x y
  simp only [of_apply, Pi.mul_apply, Matrix.mul_apply, ← prod_mul_distrib]
  rw [prod_univ_sum]; rfl
theorem tensorAction_diagonal (d : Fin r → Fin 2 → S) (c : dV r S) : dL (fun s => diagonal (d s)) c = (fun x => ∏ s, d s (x s)) * c := by
  ext x
  rw [tensor_action_apply, sum_eq_single x]
  · simp
  · intro b _ h
    obtain ⟨s, hs⟩ := Function.ne_iff.1 h
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ s) (diagonal_apply_ne' (d s) hs)) _
  · simp
theorem tensorAction_mulSingle_apply (s : Fin r) (X : squareMatrix₁₅ S) (c x) :
    dL (Pi.mulSingle s X) c x = ∑ b, X (x s) (b s) * ((∏ t ∈ univ.erase s, (1 : squareMatrix₁₅ S) (x t) (b t)) * c b) := (tensor_action_apply _ _ _).trans <| sum_congr rfl fun b _ => by
  rw [← mul_prod_erase _ _ (mem_univ s), Pi.mulSingle_eq_same, mul_assoc]
  congr 2; exact prod_congr rfl fun t h => by rw [Pi.mulSingle_eq_of_ne (ne_of_mem_erase h)]
def d1 (s : Fin r) : squareMatrix₁₅ S →ₗ[S] Module.End S (dV r S) where
  toFun X := dL (Pi.mulSingle s X)
  map_add' X Y := LinearMap.ext fun c => funext fun x => by simp [tensorAction_mulSingle_apply, add_mul, sum_add_distrib]
  map_smul' t X := LinearMap.ext fun c => funext fun x => by simp [tensorAction_mulSingle_apply, Finset.mul_sum, mul_assoc]
def tensorDerivationAction (r : ℕ) : squareMatrix₁₅ S →ₗ[S] Module.End S (dV r S) := ∑ s, d1 s
theorem tensorDerivation_eq_sum_mulSingle (X : squareMatrix₁₅ S) : tensorDerivationAction r X = ∑ s, dL (Pi.mulSingle s X) := by rw [tensorDerivationAction, LinearMap.sum_apply]; rfl
theorem lie_tensorDerivation_commutator (X Y : squareMatrix₁₅ S) : tensorDerivationAction r X * tensorDerivationAction r Y - tensorDerivationAction r Y * tensorDerivationAction r X = tensorDerivationAction r (X * Y - Y * X) := by
  rw [map_sub]; simp only [tensorDerivation_eq_sum_mulSingle, sum_mul_sum, ← tensor_action_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_sub_distrib, sum_eq_single s, ← Pi.mulSingle_mul, ← Pi.mulSingle_mul]
  · intro t _ h; rw [(Pi.mulSingle_commute (f := fun _ => squareMatrix₁₅ S) h Y X).eq, sub_self]
  · simp
theorem tensorAction_tensorDerivation_of_intertwine {P X Y : squareMatrix₁₅ S} (e : P * X = Y * P) (c) : dL (fun _ => P) (tensorDerivationAction r X c) = tensorDerivationAction r Y (dL (fun _ => P) c) := by
  rw [← Module.End.mul_apply, ← Module.End.mul_apply]; congr 1
  simp only [tensorDerivation_eq_sum_mulSingle, Finset.mul_sum, Finset.sum_mul, ← tensor_action_mul]
  refine sum_congr rfl fun s _ => congrArg dL (funext fun t => ?_)
  by_cases h : t = s <;> simp [h, e]
theorem tensorDerivation_diagonal (d : Fin 2 → S) (c : dV r S) : tensorDerivationAction r (diagonal d) c = (fun x => ∑ s, d (x s)) * c := by
  have : ∀ s : Fin r, (Pi.mulSingle s (diagonal d) : Fin r → squareMatrix₁₅ S) = fun t => diagonal fun i => if t = s then d i else 1 := fun s => funext fun t => by
    by_cases h : t = s <;> simp [h]
  ext x
  simp [tensorDerivation_eq_sum_mulSingle, this, tensorAction_diagonal, Finset.sum_mul]
def n0 (x : Fin r → Fin 2) : ℕ := #{s | x s = 0}
def n1 (x : Fin r → Fin 2) : ℕ := #{s | ¬x s = 0}
theorem n01 (x : Fin r → Fin 2) : n0 x + n1 x = r := by simp [n0, n1, card_filter_add_card_filter_not]
theorem dn_ite (d : Fin 2 → S) (i) : d i = if i = 0 then d 0 else d 1 := by fin_cases i <;> simp
theorem dn_prod (d : Fin 2 → S) (x : Fin r → Fin 2) : ∏ s, d (x s) = d 0 ^ n0 x * d 1 ^ n1 x := by
  rw [prod_congr rfl fun s _ => dn_ite d (x s), prod_ite, prod_const, prod_const]; rfl
theorem dn_sum (d : Fin 2 → S) (x : Fin r → Fin 2) : ∑ s, d (x s) = n0 x * d 0 + n1 x * d 1 := by
  rw [sum_congr rfl fun s _ => dn_ite d (x s), sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]; rfl
theorem tensorAction_const_mul (A B : squareMatrix₁₅ S) (c : dV r S) : dL (fun _ => A * B) c = dL (fun _ => A) (dL (fun _ => B) c) :=
  congrArg (· c) (tensor_action_mul (fun _ => A) fun _ => B)
theorem map_tensorAction_const {T : Type} [CommRing T] (f : S →+* T) (A : squareMatrix₁₅ S) (c : dV r S) (x) : f (dL (fun _ => A) c x) = dL (fun _ => A.map f) (fun y => f (c y)) x := by
  simp [tensor_action_apply]
theorem tensorAction_const_inv_cancel {P : squareMatrix₁₅ S} (h : IsUnit P.det) (c : dV r S) : dL (fun _ => P) (dL (fun _ => P⁻¹) c) = c := by
  rw [← tensorAction_const_mul, mul_nonsing_inv _ h, ← diagonal_one, tensorAction_diagonal fun _ _ => 1]; ext; simp
end
theorem w0_of {k : ℕ} {c : dV (2 * k) ℤ} (h : ∀ (a b : ℤ) x, dL (fun _ => !![a, -b; b, a]) c x = (a ^ 2 + b ^ 2) ^ k * c x) : W0 c := fun S _ a b => by
  have m : ∀ {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (a b : S), (!![a, -b; b, a] : squareMatrix₁₅ S).map f = !![f a, -f b; f b, f a] := fun f a b => by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  ext x
  have : dL (fun _ => !![.X 0, -.X 1; .X 1, .X 0]) (fun s => (c s : MvPolynomial (Fin 2) ℤ)) x = (.X 0 ^ 2 + .X 1 ^ 2) ^ k * c x :=
    MvPolynomial.funext fun v => by rw [map_tensorAction_const, m]; simpa using h (v 0) (v 1) x
  have := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom S) ![a, b]) this
  rw [map_tensorAction_const, m, map_mul, map_intCast] at this
  change dL (fun _ => !![a, -b; b, a]) (fun s => (c s : S)) x = (a ^ 2 + b ^ 2) ^ k * c x
  simpa using this
theorem exists_tensorAction_single_eq_add_smul {k : ℕ} (x : Fin (2 * k) → Fin 2) (h : n0 x = n1 x) : ∃ c c' : dV (2 * k) ℤ, W0 c ∧ W0 c' ∧ ∀ (S : Type) [CommRing S] (i : S), i * i = -1 →
    dL (fun _ => !![1, 1; -i, i]) (Pi.single x 1) = (fun s => (c s : S)) + i • fun s => (c' s : S) := by
  let i : GaussianInt := Zsqrtd.sqrtd
  have ii : i * i = -1 := rfl
  let q := dL (fun _ : Fin (2 * k) => !![1, 1; -i, i]) (Pi.single x 1)
  have e : q = (fun s => ((q s).re : GaussianInt)) + i • fun s => ((q s).im : GaussianInt) := by ext s <;> simp [i]
  have n := n01 x
  have t : ∀ (a b : ℤ) y, dL (fun _ => !![a, -b; b, a]) (fun s => (q s).re) y = (a ^ 2 + b ^ 2) ^ k * (q y).re ∧
      dL (fun _ => !![a, -b; b, a]) (fun s => (q s).im) y = (a ^ 2 + b ^ 2) ^ k * (q y).im := fun a b y => by
    have u : dL (fun _ => (!![a, -b; b, a] : squareMatrix₁₅ ℤ).map (Int.castRingHom GaussianInt)) q = (((a ^ 2 + b ^ 2) ^ k : ℤ) : GaussianInt) • q := by
      rw [← tensorAction_const_mul, show (!![a, -b; b, a] : squareMatrix₁₅ ℤ).map (Int.castRingHom GaussianInt) * !![1, 1; -i, i] = !![1, 1; -i, i] * diagonal ![a + b * i, a - b * i] by
        refine Matrix.ext fun u v => ?_; fin_cases u <;> fin_cases v <;> simp [Matrix.mul_apply, diagonal] <;> first | ring1 | linear_combination (b : GaussianInt) * ii | linear_combination -(b : GaussianInt) * ii,
        tensorAction_const_mul, tensorAction_diagonal fun _ => _, ← map_smul]
      congr 1; ext1 y
      by_cases g : y = x
      · simp only [g, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, dn_prod, show n0 x = k by omega, show n1 x = k by omega, ← mul_pow]
        rw [show (![a + b * i, a - b * i] 0 * ![a + b * i, a - b * i] 1 : GaussianInt) = a ^ 2 + b ^ 2 from
          show (a + b * i) * (a - b * i) = _ by linear_combination (-(b : GaussianInt) ^ 2) * ii]; push_cast; rfl
      · simp [g]
    have v := congrFun u y
    conv_lhs at v => rw [e, map_add, map_smul, Pi.add_apply, Pi.smul_apply]
    have w := fun c => map_tensorAction_const (Int.castRingHom GaussianInt) !![a, -b; b, a] c y
    simp only [eq_intCast] at w
    rw [← w, ← w] at v
    generalize (a ^ 2 + b ^ 2) ^ k = N at v
    simpa [Zsqrtd.ext_iff, i] using v
  refine ⟨_, _, w0_of fun a b y => (t a b y).1, w0_of fun a b y => (t a b y).2, fun S _ j hj => funext fun y => ?_⟩
  let f : GaussianInt →+* S := Zsqrtd.lift ⟨j, by simpa using hj⟩
  have fi : f i = j := by simp [f, i]
  have := congrArg f (congrFun e y)
  rw [map_tensorAction_const, show (!![1, 1; -i, i] : squareMatrix₁₅ GaussianInt).map f = !![1, 1; -j, j] from Matrix.ext fun u v => by fin_cases u <;> fin_cases v <;> simp [fi],
    show (fun s => f ((Pi.single x 1 : dV (2 * k) GaussianInt) s)) = Pi.single x 1 from funext fun s => by by_cases g : s = x <;> simp [g]] at this
  simpa [fi] using this
section
variable {F : Type} [Field F] {r : ℕ} {W : Submodule F (dV r F)}
theorem dn_hyp {a : squareMatrix₁₅ F} (h : Hyp a) (s : ∀ c ∈ W, dL (fun _ => a) c ∈ W) : ∀ c ∈ W, tensorDerivationAction r a c ∈ W := by
  obtain ⟨u, v, t, d, z, n⟩ := h
  have t : a 0 0 + a 1 1 = u + v := (trace_fin_two a).symm.trans t
  have d : a 0 0 * a 1 1 - a 0 1 * a 1 0 = u * v := (det_fin_two a).symm.trans d
  have uv : u - v ≠ 0 := sub_ne_zero.2 (by simpa using n 1 one_ne_zero)
  obtain ⟨P, p, e⟩ : ∃ P : squareMatrix₁₅ F, P.det ≠ 0 ∧ P * diagonal ![u, v] = a * P := by
    have k : ∀ x y : F, a 1 0 * x ^ 2 + (a 1 1 - a 0 0) * x * y - a 0 1 * y ^ 2 ≠ 0 → ∃ P : squareMatrix₁₅ F, P.det ≠ 0 ∧ P * diagonal ![u, v] = a * P := fun x y g => by
      refine ⟨!![(a 0 0 - v) * x + a 0 1 * y, (a 0 0 - u) * x + a 0 1 * y; a 1 0 * x + (a 1 1 - v) * y, a 1 0 * x + (a 1 1 - u) * y], ?_, ?_⟩
      · rw [det_fin_two_of]; convert mul_ne_zero uv g using 1; ring
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, diagonal] <;>
          first | linear_combination x * d - (a 0 0 * x + a 0 1 * y) * t | linear_combination y * d - (a 1 0 * x + a 1 1 * y) * t
    by_contra g
    have g1 : a 1 0 = 0 := by_contra fun o => g (k 1 0 (by simpa using o))
    have g2 : a 0 1 = 0 := by_contra fun o => g (k 0 1 (by simpa using o))
    have g3 : a 1 1 - a 0 0 = 0 := by_contra fun o => g (k 1 1 (by simpa [g1, g2] using o))
    exact pow_ne_zero 2 uv (by linear_combination (a 1 1 - a 0 0) * g3 + 4 * d + 4 * a 0 1 * g1 - (a 0 0 + a 1 1 + u + v) * t)
  have key : ∀ x y : Fin r → Fin 2, n0 x ≤ n0 y → u ^ n0 x * v ^ n1 x = u ^ n0 y * v ^ n1 y → n0 x = n0 y := fun x y l q => by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le l
    have := n01 x; have := n01 y
    rw [hm, show n1 x = n1 y + m by omega, pow_add, pow_add] at q
    by_contra g
    exact n m (by omega) (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (n0 x) (left_ne_zero_of_mul z)) (pow_ne_zero (n1 y) (right_ne_zero_of_mul z)))
      (by linear_combination -q))
  intro c m
  rw [← tensorAction_const_inv_cancel p.isUnit c] at m ⊢
  rw [← tensorAction_tensorDerivation_of_intertwine e, tensorDerivation_diagonal]
  refine dn_diag (W := W.comap (dL fun _ => P)) (u := fun x => ∏ s, ![u, v] (x s)) (fun c m => ?_) (fun x y q => ?_) _ m
  · rw [Submodule.mem_comap, ← tensorAction_diagonal fun _ => ![u, v], ← tensorAction_const_mul, e, tensorAction_const_mul]; exact s _ m
  · simp only [dn_prod, cons_val_zero, cons_val_one] at q
    have := n01 x; have := n01 y
    have g := (le_total _ _).elim (key x y · q) fun l => (key y x l q.symm).symm
    simp only [dn_sum, g, show n1 x = n1 y by omega]
theorem dn_all [CharZero F] {a b : squareMatrix₁₅ F} (sa : ∀ c ∈ W, tensorDerivationAction r a c ∈ W) (sb : ∀ c ∈ W, tensorDerivationAction r b c ∈ W) (h : (a * b - b * a).det ≠ 0) (X : squareMatrix₁₅ F) :
    ∀ c ∈ W, tensorDerivationAction r X c ∈ W := fun c m => by
  let δ := fun x y z : squareMatrix₁₅ F => (!![x 0 0 - x 1 1, x 0 1, x 1 0; y 0 0 - y 1 1, y 0 1, y 1 0; z 0 0 - z 1 1, z 0 1, z 1 0]).det
  obtain ⟨t, e⟩ : ∃ t : F, (-2 * (a * b - b * a).det) • X = δ X b (a * b - b * a) • a + δ a X (a * b - b * a) • b + δ a b X • (a * b - b * a) + diagonal fun _ => t := by
    refine ⟨-2 * (a * b - b * a).det * X 1 1 - (δ X b (a * b - b * a) * a 1 1 + δ a X (a * b - b * a) * b 1 1 + δ a b X * (a * b - b * a) 1 1), ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [δ, det_fin_three, det_fin_two, Matrix.mul_apply] <;> ring
  refine (W.smul_mem_iff (mul_ne_zero (by norm_num : (-2 : F) ≠ 0) h)).1 ?_
  rw [← LinearMap.smul_apply, ← map_smul, e]
  simp only [map_add, map_smul, ← lie_tensorDerivation_commutator, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, tensorDerivation_diagonal]
  exact add_mem (add_mem (add_mem (W.smul_mem _ (sa c m)) (W.smul_mem _ (sb c m))) (W.smul_mem _ (sub_mem (sa _ (sb c m)) (sb _ (sa c m)))))
    (W.smul_mem (∑ _s : Fin r, t) m)
theorem dn_top [CharZero F] {k : ℕ} {W : Submodule F (dV (2 * k) F)} (s : ∀ X, ∀ c ∈ W, tensorDerivationAction _ X c ∈ W) (z : ∀ x, n0 x = n1 x → Pi.single x 1 ∈ W) (c) : c ∈ W := by
  have sp : ∀ c : dV (2 * k) F, (∀ x, c x ≠ 0 → Pi.single x 1 ∈ W) → c ∈ W := fun c h => by
    rw [pi_eq_sum_univ' c]
    exact sum_mem fun x _ => (em (c x = 0)).elim (fun g => by simp [g]) fun g => W.smul_mem _ (h x g)
  have one : ∀ (ε : ℤ) (E E' : squareMatrix₁₅ F), ε = 1 ∨ ε = -1 → E * E' - E' * E = diagonal ![(ε : F), -ε] → diagonal ![(ε : F), -ε] * E - E * diagonal ![(ε : F), -ε] = E + E →
      E' * diagonal ![(ε : F), -ε] - diagonal ![(ε : F), -ε] * E' = E' + E' → ∀ x (m : ℕ), ε * (n0 x - n1 x) = 2 * m → Pi.single x 1 ∈ W := fun ε E E' o e1 e2 e3 x m hm => by
    have w : ∀ (c : dV (2 * k) F) y, tensorDerivationAction _ (diagonal ![(ε : F), -ε]) c y = (ε * (n0 y - n1 y) : ℤ) * c y := fun c y => by
      rw [tensorDerivation_diagonal, Pi.mul_apply, dn_sum]; simp only [cons_val_zero, cons_val_one]; push_cast; ring
    refine dn_sl (by rw [lie_tensorDerivation_commutator, e1]) (by rw [lie_tensorDerivation_commutator, e2, map_add]) (by rw [lie_tensorDerivation_commutator, e3, map_add]) (s E) (s E') (fun c h => sp c fun y g => z y ?_) (k + 1)
      (fun c n l h => funext fun y => by_contra fun g => ?_) m _ (funext fun y => ?_)
    · have := Int.cast_eq_zero.1 ((mul_eq_zero.1 ((w c y).symm.trans (congrFun h y))).resolve_right g)
      rcases o with rfl | rfl <;> omega
    · have : ε * (n0 y - n1 y) = 2 * n := by exact_mod_cast mul_right_cancel₀ g ((w c y).symm.trans (congrFun h y))
      have := n01 y
      rcases o with rfl | rfl <;> omega
    · rw [w]; by_cases g : y = x
      · rw [g, hm]; simp
      · simp [g]
  have dg : ∀ x y : F, diagonal ![x, y] = !![x, 0; 0, y] := fun x y => Matrix.ext fun u v => by fin_cases u <;> fin_cases v <;> simp
  refine sp c fun x _ => ?_
  have := n01 x
  rcases le_total k (n0 x) with l | l
  · refine one 1 !![0, 1; 0, 0] !![0, 0; 1, 0] (.inl rfl) ?_ ?_ ?_ x (n0 x - k) (by omega) <;>
      simp only [dg, mul_fin_two] <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp
  · refine one (-1) !![0, 0; 1, 0] !![0, 1; 0, 0] (.inr rfl) ?_ ?_ ?_ x (k - n0 x) (by omega) <;>
      simp only [dg, mul_fin_two] <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp
end
theorem legendre_class_density : LegendreDensity := fun F _ _ _ k W a b ⟨B, hB, h⟩ sa sb ha hb d => by
  have all := dn_all (r := 2 * k) (W := W) (dn_hyp ha sa) (dn_hyp hb sb) d
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_eq_mul_self (-1 : F)
  obtain ⟨P, hP⟩ : ∃ P : squareMatrix₁₅ F, P = (B : squareMatrix₁₅ F) * !![1, 1; -i, i] := ⟨_, rfl⟩
  have u : IsUnit P.det := by
    rw [hP, det_mul, det_fin_two_of]
    refine (mul_ne_zero hB fun g => ?_).isUnit
    have : i = 0 := by linear_combination g / 2
    simp [this] at hi
  refine eq_top_iff.2 fun c _ => ?_
  rw [← tensorAction_const_inv_cancel (r := 2 * k) u c]
  refine dn_top (W := Submodule.comap (dL fun _ => P) W) (fun X c m => ?_) (fun x e => ?_) _
  · rw [Submodule.mem_comap, tensorAction_tensorDerivation_of_intertwine (nonsing_inv_mul_cancel_right P (P * X) u).symm]; exact all _ _ m
  · obtain ⟨c, c', w, w', e⟩ := exists_tensorAction_single_eq_add_smul x e
    rw [Submodule.mem_comap, hP, tensorAction_const_mul, e F i hi.symm, map_add, map_smul]
    exact add_mem (h c w) (W.smul_mem i (h c' w'))

end MumfordTateTateForms.LG.Sd
