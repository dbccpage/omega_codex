import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Metaplectic.CentralExtensionSplitting
noncomputable section
namespace ArtinAllFields.EF.Sh.Meta.MetaplecticSplitting
open Function
variable {n q : ℕ} {K E : Type} [Field K] [CharZero K] [Group E] {π : E →* GL (Fin (n + 1)) K} {ℓ : Kˣ →* E} {C : Subgroup Kˣ} {𝔪 : NonUnitalSubring K}
  (h : IsCover q π ℓ C 𝔪) {i j k : Fin (n + 1)} {u v : Fin (n + 1) → K} {e f z : E} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) K} {γ : GL (Fin (n + 1)) K} {c : Kˣ}

def act : GL (Fin (n + 1)) K →* MulAut E :=
  π.liftOfSurjective h.onto ⟨MulAut.conj, fun a m => MulEquiv.ext fun x => (h.central a m x).mul_inv_cancel⟩

theorem act_pi (g e) : act h (π g) e = g * e * g⁻¹ := by simp [act]
theorem pi_act (γ e) : π (act h γ e) = γ * π e * γ⁻¹ := by obtain ⟨g, rfl⟩ := h.onto γ; simp [act_pi]
theorem act_ker (γ) (m : π z = 1) : act h γ z = z := by
  obtain ⟨g, rfl⟩ := h.onto γ; rw [act_pi, (h.central z m g).symm.mul_inv_cancel]
theorem fib (m : π e = π f) : ∃ z, π z = 1 ∧ e = z * f := ⟨e / f, by simp [m], by simp⟩

include h in
theorem of_sq (m : π z = 1) (s : z * z = 1) : z = 1 := by
  obtain ⟨k, rfl⟩ := h.odd
  rw [← h.pow z m, pow_succ, pow_mul, sq, s]; simp

theorem act_invol (s : γ * γ = 1) (m : γ * π e * γ⁻¹ = π e) : act h γ e = e := by
  obtain ⟨z, hz, k⟩ := fib ((pi_act h γ e).trans m)
  have : act h γ (act h γ e) = e := by rw [← MulAut.mul_apply, ← map_mul, s]; simp
  rw [k, of_sq h hz (by simpa [k, act_ker h γ hz, ← mul_assoc] using this), one_mul]

theorem eq_of_inv (γ) (m : π e = π f) (a : act h γ e = e⁻¹) (b : act h γ f = f⁻¹) : e = f := by
  obtain ⟨z, hz, rfl⟩ := fib m
  rw [map_mul, act_ker h γ hz, b, (h.central z hz f).mul_inv] at a
  rw [of_sq h hz (eq_inv_iff_mul_eq_one.1 (mul_right_cancel a)), one_mul]

def hat (_ : IsCover q π ℓ C 𝔪) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : E := invFun (fun e => (π e).val) (1 + (q : K)⁻¹ • A) ^ q

theorem hat_eq (m : (π e).val = 1 + (q : K)⁻¹ • A) : hat h A = e ^ q := by
  obtain ⟨z, hz, k⟩ := fib (Units.ext ((invFun_eq (f := fun e => (π e).val) ⟨e, m⟩).trans m.symm))
  rw [hat, k, (h.central z hz e).mul_pow, h.pow z hz, one_mul]

include h in
theorem root (a : A * A = 0) : ∃ e, (π e).val = 1 + (q : K)⁻¹ • A :=
  h.onto.exists.1 (IsNilpotent.isUnit_one_add (r := (q : K)⁻¹ • A) ⟨2, by simp [sq, a]⟩)

theorem pi_hat (a : A * A = 0) : (π (hat h A)).val = 1 + A := by
  obtain ⟨e, m⟩ := root h a
  have p (k : ℕ) : (π (e ^ k)).val = 1 + (k : K) • (q : K)⁻¹ • A := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, map_mul, Units.val_mul, ih, m]; simp [mul_add, add_mul, a]; module
  rw [hat_eq h m, p, smul_inv_smul₀ (mod_cast h.odd.pos.ne')]

theorem act_hat (a : A * A = 0) (c : γ.val * A = B * γ.val) : act h γ (hat h A) = hat h B := by
  obtain ⟨e, m⟩ := root h a
  rw [hat_eq h m, map_pow, hat_eq h (e := act h γ e)]
  rw [pi_act, Units.val_mul, Units.mul_inv_eq_iff_eq_mul]; simp [m, mul_add, add_mul, c]

theorem hat_add (a : A * A = 0) (b : B * B = 0) (ab : A * B = 0) (ba : B * A = 0) : hat h (A + B) = hat h A * hat h B := by
  obtain ⟨e, m⟩ := root h a
  have b' : ((q : K)⁻¹ • B) * ((q : K)⁻¹ • B) = 0 := by simp [b]
  have c : Commute e (hat h ((q : K)⁻¹ • B)) :=
    mul_inv_eq_iff_eq_mul.1 ((act_pi h _ _).symm.trans (act_hat h b' (by simp [m, mul_add, add_mul, ab, ba])))
  rw [hat_eq h m, hat_eq h (pi_hat h b'), ← c.mul_pow]
  exact hat_eq h (by simp [m, pi_hat h b', mul_add, add_mul, ab]; module)

def cm (k : Fin (n + 1)) (v : Fin (n + 1) → K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K := .of fun i j => if j = k then v i else 0

theorem cm_mul : cm j u * cm k v = cm k (v j • u) := by ext a b; by_cases e : b = k <;> simp [cm, Matrix.mul_apply, e, mul_comm]
theorem cm_zero (z : v j = 0) : cm j u * cm k v = 0 := by rw [cm_mul, z]; ext; simp [cm]
theorem cm_add : cm k (u + v) = cm k u + cm k v := by ext a b; by_cases e : b = k <;> simp [cm, e]

def Y (k : Fin (n + 1)) (v : Fin (n + 1) → K) : E := hat h (cm k v)

theorem pi_Y (z : v k = 0) : (π (Y h k v)).val = 1 + cm k v := pi_hat h (cm_zero z)
theorem pi_x (ne : i ≠ j) (a : K) : (π (Y h j (Pi.single i a))).val = 1 + .single i j a := by
  rw [pi_Y h (by simp [ne])]; ext; simp [cm, Matrix.single, Pi.single_apply]; grind
theorem Y_add (a : u k = 0) (b : v k = 0) : Y h k (u + v) = Y h k u * Y h k v := by
  rw [Y, cm_add]; exact hat_add h (cm_zero a) (cm_zero b) (cm_zero b) (cm_zero a)
@[simp] theorem Y_zero : Y h k 0 = 1 := by simpa using Y_add h (k := k) (u := 0) (v := 0) rfl rfl
theorem Y_neg (z : v k = 0) : Y h k (-v) = (Y h k v)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← Y_add h (by simpa) z]; simp)

theorem column_lift_mul_column_lift (a : u j = 0) (z : u k = 0) (b : v k = 0) : Y h j u * Y h k v = Y h k (v + v j • u) * Y h j u :=
  mul_inv_eq_iff_eq_mul.1 ((act_pi h _ _).symm.trans (act_hat h (cm_zero b) (by rw [pi_Y h a, mul_add, cm_zero z]; simp [add_mul, cm_mul, cm_add])))
theorem YY' (a : u j = 0) (z : v j = 0) (b : v k = 0) : Y h j u * Y h k v = Y h k v * Y h j (u - u k • v) := by
  rw [column_lift_mul_column_lift h b z (by simp [a, z])]; simp [b]

theorem act_dg_lifted_column (t) (z : v k = 0) : act h (dg t) (Y h k v) = Y h k fun i => (t i * (t k)⁻¹).val * v i := act_hat h (cm_zero z) (by
  ext a b; by_cases e : b = k <;> simp [cm, e]; field_simp)
theorem act_dg_lifted_column_single (t) (ne : i ≠ j) (a : K) : act h (dg t) (Y h j (Pi.single i a)) = Y h j (Pi.single i ((t i * (t j)⁻¹).val * a)) := by
  rw [act_dg_lifted_column h t (by simp [ne])]; exact congrArg _ (funext fun k => by by_cases e : k = i <;> simp [e])

def W : Equiv.Perm (Fin (n + 1)) →* GL (Fin (n + 1)) K := Matrix.permMatrixHom.toHomUnits

theorem W_mul {σ : Equiv.Perm (Fin (n + 1))} (e : ∀ i j, A i j = B (σ i) (σ j)) : (W σ : GL _ K).val * A = B * (W σ : GL _ K).val :=
  (PEquiv.toMatrix_toPEquiv_mul _ A).trans (.trans (by ext; simp [e, Equiv.Perm.inv_def]) (PEquiv.mul_toMatrix_toPEquiv B _).symm)
theorem weylElement_conj_diagonalGL (σ : Equiv.Perm (Fin (n + 1))) : W σ * dg (Pi.mulSingle i c) * (W σ)⁻¹ = dg (Pi.mulSingle (σ i) c) :=
  mul_inv_eq_iff_eq_mul.2 (Units.ext (W_mul (by simp [Matrix.diagonal_apply, Pi.mulSingle_apply])))
theorem W_x (σ) (ne : i ≠ j) (a : K) : act h (W σ) (Y h j (Pi.single i a)) = Y h (σ j) (Pi.single (σ i) a) :=
  act_hat h (cm_zero (by simp [ne])) (W_mul (by simp [cm, Pi.single_apply]))

def T (i : Fin (n + 1)) : Kˣ →* E := (act h (W (Equiv.swap i (.last n)))).toMonoidHom.comp ℓ

theorem T_eq : T h i c = act h (W (Equiv.swap i (.last n))) (ℓ c) := rfl
theorem pi_T (i c) : π (T h i c) = dg (Pi.mulSingle i c) := by rw [T_eq, pi_act, h.last, weylElement_conj_diagonalGL, Equiv.swap_apply_right]
theorem T_last : T h (.last n) c = ℓ c := by rw [T_eq, Equiv.swap_self, ← Equiv.Perm.one_def, map_one, map_one]; rfl
theorem T_comm (i) (m : c ∈ C) {t} (d : π e = dg t) : Commute (T h i c) e :=
  h.comm _ _ _ _ (pi_T h i c) d fun k => by by_cases e : k = i <;> simp [e, m]
theorem act_dg_lifted_torus (t i) (m : c ∈ C) : act h (dg t) (T h i c) = T h i c := by
  obtain ⟨e, d⟩ := h.onto (dg t)
  rw [← d, act_pi, (T_comm h i m d).symm.mul_inv_cancel]

theorem W_T (i j c) : act h (W (Equiv.swap i j)) (T h i c) = T h j c := by
  obtain rfl | a := eq_or_ne (Fin.last n) i
  · rw [T_last, T_eq, Equiv.swap_comm]
  rw [T_eq, ← MulAut.mul_apply, ← map_mul, ← map_mul]
  obtain rfl | b := eq_or_ne (Fin.last n) j
  · rw [Equiv.swap_mul_self, T_last]; simp
  have e := Equiv.swap_apply_of_ne_of_ne a b
  rw [Equiv.mul_swap_eq_swap_mul, e, Equiv.swap_apply_left, map_mul, map_mul, MulAut.mul_apply, T_eq]
  exact congrArg _ (act_invol h (by rw [← map_mul, Equiv.swap_mul_self, map_one]) (by rw [h.last, weylElement_conj_diagonalGL, e]))

theorem opp (ne : i ≠ j) {a b : K} {r : Kˣ} (m : r ∈ C) (e : r.val = 1 + a * b) : Y h j (Pi.single i a) * Y h i (Pi.single j b) =
    Y h i (Pi.single j (r⁻¹.val * b)) * (T h i r * T h j r⁻¹) * Y h j (Pi.single i (r⁻¹.val * a)) := by
  by_cases z : a * b = 0
  · obtain rfl : r = 1 := by simpa [z] using e
    obtain rfl | rfl := mul_eq_zero.1 z <;> simp
  obtain ⟨a0, b0⟩ := mul_ne_zero_iff.1 z
  obtain ⟨γ, x, y, s, t⟩ : ∃ γ, (∀ c : K, act h γ (Y h j (Pi.single i (c * a))) = (Y h i (Pi.single j (c * b)))⁻¹) ∧
      (∀ c : K, act h γ (Y h i (Pi.single j (c * b))) = (Y h j (Pi.single i (c * a)))⁻¹) ∧ act h γ (T h i r) = T h j r ∧ act h γ (T h j r) = T h i r := by
    refine ⟨W (Equiv.swap i j) * dg (Pi.mulSingle i (.mk0 (-b / a) (by simp [a0, b0]))), fun c => ?_, fun c => ?_, ?_, ?_⟩ <;> rw [map_mul, MulAut.mul_apply]
    iterate 2
      rw [act_dg_lifted_column_single h _ (by tauto), W_x h _ (by tauto), Equiv.swap_apply_left, Equiv.swap_apply_right, ← Y_neg h (by simp [ne]), ← Pi.single_neg]
      congr 2; simp [ne]; field_simp
    · rw [act_dg_lifted_torus h _ _ m, W_T]
    · rw [act_dg_lifted_torus h _ _ m, Equiv.swap_comm, W_T]
  rw [← mul_inv_eq_iff_eq_mul, ← inv_mul_eq_iff_eq_mul]
  have x1 := x 1
  have y1 := y 1
  simp only [one_mul] at x1 y1
  refine eq_of_inv h γ ?_ (by simp [x, y, x1, y1, mul_assoc]) (by simp [s, t])
  rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul]
  have d (i c) : (π (T h i c)).val = 1 + (c.val - 1) • .single i i 1 := by
    ext; simp [pi_T, Matrix.diagonal_apply, Matrix.single, Matrix.one_apply, Pi.mulSingle_apply, apply_ite Units.val]; grind
  have u {i j} (ne : i ≠ j) (a : K) : (π (Y h j (Pi.single i a))).val = 1 + a • .single i j 1 := by simp [pi_x h ne]
  have o {i j : Fin (n + 1)} (ne : i ≠ j) (k l : Fin (n + 1)) : Matrix.single k i (1 : K) * Matrix.single j l (1 : K) = 0 := by simp [ne]
  refine Units.ext ?_
  simp only [map_mul, Units.val_mul, d, u ne, u ne.symm, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, Matrix.single_mul_single_same,
    o ne, o ne.symm, smul_zero, add_zero, Units.val_inv_eq_inv_val]
  have r0 := r.ne_zero
  clear * - r0 e
  match_scalars <;> grind

end ArtinAllFields.EF.Sh.Meta.MetaplecticSplitting
