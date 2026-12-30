import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.TwistedGroupLifts
set_option autoImplicit false
open scoped Matrix Classical
open ArtinGalois.Lift
noncomputable section
namespace ArtinGaloisProofs.B3proj
variable {n : ℕ} {A : Type} [CommRing A]

def EntriesInIdealPow (J : Ideal A) (k : ℕ) (X : Matrix (Fin n) (Fin n) A) : Prop := ∀ i j, X i j ∈ J ^ k

theorem EntriesInIdealPow.zero' (J : Ideal A) (X : Matrix (Fin n) (Fin n) A) : EntriesInIdealPow J 0 X := fun i j => by simp

theorem EntriesInIdealPow.mul {J : Ideal A} {a b : ℕ} {X Y : Matrix (Fin n) (Fin n) A} (hX : EntriesInIdealPow J a X) (hY : EntriesInIdealPow J b Y) :
    EntriesInIdealPow J (a + b) (X * Y) := fun i j => by
  rw [Matrix.mul_apply, pow_add]
  exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_mul (hX i l) (hY l j)

theorem EntriesInIdealPow.mul_left {J : Ideal A} {a : ℕ} {X : Matrix (Fin n) (Fin n) A} (hX : EntriesInIdealPow J a X) (Z : Matrix (Fin n) (Fin n) A) :
    EntriesInIdealPow J a (Z * X) := by simpa using (EntriesInIdealPow.zero' J Z).mul hX

theorem EntriesInIdealPow.mul_right {J : Ideal A} {a : ℕ} {X : Matrix (Fin n) (Fin n) A} (hX : EntriesInIdealPow J a X) (Z : Matrix (Fin n) (Fin n) A) :
    EntriesInIdealPow J a (X * Z) := by simpa using hX.mul (EntriesInIdealPow.zero' J Z)

theorem EntriesInIdealPow.add {J : Ideal A} {a : ℕ} {X Y : Matrix (Fin n) (Fin n) A} (hX : EntriesInIdealPow J a X) (hY : EntriesInIdealPow J a Y) :
    EntriesInIdealPow J a (X + Y) := fun i j => add_mem (hX i j) (hY i j)

theorem EntriesInIdealPow.sub {J : Ideal A} {a : ℕ} {X Y : Matrix (Fin n) (Fin n) A} (hX : EntriesInIdealPow J a X) (hY : EntriesInIdealPow J a Y) :
    EntriesInIdealPow J a (X - Y) := fun i j => sub_mem (hX i j) (hY i j)

theorem EntriesInIdealPow.mono {J : Ideal A} {a b : ℕ} {X : Matrix (Fin n) (Fin n) A} (hX : EntriesInIdealPow J b X) (h : a ≤ b) : EntriesInIdealPow J a X :=
  fun i j => Ideal.pow_le_pow_right h (hX i j)

theorem cong_iff {J : Ideal A} {X Y : Matrix (Fin n) (Fin n) A} : Cong J X Y ↔ EntriesInIdealPow J 1 (X - Y) := by
  simp [Cong, EntriesInIdealPow]

theorem haus [IsNoetherianRing A] [IsLocalRing A] {X : Matrix (Fin n) (Fin n) A}
    (h : ∀ k, EntriesInIdealPow (Ring.jacobson A) k X) : X = 0 := by
  ext i j
  have hJ : Ring.jacobson A ≠ ⊤ := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]; exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  have : X i j ∈ ⨅ k, Ring.jacobson A ^ k := Ideal.mem_iInf.mpr fun k => h k i j
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ hJ] at this
  simpa using this

theorem van [IsNoetherianRing A] [IsLocalRing A] {X : Matrix (Fin n) (Fin n) A}
    (h : ∀ k, EntriesInIdealPow (Ring.jacobson A) k X → EntriesInIdealPow (Ring.jacobson A) (k + 1) X) : X = 0 :=
  haus fun k => k.rec (EntriesInIdealPow.zero' _ X) h

theorem unit_of_sub_one [IsLocalRing A] {x : A} (h : x - 1 ∈ Ring.jacobson A) : IsUnit x := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at h
  by_contra hx
  have h' : x ∈ IsLocalRing.maximalIdeal A := hx
  have := sub_mem h' h
  exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using this))

theorem half [IsLocalRing A] {p : ℕ} (ho : Odd p) (hp : (p : A) ∈ Ring.jacobson A) :
    ∃ c : A, c * 2 = 1 := by
  obtain ⟨b, rfl⟩ := ho
  obtain ⟨u, hu⟩ := unit_of_sub_one (x := (2 : A) * -(b : A)) (by
    have := neg_mem hp
    push_cast at this
    convert this using 1
    ring)
  exact ⟨↑u⁻¹ * -(b : A), by rw [mul_assoc, mul_comm (-(b : A)) 2, ← hu, Units.inv_mul]⟩

def red (J : Ideal A) (k : ℕ) : GL (Fin n) A →* GL (Fin n) (A ⧸ J ^ k) :=
  Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (J ^ k))

theorem red_eq {J : Ideal A} {k : ℕ} {X Y : GL (Fin n) A} :
    red J k X = red J k Y ↔ EntriesInIdealPow J k (X.val - Y.val) := by
  constructor
  · intro h i j
    have := congrArg (fun Z : GL (Fin n) (A ⧸ J ^ k) => Z.val i j) h
    exact Ideal.Quotient.eq.mp this
  · intro h
    ext i j
    exact Ideal.Quotient.eq.mpr (h i j)

theorem red_one {J : Ideal A} {k : ℕ} {X : GL (Fin n) A} :
    red J k X = 1 ↔ EntriesInIdealPow J k (X.val - 1) := by
  rw [← map_one (red (n := n) J k), red_eq, Units.val_one]

theorem eq_of_red [IsNoetherianRing A] [IsLocalRing A] {X Y : GL (Fin n) A}
    (h : ∀ k, red (Ring.jacobson A) k X = red (Ring.jacobson A) k Y) : X = Y :=
  Units.ext (sub_eq_zero.mp (haus fun k => red_eq.mp (h k)))

theorem red_mono {J : Ideal A} {a b : ℕ} {X Y : GL (Fin n) A} (h : red J b X = red J b Y) (hab : a ≤ b) :
    red J a X = red J a Y := red_eq.mpr ((red_eq.mp h).mono hab)

theorem pow_red {J : Ideal A} {p : ℕ} (hp : (p : A) ∈ J) {y : GL (Fin n) A} (hy : red J 1 y = 1) (m : ℕ) :
    red J (m + 1) (y ^ p ^ m) = 1 := by
  induction m with
  | zero => simpa using hy
  | succ m ih =>
    rw [show y ^ p ^ (m + 1) = (y ^ p ^ m) ^ p by rw [pow_succ, pow_mul]]
    rw [red_one] at ih ⊢
    generalize y ^ p ^ m = z at ih ⊢
    have key : ∀ t : ℕ, EntriesInIdealPow J (m + 2) (z.val ^ t - 1 - (t : A) • (z.val - 1)) := by
      intro t
      induction t with
      | zero => intro i j; simp
      | succ t it =>
        have h1 : EntriesInIdealPow J (m + 2) ((z.val ^ t - 1) * (z.val - 1)) := by
          have h2 : EntriesInIdealPow J (m + 1) (z.val ^ t - 1) := by
            have h3 : EntriesInIdealPow J (m + 1) ((t : A) • (z.val - 1)) := fun i j => Ideal.mul_mem_left _ _ (ih i j)
            have := (it.mono (Nat.le_succ _)).add h3
            simpa using this
          exact (h2.mul ih).mono (by omega)
        have := it.add h1
        convert this using 1
        rw [pow_succ, Nat.cast_succ, add_smul, one_smul]
        simp only [mul_sub, sub_mul, mul_one, one_mul]
        abel
    have h3 : EntriesInIdealPow J (m + 2) ((p : A) • (z.val - 1)) := fun i j => by
      have := Ideal.mul_mem_mul hp (ih i j)
      rwa [← pow_succ'] at this
    have := (key p).add h3
    rw [Units.val_pow_eq_pow_val]
    simpa using this

theorem proj_unique [IsNoetherianRing A] [IsLocalRing A] {c : A} (hc : c * 2 = 1)
    {X e f : Matrix (Fin n) (Fin n) A} (hX : EntriesInIdealPow (Ring.jacobson A) 1 (X - (1 - (2 : A) • eb n A)))
    (he : e * e = e ∧ Commute e X ∧ Cong (Ring.jacobson A) e (eb n A))
    (hf : f * f = f ∧ Commute f X ∧ Cong (Ring.jacobson A) f (eb n A)) : f = e := by
  set J := Ring.jacobson A
  have two : ∀ {k} {u : Matrix (Fin n) (Fin n) A}, EntriesInIdealPow J k ((2 : A) • u) → EntriesInIdealPow J k u := fun {k u} h i j => by
    have := Ideal.mul_mem_left _ c (h i j)
    simpa [Matrix.smul_apply, ← mul_assoc, hc] using this
  set E := X - (1 - (2 : A) • e) with hE
  have hEs : EntriesInIdealPow J 1 E := by
    have h2 : EntriesInIdealPow J 1 ((2 : A) • (e - eb n A)) := fun i j => Ideal.mul_mem_left _ _ ((cong_iff.mp he.2.2) i j)
    convert hX.add h2 using 1
    rw [hE, smul_sub]; abel
  have hXE : X = 1 - (2 : A) • e + E := by rw [hE]; abel
  have gen : ∀ u, Commute u X → (e * u = 0 ∧ u * e = u) ∨ (e * u = u ∧ u * e = 0) → u = 0 := by
    intro u hu h
    refine van fun k hk => two ?_
    have h1 : EntriesInIdealPow J (k + 1) (u * E - E * u) :=
      (hk.mul hEs).sub ((hEs.mul hk).mono (by omega))
    have h2 : u * X = X * u := hu
    rw [hXE] at h2
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul] at h2
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · convert h1 using 1
      rw [ha, hb, smul_zero] at h2
      linear_combination (norm := module) (-1 : A) • h2
    · intro i j
      have h3 := (h1 i j)
      rw [ha, hb, smul_zero] at h2
      have : (2 : A) • u = E * u - u * E := by linear_combination (norm := module) h2
      rw [this, ← neg_sub]
      exact neg_mem h3
  have hee := he.1
  have u1 : (1 - e) * f * e = 0 := gen _
    ((((Commute.one_left X).sub_left he.2.1).mul_left hf.2.1).mul_left he.2.1)
    (Or.inl ⟨by simp [sub_mul, mul_sub, ← mul_assoc, hee], by simp [mul_assoc, hee]⟩)
  have u2 : e * f * (1 - e) = 0 := gen _
    ((he.2.1.mul_left hf.2.1).mul_left ((Commute.one_left X).sub_left he.2.1))
    (Or.inr ⟨by simp [← mul_assoc, hee], by simp [mul_assoc, sub_mul, hee]⟩)
  have hef : e * f = f * e := by
    simp only [sub_mul, one_mul, sub_eq_zero] at u1
    simp only [mul_sub, mul_one, sub_eq_zero] at u2
    rw [u2, ← u1]
  set w := f - e with hw
  have hw3 : w * w * w = w := by
    have h1 : f * f = f := hf.1
    have h1' : ∀ Z, f * (f * Z) = f * Z := fun Z => by rw [← mul_assoc, h1]
    have h2' : ∀ Z, e * (e * Z) = e * Z := fun Z => by rw [← mul_assoc, hee]
    have h3' : ∀ Z, e * (f * Z) = f * (e * Z) := fun Z => by rw [← mul_assoc, hef, mul_assoc]
    simp only [hw, sub_mul, mul_sub, mul_assoc, h1, hee, hef, h1', h2', h3']
    abel
  have hw1 : EntriesInIdealPow J 1 w := by
    have := (cong_iff.mp hf.2.2).sub (cong_iff.mp he.2.2)
    simpa [hw] using this
  exact sub_eq_zero.mp (van (X := w) fun k hk => by
    have := ((hk.mul hw1).mul hw1).mono (show k + 1 ≤ k + 1 + 1 by omega)
    rwa [hw3] at this)

theorem trace_blockIdempotent {b : ℕ} (h : n = 2 * b + 1) : (eb n A).trace = (b : A) := by
  subst h
  rw [eb, Matrix.trace_diagonal, Fin.sum_univ_eq_sum_range (fun i => if i ≤ (2 * b + 1) / 2 then (0 : A) else 1)]
  rw [show (2 * b + 1) / 2 = b by omega, show 2 * b + 1 = (b + 1) + b by omega, Finset.sum_range_add]
  rw [Finset.sum_eq_zero fun i hi => if_pos (by simp at hi; omega),
    Finset.sum_congr rfl fun i _ => if_neg (show ¬ b + 1 + i ≤ b by omega)]
  simp

theorem blockIdempotent_mul_self : eb n A * eb n A = eb n A := by
  rw [eb, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  split <;> simp

theorem signMatrix_neg_one : sg n A (-1) = 1 - (2 : A) • eb n A := by
  ext i j
  by_cases h : i = j
  · subst h; simp [sg, eb]; split <;> norm_num
  · simp [sg, eb, h]

theorem signMatrix_one_eq_one : sg n A 1 = 1 := by simp [sg]

theorem trace_proj [IsLocalRing A] {b : ℕ} (hn : n = 2 * b + 1) {e : Matrix (Fin n) (Fin n) A}
    (he : e * e = e) (hc : Cong (Ring.jacobson A) e (eb n A)) : e.trace = (b : A) := by
  set J := Ring.jacobson A
  set T := e * eb n A + (1 - e) * (1 - eb n A) with hT
  let π := (Ideal.Quotient.mk J).mapMatrix (m := Fin n)
  have h1 : π e = π (eb n A) := by
    ext i j; exact Ideal.Quotient.eq.mpr (hc i j)
  have h2 : π T = 1 := by
    simp only [hT, map_add, map_mul, map_sub, map_one, h1]
    rw [show π (eb n A) * π (eb n A) = π (eb n A) by rw [← map_mul, blockIdempotent_mul_self]]
    simp [sub_mul, mul_sub, ← map_mul, blockIdempotent_mul_self]
  have h3 : IsUnit T := by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply unit_of_sub_one
    rw [← Ideal.Quotient.eq, RingHom.map_det, map_one]
    show (π T).det = 1
    rw [h2, Matrix.det_one]
  have h4 : e * T = T * eb n A := by
    simp [hT, mul_add, add_mul, sub_mul, mul_sub, mul_assoc, blockIdempotent_mul_self, ← mul_assoc e e, he]
  obtain ⟨u, hu⟩ := h3
  rw [← hu] at h4
  have : e = u.val * eb n A * u⁻¹.val := by rw [← h4, mul_assoc, Units.mul_inv, mul_one]
  rw [this, Matrix.trace_units_conj, trace_blockIdempotent hn]

end ArtinGaloisProofs.B3proj
