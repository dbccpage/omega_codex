import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Discs.NullValues
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Parts.Part03

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace C
open B
variable {g : ℕ} {Ω : Mat ℂ g} {σ : ℂ ≃+* ℂ} {a : ℂ}

theorem key (hF : Facts g) (hR : RieRow) (hP : SupRow) (s : Sieg Ω) (hσ : σ (ee (1 / 8)) = ee (1 / 8)) (a0 : a ≠ 0)
    (h0 : ∀ β, σ (X0 Ω β 0) = a * X0 Ω β 0) {x y u w : Vr g} {r t : ℂ} (hx : ∀ β, σ (X0 Ω β x) = a * r * X0 Ω β u)
    (hy : ∀ β, σ (X0 Ω β y) = a * t * X0 Ω β w) (i j) :
    σ (X0 Ω i (x + y)) * σ (X0 Ω j (x - y)) = a ^ 2 * (r ^ 2 * t ^ 2) * (X0 Ω i (u + w) * X0 Ω j (u - w)) := by
  obtain ⟨p, q, h1, h2, h3⟩ := pick hP s i j
  obtain ⟨κ, μ, hκ, R⟩ := rieMu hF hR ![i, j, p, q] h3
  have hh : ∀ x y : Vr g, hd ![x + y, x - y, 0, 0] = ![x, x, y, y] := fun x y => by
    funext k; fin_cases k <;> simp [hd] <;> module
  have R1 := R Ω s ![u + w, u - w, 0, 0]
  have R2 := congrArg σ (R Ω s ![x + y, x - y, 0, 0])
  rw [hh] at R1 R2
  simp only [Fin.prod_univ_four, cons_val, map_mul, map_sum, map_inv₀, map_pow, map_ofNat, fun h => (hκ h).fix hσ, h0, hx, hy] at R1 R2
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 a0) (mul_ne_zero h1 h2))
  have := congrArg (a ^ 4 * r ^ 2 * t ^ 2 * ·) R1
  simp only [Finset.mul_sum] at this
  have t := R2.trans ((Finset.sum_congr rfl fun h _ => by ring).trans this.symm)
  linear_combination t

theorem matrix_of (hF : Facts g) (hR : RieRow) (hP : SupRow) (hT : TorusRow) (s : Sieg Ω) (hσ : σ (ee (1 / 8)) = ee (1 / 8)) (a0 : a ≠ 0)
    (h0 : ∀ β, σ (X0 Ω β 0) = a * X0 Ω β 0) {M : ℕ} (M0 : M ≠ 0) :
    ∃ U : Mx g ℤ, ∀ m, ∃ r, ∀ β, σ (X0 Ω β (rr M m)) = a * r * X0 Ω β (rr M (U *ᵥ m)) := by
  have M1 : (M : ℝ) ≠ 0 := by exact_mod_cast M0
  let G : AddSubgroup (Vr g × Vr g) := AddSubgroup.ofSub {p | ∃ r, ∀ β, σ (X0 Ω β p.1) = a * r * X0 Ω β p.2}
    ⟨0, 1, fun β => by simpa using h0 β⟩ (by
      rintro ⟨x, u⟩ ⟨r, hx⟩ ⟨y, w⟩ ⟨t, hy⟩
      obtain ⟨i, hi⟩ := exists_thetaChar_ne_zero hF s (x + y)
      have hi' := σ.map_ne_zero_iff.2 hi
      refine ⟨a * (r ^ 2 * t ^ 2) * X0 Ω i (u + w) / σ (X0 Ω i (x + y)), fun j => ?_⟩
      have := key hF hR hP s hσ a0 h0 hx hy i j
      simp only [Prod.neg_mk, Prod.mk_add_mk, ← sub_eq_add_neg]
      field_simp
      linear_combination this)
  have hG : ∀ x u, (x, u) ∈ G ↔ ∃ r, ∀ β, σ (X0 Ω β x) = a * r * X0 Ω β u := fun _ _ => Iff.rfl
  clear_value G
  have ex : ∀ m, ∃ v, (rr M m, rr M v) ∈ G := fun m => by
    have t := (hT g Ω s).2.2 σ Ω a s hσ (funext fun β => by simpa [X0_zero] using h0 β)
    obtain ⟨u, r, hu⟩ := ((hT g Ω s).2.1 (σ ∘ Xv Ω (rr M m)) ⟨by
      obtain ⟨i, hi⟩ := exists_thetaChar_ne_zero hF s (rr M m)
      exact Function.ne_iff.2 ⟨i, σ.map_ne_zero_iff.2 hi⟩, fun f hf => by
      obtain ⟨f', h', rfl⟩ := t ▸ hf
      have := MvPolynomial.map_eval σ.toRingHom (Xv Ω (rr M m)) f'
      rw [h'.2, map_zero] at this
      exact this.symm⟩).2
    have m1 : (rr M m, u) ∈ G := (hG _ _).2 ⟨r / a, fun β => by rw [mul_div_cancel₀ _ a0]; exact congrFun hu β⟩
    obtain ⟨t, ht⟩ := (hG ((4 * M) • rr M m) ((4 * M) • u)).1 (G.nsmul_mem m1 (4 * M))
    have e : (4 * M) • rr M m = 0 + zr (4 • m) := by funext i; simp [rr, zr]; field_simp
    have z : RealAlternatingForm 0 (zr (4 • m)) = 0 := by simp [RealAlternatingForm]
    simp only [e, per4 hF s, z, zero_div, expTwoPiI_zero, one_mul, h0] at ht
    obtain ⟨v, hv⟩ := ((hP g Ω s 0).2 ((4 * M) • u)).1 ⟨t, funext fun β => mul_left_cancel₀ a0 ((ht β).trans (mul_assoc _ _ _))⟩
    refine ⟨-v, ?_⟩
    convert m1
    funext i
    have := congrFun hv i
    simp [zr] at this
    simp only [rr, Pi.neg_apply]
    field_simp; push_cast; linarith
  choose v hv using ex
  refine ⟨of fun i j => v (Pi.single j 1) i, fun m => (hG _ _).1 ?_⟩
  convert G.sum_mem fun j (_ : j ∈ Finset.univ) => G.zsmul_mem (hv (Pi.single j 1)) (m j) using 1
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp [Prod.fst_sum, rr, Pi.single_apply, ite_div, div_eq_mul_inv]
  · simp only [Prod.snd_sum, rr, mulVec, dotProduct, of_apply, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply]
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [zsmul_eq_mul]; ring

theorem parts_lemma73 (k : ℤ) (x : ℝ) : ee (k * x) = ee x ^ k := by unfold ee; rw [← exp_int_mul]; congr 1; push_cast; ring
theorem parts_lemma13 (a b : Fin (g + g) → ℤ) : IntegralBilinearForm a b = -IntegralBilinearForm b a := by
  have := symplecticForm_antisymm₃ (zr a) (zr b)
  rw [realSymplectic_intToRealVec, realSymplectic_intToRealVec] at this
  exact_mod_cast this
theorem per_level (hF : Facts g) (s : Sieg Ω) {M : ℕ} (M0 : M ≠ 0) (β m l) :
    X0 Ω β (rr M (m + (4 * M) • l)) = (ee (1 / M) ^ IntegralBilinearForm m l) ^ 2 * X0 Ω β (rr M m) := by
  have M1 : (M : ℝ) ≠ 0 := by exact_mod_cast M0
  have e : rr M (m + (4 * M) • l) = rr M m + zr (4 • l) := by funext i; simp [rr, zr]; field_simp
  rw [e, per4 hF s, ← parts_lemma73, ← expTwoPiI_natCast_mul, intToRealVec_four_smul, scaledIntVector_eq_inv_natCast_smul, realSymplectic_smul, realSymplectic_intToRealVec]
  congr 2; push_cast; ring
theorem parts_lemma12 {N : ℕ} (N0 : N ≠ 0) (m m' : Fin (g + g) → ℤ) :
    exp (2 * Real.pi * I * IntMatrixBilinearForm (StandardAlternatingMatrix₂ ℤ g) (rq N m) (zc m')) = (((ee (1 / (16 * N ^ 2 : ℕ)) ^ IntegralBilinearForm m m') ^ 2) ^ 2) ^ (4 * N) := by
  have N1 : (N : ℂ) ≠ 0 := by exact_mod_cast N0
  have : IntMatrixBilinearForm (StandardAlternatingMatrix₂ ℤ g) (rq N m) (zc m') = IntegralBilinearForm m m' / N := by
    simp only [IntMatrixBilinearForm, IntegralBilinearForm, rq, zc, dotProduct, mulVec, Finset.mul_sum]
    push_cast
    simp only [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [this, ← parts_lemma73, ← expTwoPiI_natCast_mul, ← expTwoPiI_natCast_mul, ← expTwoPiI_natCast_mul, ee]
  congr 2; push_cast; field_simp; ring
end C
open B C

theorem lawJoin_of (hS : Stk) : LawJoin := by
  intro hR hP hT hρ g Ω c σ N s c0 N0 h32 hc
  have hF := (hS.facts g).toFacts
  have hσ : σ (ee (1 / 8)) = ee (1 / 8) := by
    have : ee (1 / 8) = ee (1 / 32) ^ 4 := by rw [← expTwoPiI_natCast_mul]; norm_num
    rw [this, map_pow, h32]
  have c1 := σ.map_ne_zero_iff.2 c0
  have a0 := div_ne_zero c0 c1
  have h0 : ∀ β, σ (X0 Ω β 0) = c / σ c * X0 Ω β 0 := fun β => by
    rw [X0_zero, div_mul_eq_mul_div, eq_div_iff c1, ← hc, map_mul, mul_comm]
  have M0 : 16 * N ^ 2 ≠ 0 := by positivity
  obtain ⟨U, hU⟩ := matrix_of hF hR hP hT s hσ a0 h0 M0
  simp only [parts_lemma12 N0, map_pow, map_zpow₀]
  generalize hM : 16 * N ^ 2 = M at M0 hU
  choose r hr using hU
  have r0 : ∀ m, r m ≠ 0 := fun m z => by
    obtain ⟨i, hi⟩ := exists_thetaChar_ne_zero hF s (rr M m)
    exact σ.map_ne_zero_iff.2 hi (by simp [hr, z])
  let ρ : (Fin (g + g) → ℤ) → ℂˣ := fun m => Units.mk0 (r m) (r0 m)
  have ra : ∀ x y : Fin (g + g) → ℤ, rr M (x + y) = rr M x + rr M y ∧ rr M (x - y) = rr M x - rr M y := fun x y => by
    constructor <;> funext i <;> simp [rr, add_div, sub_div]
  have rz : rr M (0 : Fin (g + g) → ℤ) = 0 := by funext i; simp [rr]
  have ρ0 : ρ 0 = 1 := Units.ext (by
    obtain ⟨i, hi⟩ := exists_thetaChar_ne_zero hF s 0
    have := hr 0 i
    rw [mulVec_zero, rz, h0] at this
    exact mul_left_cancel₀ (mul_ne_zero a0 hi) (by simp only [ρ, Units.val_mk0, Units.val_one]; linear_combination -this))
  have par : ∀ x y, ρ (x + y) * ρ (x - y) = ρ x ^ 2 * ρ y ^ 2 := fun x y => Units.ext (by
    obtain ⟨i, hi⟩ := exists_thetaChar_ne_zero hF s (rr M (U *ᵥ (x + y)))
    obtain ⟨j, hj⟩ := exists_thetaChar_ne_zero hF s (rr M (U *ᵥ (x - y)))
    have := key hF hR hP s hσ a0 h0 (hr x) (hr y) i j
    rw [← (ra _ _).1, ← (ra _ _).1, ← (ra _ _).2, ← (ra _ _).2, ← mulVec_add, ← mulVec_sub, hr, hr] at this
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 a0) (mul_ne_zero hi hj)) ?_
    simp only [ρ, Units.val_mk0, Units.val_mul, Units.val_pow_eq_pow_val]
    linear_combination this)
  have z0 := exp_two_pi_I_ne_zero (1 / M)
  have z1 := σ.map_ne_zero_iff.2 z0
  have sh : ∀ m l, r (m + (4 * M) • l) * (ee (1 / M) ^ IntegralBilinearForm (U *ᵥ m) (U *ᵥ l)) ^ 2 = (σ (ee (1 / M)) ^ IntegralBilinearForm m l) ^ 2 * r m := fun m l => by
    obtain ⟨i, hi⟩ := exists_thetaChar_ne_zero hF s (rr M (U *ᵥ m))
    have := hr (m + (4 * M) • l) i
    rw [mulVec_add, mulVec_smul, per_level hF s M0, per_level hF s M0, map_mul, map_pow, map_zpow₀, hr] at this
    exact mul_left_cancel₀ (mul_ne_zero a0 hi) (by linear_combination -this)
  have four : ∀ m l, ((σ (ee (1 / M)) ^ IntegralBilinearForm m l) ^ 2) ^ 2 = ((ee (1 / M) ^ IntegralBilinearForm (U *ᵥ m) (U *ᵥ l)) ^ 2) ^ 2 := fun m l => by
    have e : r (m + (4 * M) • l) * r l = r (l + (4 * M) • m) * r m := congrArg Units.val (symm_of ρ0 par (4 * M) (fun y => Units.ext (by
      have := sh 0 y
      rw [show r 0 = 1 from congrArg Units.val ρ0] at this
      change r _ = 1
      simpa [IntegralBilinearForm, -nsmul_eq_mul] using this)) m l)
    have e1 := sh m l
    have e2 := sh l m
    rw [parts_lemma13 l, parts_lemma13 (U *ᵥ l), _root_.zpow_neg, _root_.zpow_neg, inv_pow, inv_pow,
      mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ (zpow_ne_zero _ z0)), mul_assoc, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ (zpow_ne_zero _ z1))] at e2
    generalize (σ (ee (1 / M)) ^ IntegralBilinearForm m l) ^ 2 = p at *
    generalize (ee (1 / M) ^ IntegralBilinearForm (U *ᵥ m) (U *ᵥ l)) ^ 2 = q at *
    exact mul_left_cancel₀ (mul_ne_zero (r0 m) (r0 l)) (by linear_combination (-p * r l) * e1 + p * q * e + q * r m * e2)
  refine ⟨U, fun m β => ?_, fun m m' => by rw [four]⟩
  have := hρ _ _ (nsmulAddMonoidHom (2 * M)).range (fun m => ρ (2 • m)) (by simpa using ρ0) ?_ (fun x y => by
    simp only [smul_add, smul_sub, par]) m (8 * N) (2 * M) ⟨m, rfl⟩ ((Nat.gcd_dvd_right _ _).trans (dvd_of_eq (by rw [← hM]; ring)))
  · have e := hr (2 • (8 * N) • m) β
    have N1 : (N : ℝ) ≠ 0 := by exact_mod_cast N0
    have k : ∀ m : Fin (g + g) → ℤ, rr M (2 • (8 * N) • m) = rr N m := fun m => by
      funext i; simp only [rr, Pi.smul_apply, ← hM]; simp only [nsmul_eq_mul]; push_cast; field_simp; ring
    rw [show r _ = 1 from congrArg Units.val this, mulVec_smul, mulVec_smul, k, k] at e
    rw [map_mul, e]; field_simp
  · rintro x _ ⟨l, rfl⟩
    refine Units.ext ?_
    have e := sh (2 • x) l
    have k : ∀ (z : ℂ) (x l : Fin (g + g) → ℤ), z ^ IntegralBilinearForm (2 • x) l = (z ^ IntegralBilinearForm x l) ^ 2 := fun z x l => by
      rw [← zpow_natCast, ← _root_.zpow_mul, IntegralBilinearForm, smul_dotProduct, nsmul_eq_mul, mul_comm, IntegralBilinearForm]
    rw [mulVec_smul, k, k, four, mul_comm] at e
    have := mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ (zpow_ne_zero _ z0))) e
    simp only [ρ, Units.val_mk0, nsmulAddMonoidHom_apply, smul_add, smul_smul, ← mul_assoc]
    exact this

end MumfordTateTateForms.LG.LevelRing
