import Gln.GaussianModel.AbcAndZeta.Model.Adelic.Pencil.Capacity
later_mathlib

open Finset NumberField ParabolicBundle PowerSeries
open scoped NNReal Matrix House

noncomputable section

variable {K P : Type} [Field K] [NumberField K] [Fintype P] [DecidableEq P]

structure PoleDiscs (π : P → OnePoint (𝓞 K)) (size : P → ℝ≥0) where
  numerator : P → (𝓞 K)[X,Y]
  disc : P → (𝓞 K)[X,Y] →ₐ[𝓞 K] (𝓞 K)⟦X⟧
  injective : π.Injective
  one_le_size v : 1 ≤ size v
  isHomogeneous_numerator v : (numerator v).IsHomogeneous (Fintype.card P)
  valueAt_numerator_ne_zero v : valueAt (π v) (numerator v) ≠ 0
  constantCoeff_disc_X w i : constantCoeff (disc w (.X i)) = valueAt (π w) (.X i)
  exists_sizeLE_disc w F : ∃ a, SizeLE (size w)⁻¹ (disc w F) a
  exists_sizeLE v w : ∃ χ, SizeLE (size w)⁻¹ χ (size v / size w) ∧
    disc w (numerator v) * X = disc w (∏ u, localParameter (π u)) * χ

namespace PoleDiscs

variable {π : P → OnePoint (𝓞 K)} {size : P → ℝ≥0} (Λ : PoleDiscs π size) {c : ℕ}

local notation "l" v:max => localParameter (π v)
local notation "L" v:max => ∏ w ∈ ({v}ᶜ : Finset P), localParameter (π w)
local notation "E" c:max => Fintype.card P * c

omit [DecidableEq P] in
theorem constantCoeff_disc (w F) : constantCoeff (Λ.disc w F) = valueAt (π w) F := by
  induction F using MvPolynomial.induction_on <;> simp [*, Λ.constantCoeff_disc_X]

variable (c) in
def principalPart : P × Fin c → (𝓞 K)[X,Y]
  | (v, j) => (L v) * Λ.numerator v ^ j.1 * (∏ w, l w) ^ j.rev.1

local notation "B" c:max => Matrix.mapAlgebraMap K (coeffMatrix (E c) (Λ.principalPart c))

theorem isSection_principalPart (k) : IsSection (E c) (Λ.principalPart c k) := by
  obtain ⟨v, j⟩ := k
  have product (I : Finset P) : (∏ w ∈ I, l w).IsHomogeneous #I := by
    simpa using isHomogeneous_prod_localParameter π 1 I
  have degree := calc #{v}ᶜ + Fintype.card P * j + Fintype.card P * j.rev + #{v}
    _ = Fintype.card P * (j + j.rev + 1) := by linarith [card_compl_add_card {v}]
    _ = E c := by grind
  exact ⟨_, degree, ((product _).mul ((Λ.isHomogeneous_numerator v).pow j)).mul ((product _).pow _)⟩

variable (c) in
theorem exists_inverse_coeffMatrix : ∃ A : Matrix (P × Fin c) (Fin (E c)) K, (B c) * A = 1 := by
  have exact : ∀ k : P × Fin c, ∃ G,
      Λ.principalPart c k = l k.1 ^ k.2.rev.1 * G ∧ valueAt (π k.1) G ≠ 0 := by
    refine fun (v, j) => ⟨(L v) * Λ.numerator v ^ j.1 * (L v) ^ j.rev.1, ?_, ?_⟩
    · rw [principalPart, Fintype.prod_eq_mul_prod_compl v]
      ring
    · simp [prod_eq_zero_iff, Λ.injective.eq_iff, Λ.valueAt_numerator_ne_zero]
  have higher : ∀ i k : P × Fin c, k ≠ i → k.2.1 ≤ i.2.1 →
      l i.1 ^ (i.2.rev.1 + 1) ∣ Λ.principalPart c k := by
    rintro ⟨v, i⟩ ⟨u, j⟩ ne le
    have power {n} (le : n ≤ j.rev.1) : l v ^ n ∣ (∏ w, l w) ^ j.rev.1 :=
      pow_dvd_pow_of_dvd_of_le (dvd_prod_of_mem _ (mem_univ _)) le
    obtain rfl | other := eq_or_ne v u
    ·
      exact (power (by grind)).mul_left _
    ·
      have lagrange : l v ∣ L u := dvd_prod_of_mem _ (by simpa)
      exact pow_succ' (l v) _ ▸ mul_dvd_mul (lagrange.mul_right _) (power (by grind))
  obtain ⟨J, ne⟩ : ∃ J : Matrix (P × Fin c) (Fin (E c)) (𝓞 K),
      (J * coeffMatrix (E c) (Λ.principalPart c)).det ≠ 0 :=
    ⟨_, formRows_mul_coeffMatrix _ Λ.isSection_principalPart ▸ det_jets_ne_zero exact higher⟩
  have unit : IsUnit (J.mapAlgebraMap K * B c) := by
    rw [← Matrix.map_mul, Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det]
    simpa using ne
  obtain ⟨A, inverse⟩ := unit.exists_left_inv
  use A * J.mapAlgebraMap K
  rwa [Matrix.mul_eq_one_comm_of_card_eq _ _ _ (by simp), Matrix.mul_assoc]

theorem exists_isSmallOnDisc : letI s (v) := Real.log (size v)
    ∃ b : ℕ, ∀ c w, ∃ g, IsSmallOnDisc (Λ.principalPart c)
      (fun k => Real.exp (-(k.2 + 1 / 2) * s k.1)) ((π w).map (algebraMap _ K)) (size w)⁻¹
        (b * Real.exp ((c - 1 / 2) * -s w)) g := by
  let s (v) := Real.log (size v)
  choose a lagrange_le using fun v w => Λ.exists_sizeLE_disc w (L v)
  obtain ⟨b, le_b⟩ := Finite.exists_le fun (v, w) => ⌈a v w * Real.exp ((s w - s v) / 2)⌉₊
  refine ⟨b, fun c w => ?_⟩
  let ε := Λ.disc w
  obtain ⟨t, param⟩ : X ∣ ε (l w) := X_dvd_iff.2 (by simp [ε, Λ.constantCoeff_disc])
  let V := t * ε (L w)
  have denominator : ε (∏ u, l u) = X * V := by
    rw [Fintype.prod_eq_mul_prod_compl w, map_mul, param, mul_assoc]
  choose χ χ_le quotient using (Λ.exists_sizeLE · w)
  have numerator (v) : ε (Λ.numerator v) = V * χ v :=
    mul_right_cancel₀ X_ne_zero (by linear_combination quotient v + χ v * denominator)
  have pole : constantCoeff (V * χ w) ≠ 0 := by
    simpa only [← numerator, ε, Λ.constantCoeff_disc] using Λ.valueAt_numerator_ne_zero w
  have units : constantCoeff (V ^ (c - 1) * t * ε (localUnit (π w))) ≠ 0 := by
    simp_all [V, ε, Λ.constantCoeff_disc]
  let g : P × Fin c → _ := fun (v, j) => ε (L v) * χ v ^ j.1 * X ^ j.rev.1
  have expand : ∀ k, ε (Λ.principalPart c k) = V ^ (c - 1) * g k := fun (v, j) => by
    simp only [principalPart, map_mul, map_pow, numerator, denominator,
      show c - 1 = j + j.rev by grind]
    ring
  let f := algebraMap (𝓞 K) K
  let x (i) := (ε (.X i)).map f
  have restrict (F : (𝓞 K)[X,Y]) : F.aeval x = (ε F).map f := by
    induction F using MvPolynomial.induction_on <;>
      simp [*, x, f, IsScalarTower.algebraMap_apply (𝓞 K) K K⟦X⟧]
  have forms : (localParameter ((π w).map f)).aeval x = (ε (l w)).map f ∧
      (localUnit ((π w).map f)).aeval x = (ε (localUnit (π w))).map f := by
    cases π w <;> simp [localParameter, evalLocalParameter, localUnit, x, smul_eq_C_mul]
  have pos (v) : 0 < size v := one_pos.trans_le (Λ.one_le_size v)
  refine ⟨g, inv_pos.2 (pos w), ?disc, fun (v, j) => ?_⟩
  case disc =>
    refine ⟨x, t.map f, (V ^ (c - 1)).map f, ?_, ?_, fun k => by rw [restrict, expand, map_mul]⟩
    · rw [forms.1, param, map_mul, map_X]
    · rw [forms.2, ← map_mul, ← map_mul]
      exact RingOfIntegers.coe_ne_zero_iff.2 units
  have size_eq (v) : (size v : ℝ) = Real.exp (s v) := (Real.exp_log (pos v)).symm
  refine (((lagrange_le v w).mul ((χ_le v).pow j)).mul ((sizeLE_X _).pow j.rev)).mono ?_
  calc _ = a v w * Real.exp (j * (s v - s w) + j.rev * -s w) := by
        simp only [NNReal.coe_inv, size_eq, mul_assoc, ← Real.exp_neg, ← Real.exp_sub,
          ← Real.exp_nat_mul, ← Real.exp_add]
    _ = a v w * Real.exp ((s w - s v) / 2) * Real.exp ((c - 1 / 2) * -s w) /
          Real.exp (-(j + 1 / 2) * s v) := by
        rw [mul_assoc, mul_div_assoc, ← Real.exp_add, ← Real.exp_sub,
          ← (mod_cast by grind : (j + j.rev + 1 : ℝ) = c)]
        ring_nf
    _ ≤ _ := by grw [Nat.ceil_le.1 (le_b (v, w))]

theorem sizeLE_one {r s : ℝ≥0} (one_le : 1 ≤ s) : SizeLE r (1 : (𝓞 K)⟦X⟧) (s / s) := by
  simpa [(one_pos.trans_le one_le).ne'] using sizeLE_C (1 : 𝓞 K)

theorem exists_localExpansion_eq {p q : OnePoint (𝓞 K)} {H : ℝ} (one_le : 1 ≤ H)
    (hp : ‖p.elim 0 id‖ ≤ H) (hq : ‖q.elim 0 id‖ ≤ H) : ∃ g : Matrix (Fin 2) (Fin 2) (𝓞 K),
      (∀ i j, ‖g i j‖ ≤ 2 * H) ∧ ∀ i, localExpansion q (![localParameter p, localUnit p] i) =
        .C (g i 1) + .C (g i 0) * .X := by
  set p₀ := p.elim 0 id with p_eq
  set q₀ := q.elim 0 id with q_eq
  let g := (frame p)⁻¹.1 * frame q
  refine ⟨g, fun i j => ?entries, fun i => ?expansion⟩
  case entries =>
    have entry : g i j ∈ ({0, 1, -p₀, q₀, q₀ - p₀} : Set (𝓞 K)) := by
      revert i j
      cases p <;> cases q <;>
        simp [g, p_eq, q_eq, val_frame, val_inv_frame, -Matrix.coe_units_inv, sub_eq_add_neg]
    have sub_le : ‖q₀ - p₀‖ ≤ 2 * H := by grw [norm_sub_le, hp, hq, two_mul]
    grind [norm_zero, norm_one, norm_neg]
  case expansion =>
    rw [← toMvPolynomial_inv_frame, ← MvPolynomial.bind₁_X_right (Matrix.toMvPolynomial _),
      localExpansion, expansion_bind₁]
    simp [g, expansion, Polynomial.smul_eq_C_mul]

theorem nonempty_of_injective (injective : π.Injective) {H : ℝ≥0} (H_ge : 1 ≤ H)
    (le : ∀ v, ‖(π v).elim 0 id‖ ≤ H) :
    Nonempty (PoleDiscs π fun _ => (2 * H) ^ (Fintype.card P ^ 2 + 3)) := by
  choose g g_le linear using fun v w => exists_localExpansion_eq H_ge (le v) (le w)
  let unit (v) := localUnit (π v)
  let δ (p : P × P) := g p.1 p.2 0 1
  have value (v w) : δ (v, w) = valueAt (π w) (l v) := by
    simpa using! congr(($(linear v w 0)).coeff 0).symm
  let n := ∏ p ∈ univ.offDiag, δ p
  have n_ne : n ≠ 0 :=
    prod_ne_zero_iff.2 fun (v, w) => by simpa [value, injective.eq_iff] using Ne.symm
  let disc (w) := (Polynomial.aeval (C n * X)).comp (localExpansion (π w))
  have on_disc (v w i) :
      disc w (![l v, unit v] i) = C (g v w i 1) + C (g v w i 0) * (C n * X) := by
    simp [disc, unit, linear, -map_prod]
  set G := 2 * H
  set N := Fintype.card P ^ 2
  set σ := G ^ (N + 3)
  have two_le : (2 : ℝ) ≤ G := by simpa [G]
  have one_le := one_le_two.trans two_le
  have prod_le (I : Finset (P × P)) := calc ‖∏ p ∈ I, δ p‖
    _ ≤ ∏ _ ∈ I, (G : ℝ) := by grw [I.norm_prod_le, show ∀ p, ‖δ p‖ ≤ G from fun _ => g_le ..]
    _ ≤ G ^ N := by grw [prod_const, card_le_univ, Fintype.card_prod, ← sq]
  have linear_le {c I} (c_le : ‖c‖ ≤ G) : SizeLE σ⁻¹ (C c * (C (∏ p ∈ I, δ p) * X)) 2⁻¹ :=
    ((sizeLE_C c).mul ((sizeLE_C _).mul (sizeLE_X _))).mono <|
      calc ‖c‖ * (‖∏ p ∈ I, δ p‖ * σ⁻¹)
        _ ≤ G * (G ^ N * σ⁻¹ : ℝ) := by grw [c_le, prod_le]
        _ = (G * G : ℝ)⁻¹ := by simp [σ, pow_add, field]
        _ ≤ 2⁻¹ := by grw [← two_le, ← le_mul_of_one_le_right zero_le_two one_le]
  let numerator (v) := .C n * ((L v) * unit v)
  suffices bounds : ∀ v w, ∃ χ, SizeLE σ⁻¹ χ (σ / σ) ∧
      disc w (numerator v) * X = disc w (l v * L v) * χ from ⟨{
    numerator
    disc
    injective
    one_le_size _ := one_le_pow₀ one_le
    isHomogeneous_numerator v := by
      simpa [← card_compl_add_card {v}] using
        ((isHomogeneous_prod_localParameter π 1 {v}ᶜ).mul (isHomogeneous_localUnit _)).C_mul n
    valueAt_numerator_ne_zero := by
      simp [numerator, unit, n_ne, prod_eq_zero_iff, injective.eq_iff]
    constantCoeff_disc_X v := by cases h : π v <;> simp [disc, h]
    exists_sizeLE_disc _ _ := ((sizeLE_C n).mul (sizeLE_X _)).exists_aeval _
    exists_sizeLE v w := Fintype.prod_eq_mul_prod_compl v (fun u => l u) ▸ bounds v w }⟩
  intro v w
  obtain rfl | ne := eq_or_ne v w
  ·
    exact ⟨1, sizeLE_one (one_le_pow₀ one_le), by simp [numerator, disc, unit, mul_right_comm]⟩
  let q := ∏ p ∈ univ.offDiag.erase (v, w), δ p
  let κ := -g v w 0 0
  have n_eq : C n = C (δ (v, w)) * C q := by rw [← map_mul, mul_prod_erase _ _ (by simpa)]
  have denominator := calc disc w (l v)
    _ = C (δ (v, w)) - C κ * (C n * X) := by simpa [κ] using on_disc v w 0
    _ = C (δ (v, w)) * (1 - C κ * (C q * X)) := by
        rw [n_eq]
        ring
  have slope_le : SizeLE σ⁻¹ (C κ * (C q * X)) 2⁻¹ := linear_le ((norm_neg _).trans_le (g_le ..))
  obtain ⟨u, u_le, inverse⟩ : ∃ u, SizeLE σ⁻¹ u (1 - 2⁻¹)⁻¹ ∧ (1 - C κ * (C q * X)) * u = 1 :=
    slope_le.exists_inverse (by simp) two_inv_lt_one
  have unit_le : SizeLE σ⁻¹ (disc w (unit v)) (G + 2⁻¹) :=
    (on_disc v w 1 :) ▸ ((sizeLE_C _).mono (g_le ..)).add (linear_le (g_le ..))
  let ψ := C q * (disc w (unit v) * u)
  have ψ_le : SizeLE σ⁻¹ ψ σ := ((sizeLE_C q).mul (unit_le.mul u_le)).mono <|
    calc ‖q‖ * ((G + 2⁻¹) * (1 - 2⁻¹ : ℝ)⁻¹)
      _ ≤ G ^ N * ((G + 2⁻¹) * (1 - 2⁻¹ : ℝ)⁻¹) := by grw [prod_le]
      _ ≤ G ^ N * G ^ 3 := by
          gcongr
          nlinarith [mul_self_le_mul_self zero_le_two two_le]
      _ = σ := by simp [σ, pow_add]
  have quotient := calc disc w (l v) * ψ
    _ = C (δ (v, w)) * C q * disc w (unit v) * ((1 - C κ * (C q * X)) * u) := by
        rw [denominator]
        ring
    _ = C n * disc w (unit v) := by rw [inverse, n_eq, mul_one]
  refine ⟨ψ * X, ψ_le.mul (sizeLE_X _), ?_⟩
  simp only [numerator, map_mul, MvPolynomial.algHom_C, algebraMap_eq]
  linear_combination -disc w (L v) * X * quotient

end PoleDiscs
