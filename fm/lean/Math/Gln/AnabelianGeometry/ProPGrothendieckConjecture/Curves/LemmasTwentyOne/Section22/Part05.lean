import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section22.Part09

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.V
open Filter Finset
def crH {R : Type} [CommRing R] (b c d u w N : R) (X Y Γ : Fin 4 → R) : Prop := N * (2 * (b ^ 2 * c ^ 2 - 4 * c ^ 3 - 4 * b ^ 3 * d - 27 * d ^ 2 + 18 * b * c * d)) = 1 ∧ w ^ 2 = u ^ 3 + b * u ^ 2 + c * u + d ∧
  (∀ l, Y l ^ 2 = X l ^ 3 + b * X l ^ 2 + c * X l + d ∧ Γ l * (X l - u) = Y l + w ∧ Γ l ^ 2 * (X l - u) - 2 * w * Γ l = X l ^ 2 + X l * u + u ^ 2 + b * (X l + u) + c) ∧
  ∀ l m, l < m → ∃ φ ξ, Y m = -Y l - φ * (X m - X l) ∧ 3 * X l ^ 2 + 2 * b * X l + c - 2 * Y l * φ = (X l - ξ) * (X l - X m)
def crS {R : Type} [CommRing R] (X Γ : Fin 4 → R) (t : Fin 4 × Fin 4) : R := (X t.1 - X 0) * (Γ t.2 - Γ 0) - (X t.2 - X 0) * (Γ t.1 - Γ 0)
theorem false_of_curve_relations_sums_zero {L : Type} [Field L] {b c d u w N : L} {X Y Γ : Fin 4 → L} (h : crH b c d u w N X Y Γ) (s : ∀ t, crS X Γ t = 0) : False := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have t0 : (2 : L) ≠ 0 := fun e => by simp [e] at h1
  have db : ∀ x, x ^ 3 + b * x ^ 2 + c * x + d = 0 → 3 * x ^ 2 + 2 * b * x + c ≠ 0 := fun x e e' => by
    obtain rfl : d = -(x ^ 3 + b * x ^ 2 + c * x) := by linear_combination e
    obtain rfl : c = -(3 * x ^ 2 + 2 * b * x) := by linear_combination e'
    exact zero_ne_one (α := L) (by linear_combination h1)
  have ne : ∀ l m, l < m → X l = X m → Γ l ≠ Γ m := fun l m o e e' => by
    obtain ⟨φ, ξ, a, a'⟩ := h4 l m o
    have k := (h3 m).2.1
    rw [← e] at a a' k
    have y : Y l = 0 := mul_left_cancel₀ t0 (by linear_combination a + k - (h3 l).2.1 + (X l - u) * e')
    exact db (X l) (by linear_combination Y l * y - (h3 l).1) (by linear_combination a' + 2 * φ * y)
  have inj : ∀ l m, X l = X m → Γ l = Γ m → l = m := fun l m e e' => le_antisymm (not_lt.1 fun o => ne m l o e.symm e'.symm) (not_lt.1 fun o => ne l m o e e')
  by_cases e : X 0 = X 1
  · have x : ∀ n, X n = X 0 := fun n => mul_left_cancel₀ (sub_ne_zero.2 (ne 0 1 (by decide) e)) (by have := s (1, n); simp only [crS] at this; linear_combination this + (Γ n - Γ 0) * e)
    have := Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (f := Γ) (v := ![-(X 0 ^ 2 + X 0 * u + u ^ 2 + b * (X 0 + u) + c), -(2 * w), X 0 - u, 0]) (fun l m => inj l m ((x l).trans (x m).symm)) fun j => by
      have := (h3 j).2.2
      rw [x j] at this
      rw [Fin.sum_univ_four]
      change -(X 0 ^ 2 + X 0 * u + u ^ 2 + b * (X 0 + u) + c) * Γ j ^ 0 + -(2 * w) * Γ j ^ 1 + (X 0 - u) * Γ j ^ 2 + 0 * Γ j ^ 3 = 0
      linear_combination this
    have a0 : -(X 0 ^ 2 + X 0 * u + u ^ 2 + b * (X 0 + u) + c) = 0 := congrFun this 0
    have a1 : -(2 * w) = 0 := congrFun this 1
    have a2 : X 0 - u = 0 := congrFun this 2
    have w0 : w = 0 := mul_left_cancel₀ t0 (by linear_combination -a1)
    rw [sub_eq_zero.1 a2] at a0
    exact db u (by linear_combination w * w0 - h2) (by linear_combination -a0)
  · obtain ⟨a, ha⟩ : ∃ a, a * (X 0 - X 1) = Γ 0 - Γ 1 := ⟨_, div_mul_cancel₀ _ (sub_ne_zero.2 e)⟩
    obtain ⟨μ, x⟩ : ∃ μ, ∀ n, Γ n = a * X n + μ := ⟨Γ 0 - a * X 0, fun n => mul_left_cancel₀ (sub_ne_zero.2 e) (by have := s (1, n); simp only [crS] at this; linear_combination -this - (X n - X 0) * ha)⟩
    have := Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (f := X) (v := ![-(μ ^ 2 * u + 2 * w * μ + u ^ 2 + b * u + c), μ ^ 2 - 2 * a * μ * u - 2 * w * a - u - b, 2 * a * μ - a ^ 2 * u - 1, a ^ 2])
      (fun l m o => inj l m o (by rw [x, x, o])) fun j => by
      have := (h3 j).2.2
      rw [x j] at this
      rw [Fin.sum_univ_four]
      change -(μ ^ 2 * u + 2 * w * μ + u ^ 2 + b * u + c) * X j ^ 0 + (μ ^ 2 - 2 * a * μ * u - 2 * w * a - u - b) * X j ^ 1 + (2 * a * μ - a ^ 2 * u - 1) * X j ^ 2 + a ^ 2 * X j ^ 3 = 0
      linear_combination this
    have a2 : 2 * a * μ - a ^ 2 * u - 1 = 0 := congrFun this 2
    have a3 : a ^ 2 = 0 := congrFun this 3
    simp [pow_eq_zero_iff two_ne_zero |>.1 a3] at a2
theorem curve_relations_map {R L : Type} [CommRing R] [CommRing L] (ψ : R →+* L) {b c d u w N : R} {X Y Γ : Fin 4 → R} (h : crH b c d u w N X Y Γ) :
    crH (ψ b) (ψ c) (ψ d) (ψ u) (ψ w) (ψ N) (fun l => ψ (X l)) (fun l => ψ (Y l)) fun l => ψ (Γ l) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, fun l => ⟨?_, ?_, ?_⟩, fun l m o => ?_⟩
  · simpa only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one] using congrArg ψ h1
  · simpa only [map_mul, map_add, map_pow] using congrArg ψ h2
  · simpa only [map_mul, map_add, map_pow] using congrArg ψ (h3 l).1
  · simpa only [map_mul, map_add, map_sub] using congrArg ψ (h3 l).2.1
  · simpa only [map_mul, map_add, map_sub, map_pow, map_ofNat] using congrArg ψ (h3 l).2.2
  · obtain ⟨φ, ξ, a, a'⟩ := h4 l m o
    exact ⟨ψ φ, ψ ξ, by simpa only [map_mul, map_sub, map_neg] using congrArg ψ a, by simpa only [map_mul, map_add, map_sub, map_pow, map_ofNat] using congrArg ψ a'⟩
theorem exists_sum_mul_eq_one_of_curve_relations {B R T : Type} [CommRing B] [CommRing R] [Algebra B R] [Algebra.IsIntegral B R] [Fintype T] (i : Function.Injective (algebraMap B R)) {b c d u w N : R} {X Y Γ : Fin 4 → R}
    (h : crH b c d u w N X Y Γ) (S : T → B) (s : ∀ t, ∃ a, algebraMap B R (S a) = crS X Γ t) : ∃ r : T → B, ∑ t, r t * S t = 1 := by
  refine Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.eq_top_iff_one _).1 (by_contra fun n => ?_))
  obtain ⟨P, _, l⟩ := Ideal.exists_le_maximal _ n
  obtain ⟨Q, _, rfl⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := R) P (by rw [(RingHom.injective_iff_ker_eq_bot _).1 i]; exact bot_le)
  let _ := Ideal.Quotient.field Q
  refine false_of_curve_relations_sums_zero (curve_relations_map (Ideal.Quotient.mk Q) h) fun t => ?_
  obtain ⟨a, e⟩ := s t
  have := Ideal.Quotient.eq_zero_iff_mem.2 (e ▸ l (Ideal.subset_span ⟨a, rfl⟩) : crS X Γ t ∈ Q)
  simpa only [crS, map_mul, map_sub] using this
variable {K I J : Type} [Field K]
theorem eventually_isPolynomialOfDegreeLE {A : Set K} {g : I → J → K} {a} {d : ℕ} (h : IsPolynomialOfDegreeLE₂ A g d a) : ∀ᶠ d : ℕ in atTop, IsPolynomialOfDegreeLE₂ A g d a := (eventually_ge_atTop d).mono fun _ o => h.le (Nat.cast_le.2 o)
def crB (A : Subfield K) (g : I → J → K) : Subring (J → K) where
  carrier := {a | ∀ᶠ d : ℕ in atTop, IsPolynomialOfDegreeLE₂ A.toSubring g d a}
  one_mem' := .of_forall fun d => isPolynomialOfDegreeLE_const (one_mem _) d.cast_nonneg
  zero_mem' := .of_forall fun d => isPolynomialOfDegreeLE_const (zero_mem _) d.cast_nonneg
  add_mem' a b := (Eventually.and a b).mono fun _ o => o.1.add o.2
  neg_mem' a := Eventually.mono a fun _ o => o.neg
  mul_mem' a b := let ⟨d, o⟩ := (Eventually.and a b).exists; eventually_isPolynomialOfDegreeLE (d := d + d) (Nat.cast_add (R := ℝ) d d ▸ o.1.mul o.2)
theorem weierstrass_equation_of_onCubic {f : Cubic K} {x y : K} (h : LiesOnCubicCurve f x y) : y ^ 2 = x ^ 3 + f.b * x ^ 2 + f.c * x + f.d := by simpa [Cubic.toPoly, h.1] using h.2.2
theorem ph_slope_identities_of_on_cubic {f : Cubic K} {x y u w : K} (h : LiesOnCubicCurve f x y) (h' : LiesOnCubicCurve f u w) (n : x ≠ u) : ph x y u w * (x - u) = y + w ∧ ph x y u w ^ 2 * (x - u) - 2 * w * ph x y u w = x ^ 2 + x * u + u ^ 2 + f.b * (x + u) + f.c ∧
    3 * x ^ 2 + 2 * f.b * x + f.c - 2 * y * ph x y u w = (x - u) * (x - (ph x y u w ^ 2 - x - u - f.b)) := by
  have e : ph x y u w * (x - u) = y + w := div_mul_cancel₀ _ (sub_ne_zero.2 n)
  have e' : ph x y u w ^ 2 * (x - u) - 2 * w * ph x y u w = x ^ 2 + x * u + u ^ 2 + f.b * (x + u) + f.c :=
    mul_left_cancel₀ (sub_ne_zero.2 n) (by linear_combination (ph x y u w * (x - u) + y - w) * e + weierstrass_equation_of_onCubic h - weierstrass_equation_of_onCubic h')
  exact ⟨e, e', by linear_combination 2 * ph x y u w * e - e'⟩
theorem thirdAuxiliaryStatement_holds : FourTranslatesNotCollinear := by
  intro p K _ _ f ξ η ζ c x y z E u w b g pp p2 cy fb fc fd aξ ou xu hg E' le uE ab
  have cy := fun i => (cy.2.2.2.2.2 i).2.2.2
  have t0 : (2 : K) ≠ 0 := fun e => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 ((CharP.cast_eq_zero_iff K p 2).1 (by exact_mod_cast e)))
  let G : Fin 3 → Fin 4 → ℤ → K := fun a l => g (a, l.1)
  have g0 : ∀ l i, G 0 l i = x (i + l.1) := fun l => congrFun (hg _)
  have g1 : ∀ l i, G 1 l i = y (i + l.1) := fun l => congrFun (hg _)
  have g2 : ∀ l i, G 2 l i = ph (x (i + l.1)) (y (i + l.1)) u w + b := fun l => congrFun (hg _)
  have gm : ∀ A a l, G a l ∈ crB A g := fun A a l => eventually_isPolynomialOfDegreeLE (d := 1) (Nat.cast_one (R := ℝ) ▸ isPolynomialOfDegreeLE_variable _)
  clear_value G
  have cm : ∀ a ∈ E', (fun _ => a) ∈ crB E' g := fun a m => .of_forall fun d => isPolynomialOfDegreeLE_const m d.cast_nonneg
  have sm : ∀ A (X Γ : Fin 4 → ℤ → K) t, (∀ l, X l ∈ crB A g) → (∀ l, Γ l ∈ crB A g) → crS X Γ t ∈ crB A g := fun A X Γ t a b =>
    sub_mem (mul_mem (sub_mem (a _) (a _)) (sub_mem (b _) (b _))) (mul_mem (sub_mem (a _) (a _)) (sub_mem (b _) (b _)))
  have rm : ∀ A l, G 2 l * G 0 l - G 1 l ∈ crB A g := fun A l => sub_mem (mul_mem (gm _ _ _) (gm _ _ _)) (gm _ _ _)
  have ln : ∀ l i, G 1 l i = (G 2 l i - b) * (G 0 l i - u) - w := fun l i => by rw [g0, g1, g2]; linear_combination -(ph_slope_identities_of_on_cubic (cy _).1 ou (xu _)).1
  let R := integralClosure (crB E' g) (ℤ → K)
  have ib : ∀ a ∈ crB E' g, a ∈ R := fun a m => isIntegral_algebraMap (x := (⟨a, m⟩ : crB E' g))
  have ic : ∀ A ≤ E', ∀ a, IsAlgebraic A a → (fun _ => a) ∈ R := fun A l a m =>
    m.isIntegral.map_of_comp_eq (((Pi.constRingHom ℤ K).comp A.subtype).codRestrict (crB E' g) fun c => cm c (l c.2)) (Pi.constRingHom ℤ K) rfl
  have ie := fun a m => ib _ (cm a m)
  have D0 : 2 * (f.b ^ 2 * f.c ^ 2 - 4 * f.c ^ 3 - 4 * f.b ^ 3 * f.d - 27 * f.d ^ 2 + 18 * f.b * f.c * f.d) ≠ 0 := mul_ne_zero t0 (by simpa [Cubic.discr, ou.1] using ou.2.1)
  have wR : (fun _ => w) ∈ R := by
    have := ie (w ^ 2) (by rw [weierstrass_equation_of_onCubic ou]; exact add_mem (add_mem (add_mem (pow_mem uE _) (mul_mem (le fb) (pow_mem uE _))) (mul_mem (le fc) uE)) (le fd))
    exact IsIntegral.of_pow two_pos this
  obtain ⟨r, hr⟩ := exists_sum_mul_eq_one_of_curve_relations (B := crB E' g) (R := R) (T := Fin (4 * 4)) (fun _ _ e => Subtype.ext (congrArg (fun a : R => a.1) e)) (b := ⟨_, ie _ (le fb)⟩) (c := ⟨_, ie _ (le fc)⟩) (d := ⟨_, ie _ (le fd)⟩) (u := ⟨_, ie _ uE⟩) (w := ⟨_, wR⟩)
    (N := ⟨_, ie (2 * (f.b ^ 2 * f.c ^ 2 - 4 * f.c ^ 3 - 4 * f.b ^ 3 * f.d - 27 * f.d ^ 2 + 18 * f.b * f.c * f.d))⁻¹ (le (by
      apply_rules (maxDepth := 40) [inv_mem, mul_mem, add_mem, sub_mem, pow_mem, ofNat_mem]))⟩)
    (X := fun l => ⟨_, ib _ (gm _ 0 l)⟩) (Y := fun l => ⟨_, ib _ (gm _ 1 l)⟩) (Γ := fun l => ⟨_, sub_mem (ib _ (gm _ 2 l)) (ic _ le_rfl _ ab)⟩)
    ⟨Subtype.ext (funext fun _ => inv_mul_cancel₀ D0), Subtype.ext (funext fun _ => weierstrass_equation_of_onCubic ou), fun l => by
      refine ⟨Subtype.ext (funext fun i => ?_), Subtype.ext (funext fun i => ?_), Subtype.ext (funext fun i => ?_)⟩
      · change G 1 l i ^ 2 = G 0 l i ^ 3 + f.b * G 0 l i ^ 2 + f.c * G 0 l i + f.d
        rw [g0, g1, weierstrass_equation_of_onCubic (cy _).1]
      · exact sub_eq_iff_eq_add.1 (ln l i).symm
      · change (G 2 l i - b) ^ 2 * (G 0 l i - u) - 2 * w * (G 2 l i - b) = G 0 l i ^ 2 + G 0 l i * u + u ^ 2 + f.b * (G 0 l i + u) + f.c
        rw [g0, g2, add_sub_cancel_right, (ph_slope_identities_of_on_cubic (cy _).1 ou (xu _)).2.1], fun l m o => by
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show l.1 ≤ m.1 from o.le)
      have k := fun i : ℤ => (cy (i + l.1)).2 j _ (by have : l.1 < m.1 := o; omega) (by have := pp.two_le; have := m.2; nlinarith) rfl
      simp only [add_assoc, ← Nat.cast_add, ← hj, ← g0, ← g1] at k
      have ξR := ic E le _ (aξ j)
      refine ⟨⟨fun i => ph (G 0 l i) (G 1 l i) (ξ j) (η j), IsIntegral.of_pow two_pos ?_⟩, ⟨_, ξR⟩, Subtype.ext (funext fun i => (k i).2.2.2.2), Subtype.ext (funext fun i => ?_)⟩
      · change _ ∈ R
        convert add_mem (add_mem (add_mem (ib _ (gm _ 0 m)) (ib _ (gm _ 0 l))) ξR) (ie _ (le fb)) using 1
        exact funext fun i => by simp only [Pi.add_apply, Pi.pow_apply, (k i).2.2.2.1]; ring
      · change 3 * G 0 l i ^ 2 + 2 * f.b * G 0 l i + f.c - 2 * G 1 l i * ph (G 0 l i) (G 1 l i) (ξ j) (η j) = (G 0 l i - ξ j) * (G 0 l i - G 0 m i)
        rw [(k i).2.2.2.1]
        exact (ph_slope_identities_of_on_cubic (by rw [g0, g1]; exact (cy _).1) (k i).1 (k i).2.1).2.2⟩
    (fun t => ⟨crS (G 0) (G 2) (finProdFinEquiv.symm t), sm _ _ _ _ (gm _ 0) (gm _ 2)⟩) fun t => ⟨finProdFinEquiv t, Subtype.ext (by
      rw [Equiv.symm_apply_apply]
      change crS (G 0) (G 2) t = crS (G 0) (fun l => G 2 l - fun _ => b) t
      simp only [crS, sub_sub_sub_cancel_right])⟩
  replace hr : ∑ t, (r t).1 * crS (G 0) (G 2) (finProdFinEquiv.symm t) = 1 := by simpa using congrArg Subtype.val hr
  have us : ∀ t, u • crS (G 0) (G 2) t ∈ crB E g := fun t => by
    convert sm E (G 0) (fun l => G 2 l * G 0 l - G 1 l) t (gm _ 0) (rm _) using 1
    exact funext fun i => by simp only [crS, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul, ln]; ring
  have bm : (fun _ => b) ∈ crB E' g := by
    convert sum_mem (t := univ) fun t _ => mul_mem (r t).2 (sm E' (fun l => G 2 l * G 0 l - G 1 l) (G 2) (finProdFinEquiv.symm t) (rm _) (gm _ 2)) using 1
    rw [← mul_one fun _ => b, ← hr, mul_sum]
    exact sum_congr rfl fun t _ => funext fun i => by simp only [crS, Pi.sub_apply, Pi.mul_apply, ln]; ring
  have wm : (fun _ => w) ∈ crB E' g := by
    convert sub_mem (mul_mem (sub_mem (gm _ 2 0) bm) (sub_mem (gm _ 0 0) (cm u uE))) (gm _ 1 0) using 1
    exact funext fun i => by simp only [Pi.sub_apply, Pi.mul_apply, ln]; ring
  obtain ⟨d, h1, h2⟩ := ((eventually_all.2 fun t => Eventually.and (sm E _ _ (finProdFinEquiv.symm t) (gm _ 0) (gm _ 2)) (Eventually.and (us (finProdFinEquiv.symm t)) (r t).2)).and (Eventually.and wm bm)).exists
  exact ⟨_, d, _, _, h1, hr, h2⟩
end ProPGrothendieck.CurveTowers.U.V
namespace ProPGrothendieck.CurveTowers.U
theorem thirdAuxiliaryStatement_holds : V.FourTranslatesNotCollinear := V.thirdAuxiliaryStatement_holds
end ProPGrothendieck.CurveTowers.U
