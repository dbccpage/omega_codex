import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.HeckeTranslates.ThetaRecurrenceStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Hecke.ThetaPoincareRecurrence₂
open Filter Matrix ProP.Family IsUltrametricDist
open ProP.Count (Mat)
open ProP.Reduction.Fock (toReal toReal_apply weyl_apply phase phase_toReal)

variable {g k N : ℕ} {ι : ℂ ≃+* ℂ_[2]} {x : Fin (g + g) → ℚ} {F G : (Fin (g + g) → ℚ) → ℂ_[2]} {δ ρ : ℝ}

theorem norm_sub_trans {a b c : ℂ_[2]} (h : ‖a - b‖ ≤ δ) (h' : ‖b - c‖ ≤ δ) : ‖a - c‖ ≤ δ :=
  sub_add_sub_cancel a b c ▸ (norm_add_le_max _ _).trans (max_le h h')

theorem norm_odd (hN : Odd N) : ‖(N : ℚ_[2])‖ = 1 :=
  Padic.norm_natCast_eq_one_iff.2 (Nat.coprime_two_left.2 hN)

theorem norm_two : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by simpa using Padic.norm_p (p := 2)

theorem norm_natCast (n : ℕ) : ‖(n : ℂ_[2])‖ = ‖(n : ℚ_[2])‖ := by
  rw [← map_natCast (algebraMap ℚ_[2] ℂ_[2]), norm_algebraMap']

theorem teichmuller_congruence_norm_sq_sub_sq {a b : ℂ_[2]} (hb : ‖b‖ ≤ 1) (h : ‖a - b‖ ≤ δ) (hδ : δ ≤ ρ) (hρ : 2⁻¹ ≤ ρ) :
    ‖a ^ 2 - b ^ 2‖ ≤ δ * ρ := by
  rw [show a ^ 2 - b ^ 2 = (a - b) * (a - b + 2 * b) by ring]
  exact norm_mul_le_of_le h <| (norm_add_le_max _ _).trans <| max_le (h.trans hδ) <|
    (norm_mul_le_of_le (((norm_natCast 2).trans norm_two).trans_le hρ) hb).trans_eq (mul_one _)

variable (ι) in
theorem norm_exp (q : ℚ) : ‖ι (Complex.exp (Real.pi * Complex.I * q))‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (mul_ne_zero two_ne_zero q.den_nz), ← norm_pow, ← map_pow,
    ← mul_rotate, Complex.exp_rat_mul_pi_mul_I_pow_two_mul_den, map_one, norm_one]

def depth (g k : ℕ) : AddSubgroup (Fin (g + g) → ℚ) where
  carrier := {x | HasDepth k x}
  zero_mem' _ := by simp
  add_mem' h h' i := by simpa using (norm_add_le_max _ _).trans (max_le (h i) (h' i))
  neg_mem' h i := by simpa using h i

def division (g N : ℕ) : AddSubgroup (Fin (g + g) → ℚ) :=
  (AddMonoidHom.mk' (fun (n : Fin (g + g) → ℤ) i => (n i / N : ℚ)) fun _ _ => by ext; simp [add_div]).range

theorem mem_division : x ∈ division g N ↔ ∃ n : Fin (g + g) → ℤ, (fun i => (n i / N : ℚ)) = x := .rfl

theorem depth_mono : Monotone (depth g) := fun _ _ h _ hx i => (hx i).trans (pow_le_pow_right₀ one_le_two h)

theorem exists_mem_depth (x : Fin (g + g) → ℚ) : ∃ k, x ∈ depth g k :=
  (eventually_all.2 fun _ => (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop _).exists

theorem division_le_mul (M : ℕ) (hN : N ≠ 0) : division g M ≤ division g (M * N) := by
  rintro _ ⟨n, rfl⟩
  exact ⟨fun i => n i * N, funext fun i => by simp [mul_div_mul_right, hN]⟩

theorem division_le_depth (hN : Odd N) (k : ℕ) : division g (N * 2 ^ k) ≤ depth g k := by
  rintro _ ⟨n, rfl⟩ i
  simpa [norm_odd hN, norm_two] using Padic.norm_int_le_one (p := 2) (n i)

theorem division_le_depth_zero (hN : Odd N) : division g N ≤ depth g 0 := by
  simpa using division_le_depth (g := g) hN 0

theorem exists_mem_division (hx : x ∈ depth g 0) : ∃ N, Odd N ∧ x ∈ division g N := by
  have h (i) : Nat.Coprime 2 (x i).den := PadicInt.norm_natCast_eq_one_iff.1 <|
    PadicInt.isUnit_iff.1 (PadicInt.isUnit_den _ (by simpa using hx i))
  have hN := Nat.coprime_two_left.1 (Nat.Coprime.prod_right (t := .univ) fun i _ => h i)
  choose a ha using fun i => Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
  refine ⟨_, hN, mem_division.2 ⟨fun i => (x i).num * a i, funext fun i => ?_⟩⟩
  rw [div_eq_iff (mod_cast hN.pos.ne'), ha i]
  simp [← mul_assoc]

theorem exists_decomposition (hx : x ∈ depth g k) :
    ∃ s ∈ division g (9 * 2 ^ k), ∃ w ∈ depth g 0, x = 3 • s + 4 • w := by
  have h (i) : ∃ a : ℤ, ‖2 ^ k * (x i : ℚ_[2]) - a‖ < ‖(4 * 2 ^ k : ℚ_[2])‖ :=
    (PadicInt.denseRange_intCast (p := 2)).exists_dist_lt ⟨2 ^ k * (x i : ℚ_[2]), by
      grw [norm_mul, hx i]; simp [norm_two]⟩ (norm_pos_iff.2 (by simp))
  choose a ha using h
  refine ⟨_, ⟨3 • a, rfl⟩, fun i => (2 ^ k * x i - a i) / (4 * 2 ^ k), fun i => ?_, funext fun i => ?_⟩
  · push_cast
    rw [norm_div, pow_zero]
    exact div_le_one_of_le₀ (ha i).le (norm_nonneg _)
  · simp
    field_simp
    ring

def IsCombination (S : AddSubgroup (Fin (g + g) → ℚ)) (L : ((Fin (g + g) → ℚ) → ℂ_[2]) → ℂ_[2]) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (c : J → ℂ_[2]) (y : J → Fin (g + g) → ℚ),
    (∀ j, ‖c j‖ ≤ 1 ∧ y j ∈ S) ∧ L = fun F => ∑ j, c j * F (y j)

variable {A S : AddSubgroup (Fin (g + g) → ℚ)} {L : ((Fin (g + g) → ℚ) → ℂ_[2]) → ℂ_[2]}

theorem IsCombination.norm_le (hL : IsCombination S L) (h : ∀ x ∈ S, ‖F x‖ ≤ δ) : ‖L F‖ ≤ δ := by
  obtain ⟨J, _, c, y, H, rfl⟩ := hL
  exact norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (h 0 S.zero_mem)) fun j _ =>
    (norm_mul_le_of_le (H j).1 (h _ (H j).2)).trans_eq (one_mul _)

theorem IsCombination.norm_sub_le (hL : IsCombination S L) (h : ∀ x ∈ S, ‖F x - G x‖ ≤ δ) :
    ‖L F - L G‖ ≤ δ := by
  have := hL.norm_le h
  obtain ⟨J, _, c, y, -, rfl⟩ := hL
  simpa [mul_sub] using this

variable (ι) in
structure IsEventualTheta (X : ℕ → Mat g ℂ) (κ : ℕ → ℂ) (F : (Fin (g + g) → ℚ) → ℂ_[2]) : Prop where
  isPeriodMatrix : ∀ j, IsPeriodMatrix (X j)
  eventually_eq : ∀ x, ∀ᶠ j in atTop, ι (κ j * theta (X j) (toReal x)) = F x

variable (ι) in
structure IsIntegralTheta (F : (Fin (g + g) → ℚ) → ℂ_[2]) : Prop where
  eventual : ∃ X κ, IsEventualTheta ι X κ F
  norm_le : ∀ x, ‖F x‖ ≤ 1

variable (g ι) in
theorem exists_representatives (hN : N ≠ 0) : ∃ r : (Fin (g + g) → ZMod N) → Fin (g + g) → ℚ,
    (∀ a, r a ∈ division g N) ∧
      ∀ x ∈ division g N, ∃ a ζ, ‖ζ‖ = 1 ∧ ∀ F, IsIntegralTheta ι F → F x = ζ * F (r a) := by
  have : NeZero N := ⟨hN⟩
  have key (x : Fin (g + g) → ℚ) (n : Fin (g + g) → ℤ) :
      ∃ ζ, ‖ζ‖ = 1 ∧ ∀ F, IsIntegralTheta ι F → F (x + Int.cast ∘ n) = ζ * F x := by
    refine ⟨_, norm_exp ι (x ⬝ᵥ riemannForm ℚ g *ᵥ (Int.cast ∘ n) -
      (∑ i, n (Fin.castAdd g i) * n (Fin.natAdd g i) : ℤ)), fun F ⟨⟨X, κ, _, h⟩, _⟩ => ?_⟩
    obtain ⟨j, h, h'⟩ := ((h x).and (h (x + Int.cast ∘ n))).exists
    rw [← h, ← h', ← map_mul, show toReal (x + Int.cast ∘ n) = toReal x + Int.cast ∘ n by
      ext; simp [toReal_apply], ProP.Reduction.theta_add_intCast, mul_left_comm]
    simp [ProP.Reduction.dotProduct_riemannForm_mulVec, toReal_apply]
  refine ⟨fun a i => ((a i).val : ℤ) / N, fun a => ⟨fun i => (a i).val, rfl⟩, ?_⟩
  rintro _ ⟨n, rfl⟩
  refine ⟨fun i => n i, (key _ fun i => n i / N).imp fun ζ h => ⟨h.1, fun F hF => .trans ?_ (h.2 F hF)⟩⟩
  refine congrArg F (funext fun i => ?_)
  simp only [ZMod.val_intCast, Int.emod_def]
  simp [sub_div, hN]

theorem exists_cubic_theta_relation (hC : CubicThetaRelation₂) (ι : ℂ ≃+* ℂ_[2]) {p q u v : Fin (g + g) → ℚ}
    (hu : 3 • u = -p - 2 • q) (hv : 3 • v = q - 4 • p) :
    ∃ (J : Type) (_ : Fintype J) (ζ : J → ℂ_[2]) (a : J → Fin (g + g) → ℚ),
      (∀ j, ‖ζ j‖ = 1) ∧ (∀ j, a j ∈ division g 9) ∧ ∀ F, IsIntegralTheta ι F →
        3 ^ g * F u ^ 2 * F v = ∑ j, ζ j * F (p + a j) ^ 2 * F (q + a j) := by
  let a (n : Fin (g + g) → Fin 3) (i) : ℚ := 2 * (n i : ℕ) / 3
  let ζ (n) (x : Fin (g + g) → ℚ) := ι (phase (riemannForm ℚ g) (toReal (a n)) (toReal x))
  have hζ (n x) : ‖ζ n x‖ = 1 := by
    simp only [ζ, phase_toReal, Forms.Siegel.e, ← norm_exp ι (a n ⬝ᵥ riemannForm ℚ g *ᵥ x)]
    push_cast
    ring_nf
  refine ⟨_, inferInstance, fun n => ζ n p ^ 2 * ζ n q, a, by simp [hζ],
    fun n => ⟨fun i => 6 * (n i : ℕ), funext fun i => by simp [a]; ring⟩, fun F ⟨⟨X, κ, hX, h⟩, _⟩ => ?_⟩
  obtain ⟨j, h₁, h₂, h₃, h₄⟩ := ((h u).and <| (h v).and <| (eventually_all.2 fun n => h (p + a n)).and <|
    eventually_all.2 fun n => h (q + a n)).exists
  have H := hC g _ ![toReal p, toReal p, toReal q] (hX j)
  apply_fun toReal at hu hv
  simp only [map_sub, map_neg, map_nsmul] at hu hv
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, cons_val] at H
  rw [show toReal p - (2 / 3 : ℝ) • (toReal p + toReal p + toReal q) = toReal u by
      linear_combination (norm := module) (-3⁻¹ : ℝ) • hu,
    show toReal q - (2 / 3 : ℝ) • (toReal p + toReal p + toReal q) = toReal v by
      linear_combination (norm := module) (-3⁻¹ : ℝ) • hv] at H
  replace H := congrArg (ι (κ j) ^ 3 * ι ·) H
  simp only [map_sum, Finset.mul_sum, weyl_apply, map_mul, map_pow, map_ofNat] at H
  simp only [← h₁, ← h₂, ← h₃, ← h₄, map_mul, map_add]
  exact .trans (by ring) (H.trans (Finset.sum_congr rfl fun n _ => by simp only [ζ, a]; ring))

theorem exists_combination (hC : CubicThetaRelation₂) (hG : IsIntegralTheta ι G) (hA : division g 9 ≤ A)
    (hS : division g 9 ≤ S) {s w : Fin (g + g) → ℚ} (hs : s ∈ S) (hs' : 2 • s ∈ A) (hw : w ∈ A)
    (hu : ∃ n ∈ division g 9, ‖G (w + 3 • n)‖ = 1) (hδ : δ ≤ ρ) (hρ : 2⁻¹ ≤ ρ) :
    ∃ L, IsCombination S L ∧ ∀ F, IsIntegralTheta ι F → (∀ x ∈ A, ‖F x - G x‖ ≤ δ) →
      ‖F (3 • s + 4 • w) - L F‖ ≤ δ * ρ := by
  obtain ⟨n, hn, hu⟩ := hu
  have hp : -(3 • w + n + 2 • s) ∈ A := neg_mem (add_mem (add_mem (nsmul_mem hw 3) (hA hn)) hs')
  have hq : s - 4 • n ∈ S := sub_mem hs (nsmul_mem (hS hn) 4)
  have huA : w + 3 • n ∈ A := add_mem hw (nsmul_mem (hA hn) 3)
  obtain ⟨J, _, ζ, a, hζ, ha, H⟩ := exists_cubic_theta_relation hC ι (p := -(3 • w + n + 2 • s)) (q := s - 4 • n)
    (u := w + 3 • n) (v := 3 • s + 4 • w) (by module) (by module)
  generalize -(3 • w + n + 2 • s) = p, s - 4 • n = q, w + 3 • n = u, 3 • s + 4 • w = v at *
  have h₃ : ‖(3 : ℂ_[2])‖ = 1 := (norm_natCast 3).trans (norm_odd (by decide))
  have hd : ‖3 ^ g * G u ^ 2‖ = 1 := by simp [h₃, hu]
  refine ⟨_, ⟨J, ‹_›, fun j => ζ j * G (p + a j) ^ 2 / (3 ^ g * G u ^ 2), fun j => q + a j,
    fun j => ⟨by simp [h₃, hu, hζ, hG.norm_le], add_mem hq (hS (ha j))⟩, rfl⟩, fun F hF h => ?_⟩
  have key {c : ℂ_[2]} (hc : ‖c‖ = 1) {x} (hx : x ∈ A) (y) :
      ‖c * F x ^ 2 * F y - c * G x ^ 2 * F y‖ ≤ δ * ρ := by
    grw [← sub_mul, ← mul_sub, norm_mul, norm_mul, hF.norm_le, hc, one_mul, mul_one]
    exact teichmuller_congruence_norm_sq_sub_sq (hG.norm_le x) (h x hx) hδ hρ
  have h₁ := key (c := 3 ^ g) (by simp [h₃]) huA v
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [sub_div' (norm_ne_zero_iff.1 (hd.trans_ne one_ne_zero)), norm_div, hd, div_one, mul_comm]
  refine norm_sub_trans ((norm_sub_rev _ _).trans_le h₁) ?_
  rw [H F hF, ← Finset.sum_sub_distrib]
  exact norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans h₁) fun j _ =>
    key (hζ j) (add_mem hp (hA (ha j))) _

theorem exists_uniform (hC : CubicThetaRelation₂) (hF : IsIntegralTheta ι F) (hG : IsIntegralTheta ι G)
    (hu : ∀ w, ∃ n ∈ division g 9, ‖G (w + 3 • n)‖ = 1) (h : ∀ x ∈ depth g 0, ‖F x - G x‖ < 1) :
    ∃ ρ, 2⁻¹ ≤ ρ ∧ ρ < 1 ∧ ∀ x ∈ depth g 0, ‖F x - G x‖ ≤ ρ := by
  have hmax {N} (hN : Odd N) : ∃ y ∈ division g N, ∀ x ∈ division g N, ‖F x - G x‖ ≤ ‖F y - G y‖ := by
    have : NeZero N := ⟨hN.pos.ne'⟩
    obtain ⟨r, hr, H⟩ := exists_representatives g ι hN.pos.ne'
    obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖F (r a) - G (r a)‖
    refine ⟨_, hr a, fun x hx => ?_⟩
    obtain ⟨b, ζ, hζ, H⟩ := H x hx
    simpa only [H F hF, H G hG, ← mul_sub, norm_mul, hζ, one_mul] using ha b
  have h₉ : Odd 9 := by decide
  obtain ⟨z, hz, Hz⟩ := hmax h₉
  refine ⟨max 2⁻¹ ‖F z - G z‖, le_max_left .., max_lt (by norm_num) (h z (division_le_depth_zero h₉ hz)),
    fun x hx => ?_⟩
  obtain ⟨N, hN, hx⟩ := exists_mem_division hx
  obtain ⟨y, hy, Hy⟩ := hmax (h₉.mul hN)
  refine (Hy x (mul_comm N 9 ▸ division_le_mul N (by simp) hx)).trans (not_lt.1 fun hlt => ?_)
  obtain ⟨hρ, hlt⟩ := max_lt_iff.1 hlt
  have h₁ := h y (division_le_depth_zero (h₉.mul hN) hy)
  obtain ⟨s, hs, w, hw, e⟩ : ∃ s ∈ division g 9, ∃ w ∈ division g (9 * N), 3 • s + 4 • w = y := by
    obtain ⟨n, rfl⟩ := hy
    obtain ⟨a, b, hab⟩ := ((Nat.coprime_two_left.2 (h₉.mul hN)).pow_left 2).isCoprime
    have hab : (a * 4 + b * (9 * N) : ℚ) = 1 := mod_cast hab
    have := hN.pos
    refine ⟨_, ⟨fun i => 3 * b * n i, rfl⟩, _, ⟨fun i => a * n i, rfl⟩, funext fun i => ?_⟩
    simp
    field_simp
    linear_combination n i * hab
  have hA := division_le_mul (g := g) 9 hN.pos.ne'
  obtain ⟨L, hL, H⟩ := exists_combination hC hG hA le_rfl hs (nsmul_mem (hA hs) 2) hw (hu w) le_rfl hρ.le
  rw [e] at H
  exact (max_lt (mul_lt_of_lt_one_right (by linarith) h₁) hlt).not_ge <|
    norm_sub_trans (le_max_of_le_left (H F hF Hy)) <| norm_sub_trans (le_max_of_le_right (hL.norm_sub_le Hz)) <|
      le_max_of_le_left ((norm_sub_rev _ _).trans_le (H G hG (by simp)))

end MainClauses.AnabelianReciprocity.ProP.Two.Hecke.ThetaPoincareRecurrence₂
