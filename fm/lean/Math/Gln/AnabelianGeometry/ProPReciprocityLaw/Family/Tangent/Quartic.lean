import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Blocks

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Tangent
open Matrix Finset

variable {g n N q : ℕ} {k : Type} [Field k] {ζ : k}

def rep (x : Level g n) : Fin g → ℤ := fun i => (x i).val

@[simp] theorem rep_zero : rep (0 : Level g n) = 0 := by ext; simp [rep]

@[simp] theorem toLevel_rep [NeZero n] (x : Level g n) : toLevel n (rep x) = x := by
  ext; simp [toLevel, rep]

theorem exists_rep_toLevel (n : ℕ) [NeZero n] (a : Fin g → ℤ) : ∃ m, rep (toLevel n a) = a + n • m :=
  toLevel_eq_iff.1 (toLevel_rep _)

theorem toLevel_congr {a b : Fin g → ℤ} (m : Fin g → ℤ) (h : a = b + n • m) :
    toLevel n a = toLevel n b := toLevel_eq_iff.2 ⟨m, h⟩

theorem toLevel_add_shift_eq (a : Fin g → ℤ) (η : Level g 2) :
    toLevel N a + shift N n η = toLevel N (a + n • rep η) := by
  ext; simp [toLevel, shift, rep]

theorem sum_rep_add [NeZero n] (f : (Fin g → ℤ) → k) (hf : ∀ x m, f (x + n • m) = f x)
    (y : Fin g → ℤ) : ∑ x : Level g n, f (rep x + y) = ∑ x : Level g n, f (rep x) := by
  refine Fintype.sum_equiv (Equiv.addRight (toLevel n y)) _ _ fun x => ?_
  obtain ⟨m, hm⟩ := exists_rep_toLevel n (rep x + y)
  rw [← hf _ m, ← hm, toLevel_add, toLevel_rep, Equiv.coe_addRight]

theorem sum_rep_four (f : (Fin g → ℤ) → k) :
    ∑ t : Level g 4, f (rep t) = ∑ η : Level g 2, ∑ δ : Level g 2, f (rep η + 2 • rep δ) := by
  let e : ZMod 2 × ZMod 2 ≃ ZMod 4 := .ofBijective (fun x => x.1.val + 2 * x.2.val) (by decide)
  have he : ∀ x, (x.1.val + 2 • x.2.val : ℤ) = (e x).val := by decide
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv ((Equiv.arrowProdEquivProdArrow ..).symm.trans (.piCongrRight fun _ => e))
    _ _ fun x => congrArg f (funext fun i => he (x.1 i, x.2 i))).symm

theorem zpow_dotProduct_add [NeZero n] (hζ : IsPrimitiveRoot ζ n) (β x y : Fin g → ℤ) :
    ζ ^ (β ⬝ᵥ (x + y)) = ζ ^ (β ⬝ᵥ x) * ζ ^ (β ⬝ᵥ y) := by
  rw [dotProduct_add, zpow_add₀ (hζ.ne_zero (NeZero.ne n))]

theorem zpow_dotProduct_add_nsmul [NeZero n] (hζ : IsPrimitiveRoot ζ n) (β x m : Fin g → ℤ) :
    ζ ^ (β ⬝ᵥ (x + n • m)) = ζ ^ (β ⬝ᵥ x) := by
  rw [zpow_dotProduct_add hζ, dotProduct_smul, nsmul_eq_mul, _root_.zpow_mul, hζ.zpow_eq_one,
    _root_.one_zpow, mul_one]

theorem eq_zero_of_fourier [NeZero n] (hζ : IsPrimitiveRoot ζ n) {f : Level g n → k}
    (h : ∀ β, ∑ x, ζ ^ (β ⬝ᵥ rep x) * f x = 0) (x : Level g n) : f x = 0 := by
  let ψ (x : Level g n) : Multiplicative (Fin g → ℤ) →* k :=
    ⟨⟨fun β => ζ ^ (rep x ⬝ᵥ β.toAdd), by simp⟩, fun _ _ => zpow_dotProduct_add hζ ..⟩
  have hψ : Function.Injective ψ := fun x y hxy => funext fun i => ZMod.val_injective n <|
    hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) <| by
      simpa [ψ, rep, -ZMod.natCast_val] using DFunLike.congr_fun hxy (.ofAdd (Pi.single i 1))
  refine Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom _ k).comp ψ hψ) f
    (funext fun β => ?_) x
  simpa [ψ, mul_comm, dotProduct_comm] using h β.toAdd

def finePart (ζ : k) (q : ℕ) (θ : Level g N → k) (β a : Fin g → ℤ) : k :=
  ∑ x : Level g 4, ζ ^ (β ⬝ᵥ rep x) * θ (toLevel N (a + q • rep x))

theorem finePart_add (hζ : IsPrimitiveRoot ζ 4) (hN : N = 4 * q) (θ : Level g N → k)
    (β a y : Fin g → ℤ) :
    finePart ζ q θ β (a + q • y) = ζ ^ (-(β ⬝ᵥ y)) * finePart ζ q θ β a := by
  rw [_root_.zpow_neg, eq_inv_mul_iff_mul_eq₀ (zpow_ne_zero _ (hζ.ne_zero four_ne_zero)), finePart,
    finePart, ← sum_rep_add (fun x => ζ ^ (β ⬝ᵥ x) * θ (toLevel N (a + q • x))) _ y, mul_sum]
  · refine sum_congr rfl fun x _ => ?_
    rw [add_comm (rep x), zpow_dotProduct_add hζ, mul_assoc, smul_add, add_assoc]
  · intro x m
    rw [zpow_dotProduct_add_nsmul hζ]
    congr 2
    exact toLevel_congr m (by rw [hN]; module)

theorem sum_mul_finePart {θ : Level g N → k} {w : Level g 4 → k} {p : Level g 4 → Fin g → ℤ}
    {β : Fin g → ℤ} (h : ∀ y, ∑ x, θ (toLevel N (p x + q • y)) * w x = 0) :
    ∑ x, w x * finePart ζ q θ β (p x) = 0 := by
  simp only [mul_comm (w _), finePart, sum_mul]
  rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, h, mul_zero, sum_const_zero]

theorem exists_finePart_ne_zero (hζ : IsPrimitiveRoot ζ 4) (hN : N = 4 * q) {θ : Level g N → k}
    (hθ : IsNondegenerate θ) (β a : Fin g → ℤ) :
    ∃ γ b, finePart ζ q θ (β + 2 • γ) (a + 2 • b) ≠ 0 := by
  obtain ⟨x, hx⟩ := isNondegenerate_iff.1 hθ (toLevel 2 a) (toLevel 2 β)
  obtain ⟨x, rfl⟩ := toLevel_surjective N x
  rw [classPart_apply, ite_ne_right_iff, parity_toLevel (by omega), toLevel_eq_iff] at hx
  obtain ⟨⟨b, hb⟩, hx⟩ := hx
  have hζ2 : IsPrimitiveRoot (ζ ^ 2) 2 := hζ.pow four_pos rfl
  have hζ0 := hζ.ne_zero four_ne_zero
  have hsq (x y : Fin g → ℤ) : ζ ^ (x ⬝ᵥ 2 • y) = (ζ ^ 2) ^ (x ⬝ᵥ y) := by
    rw [dotProduct_smul, nsmul_eq_mul, _root_.zpow_mul, zpow_natCast]
  by_contra! h
  refine hx (Eq.trans (sum_congr rfl fun δ _ => ?_) (eq_zero_of_fourier hζ2 (f := fun η =>
    ∑ δ : Level g 2, ζ ^ (β ⬝ᵥ (rep η + 2 • rep δ)) * θ (toLevel N (x + q • (rep η + 2 • rep δ))))
    (fun γ => ?_) 0))
  · have : toLevel 2 β ⬝ᵥ δ = ((β ⬝ᵥ rep δ : ℤ) : ZMod 2) := by simp [dotProduct, toLevel, rep]
    rw [rep_zero, zero_add, hsq, hζ2.eq_neg_one_of_two_right, toLevel_add_shift_eq, smul_smul,
      show N / 2 = q * 2 by omega, charSign, this, ← zpow_natCast, ZMod.val_intCast]
    simp [neg_one_zpow_eq_ite, Int.even_iff]
  · rw [← h γ b, ← hb, finePart,
      sum_rep_four fun t => ζ ^ ((β + 2 • γ) ⬝ᵥ t) * θ (toLevel N (x + q • t))]
    simp only [mul_sum]
    refine sum_congr rfl fun η _ => sum_congr rfl fun δ _ => ?_
    rw [add_dotProduct, zpow_add₀ hζ0, smul_dotProduct, ← dotProduct_smul, hsq,
      zpow_dotProduct_add_nsmul hζ2]
    ring

def Lifts (u : Level g (2 * n) → k) (X : Level g n → k) (X' : Level g (2 * n) → k) : Prop :=
  ∀ a b, X (toLevel n a) * X (toLevel n b) = productSum n X' u a b

variable (u : Level g (2 * n) → k) (u' : Level g (2 * (2 * n)) → k)
  (Y : Level g (2 * n) → Level g (2 * n) → k)

def quartic (a b c d : Fin g → ℤ) : k :=
  ∑ ε, ∑ η, Y (toLevel _ (a + b) + shift _ n η) (toLevel _ (c + d) + shift _ n ε) *
    (u (toLevel _ (a - b) + shift _ n η) * u (toLevel _ (c - d) + shift _ n ε))

def cubic (s b c : Fin g → ℤ) : k :=
  ∑ ε, Y (toLevel _ (s - c) + shift _ n ε) (toLevel _ c + shift _ n ε) *
    u' (toLevel _ (s - 2 • b) + shift _ (2 * n) ε)

theorem quartic_mul (v w : Level g (2 * n) → k) (a b c d : Fin g → ℤ) :
    quartic u (fun s t => v s * w t) a b c d = productSum n v u a b * productSum n w u c d := by
  simp only [quartic, productSum, sum_mul, mul_sum, mul_mul_mul_comm (v _) (w _)]

theorem quartic_add (Z : Level g (2 * n) → Level g (2 * n) → k) (a b c d : Fin g → ℤ) :
    quartic u (fun s t => Y s t + Z s t) a b c d = quartic u Y a b c d + quartic u Z a b c d := by
  simp only [quartic, add_mul, sum_add_distrib]

variable {u u'}

theorem quartic_eq (hu : Lifts u' u u') (s b c e : Fin g → ℤ) :
    quartic u Y (s - b - c + e) (b - e) (c - e) e = ∑ t : Level g 4,
      cubic u' Y (s + n • rep t) b c * u' (toLevel _ (s - 2 • (b + c) + n • rep t + 4 • e)) := by
  rw [sum_rep_four fun t => cubic u' Y (s + n • t) b c *
    u' (toLevel _ (s - 2 • (b + c) + n • t + 4 • e))]
  simp only [cubic, sum_mul]
  rw [sum_comm_cycle]
  refine sum_congr rfl fun ε _ => (Fintype.sum_equiv (Equiv.addRight ε) _ _ fun η => ?_).symm
  simp only [Equiv.coe_addRight, shift_add rfl, ← add_assoc, toLevel_add_shift_eq, hu _ _, productSum,
    mul_sum, mul_assoc]
  refine sum_congr rfl fun δ _ => ?_
  congr 2
  · exact toLevel_congr (rep δ) (by module)
  · congr 1; module
  · congr 2; module
  · congr 2; module

variable {θ : Level g n → k}

theorem exists_finePart_ne_zero_of_lifts (hζ : IsPrimitiveRoot ζ 4) (hn : 16 ∣ n)
    (hθ : IsNondegenerate θ) (hθu : Lifts u θ u) (hu : Lifts u' u u') (β s : Fin g → ℤ) :
    ∃ e, finePart ζ n u' β (s + 4 • e) ≠ 0 := by
  by_contra! h
  obtain ⟨r, hr⟩ : ∃ r, n = 4 * (4 * r) := ⟨n / 16, by omega⟩
  have key (a b c d e : Fin g → ℤ) (he : a = s + b + c - d + 4 • e) :
      ∑ x : Level g 4, θ (toLevel n (a + (4 * r) • rep x)) * θ (toLevel n (b + (4 * r) • -rep x)) *
        θ (toLevel n (c + (4 * r) • -rep x)) * θ (toLevel n (d + (4 * r) • rep x)) *
          ζ ^ (β ⬝ᵥ rep x) = 0 := by
    trans ∑ t : Level g 4, cubic u' (fun s t => u s * u t) (a + b + c + d + n • rep t) (b + d) (c + d) *
      finePart ζ n u' β (s + 4 • (e + (4 * r) • rep t))
    swap
    · simp only [h, mul_zero, sum_const_zero]
    simp only [finePart, mul_comm (ζ ^ (_ : ℤ)), mul_sum, ← mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul]
    congr 1
    rw [mul_assoc, hθu, hθu, ← quartic_mul]
    convert quartic_eq (fun s t => u s * u t) hu (a + b + c + d) (b + d) (c + d)
      (d + (4 * r) • rep x) using 1
    · congr 1 <;> module
    · refine sum_congr rfl fun t _ => ?_
      congr 3
      rw [hr, he]
      module
  obtain ⟨δ, d, hd⟩ : ∃ δ d, finePart ζ (4 * r) θ δ d ≠ 0 :=
    let ⟨_, _, h⟩ := exists_finePart_ne_zero hζ hr hθ 0 0; ⟨_, _, h⟩
  obtain ⟨α, a, ha⟩ := exists_finePart_ne_zero hζ hr hθ (β - δ) (s - d)
  obtain ⟨γ, b, hb⟩ := exists_finePart_ne_zero hζ hr hθ α a
  have hsum : ∑ x : Level g 4, ζ ^ (β ⬝ᵥ rep x) *
      finePart ζ (4 * r) θ (β - δ + 2 • α) (s - d + 2 • a + (4 * r) • rep x) *
      finePart ζ (4 * r) θ (α + 2 • γ) (a + 2 • b + (4 * r) • -rep x) *
      finePart ζ (4 * r) θ (α + 2 • γ) (a + 2 • b + (4 * r) • -rep x) *
      finePart ζ (4 * r) θ δ (d + (4 * r) • rep x) = 0 := by
    refine sum_mul_finePart fun y₄ => ?_
    simp only [← mul_assoc]
    refine sum_mul_finePart fun y₃ => ?_
    simp only [← mul_assoc]
    refine sum_mul_finePart fun y₂ => ?_
    simp only [← mul_assoc]
    refine sum_mul_finePart fun y₁ => ?_
    simp only [← mul_assoc, add_right_comm _ ((4 * r) • rep _), add_right_comm _ ((4 * r) • -rep _)]
    exact key _ _ _ _ (r • (y₁ - y₂ - y₃ + y₄) - b) (by module)
  have hcard : ((4 : ℕ) : k) ^ g ≠ 0 := pow_ne_zero _ hζ.neZero'.out
  refine mul_ne_zero hcard (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hb) hd) ?_
  rw [← hsum, show ((4 : ℕ) : k) ^ g = ∑ _x : Level g 4, 1 by simp, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  have : ζ ^ (β ⬝ᵥ rep x + -((β - δ + 2 • α) ⬝ᵥ rep x) + -((α + 2 • γ) ⬝ᵥ -rep x) +
      -((α + 2 • γ) ⬝ᵥ -rep x) + -(δ ⬝ᵥ rep x)) = 1 := by
    simp only [hζ.zpow_eq_one_iff_dvd, two_nsmul, add_dotProduct, sub_dotProduct, dotProduct_neg]
    omega
  simp only [← this, zpow_add₀ (hζ.ne_zero four_ne_zero), finePart_add hζ hr]
  ring

theorem eq_zero_of_sum_mul (hζ : IsPrimitiveRoot ζ 4) (hn : 16 ∣ n) (hθ : IsNondegenerate θ)
    (hθu : Lifts u θ u) (hu : Lifts u' u u') {f : Level g 4 → k} (s : Fin g → ℤ)
    (h : ∀ e, ∑ t, f t * u' (toLevel _ (s + n • rep t + 4 • e)) = 0) (t : Level g 4) : f t = 0 := by
  refine eq_zero_of_fourier hζ (fun β => ?_) t
  obtain ⟨e, he⟩ := exists_finePart_ne_zero_of_lifts hζ hn hθ hθu hu (-β) s
  obtain ⟨q, hq⟩ : 4 ∣ n := by omega
  have : ∑ t, f t * finePart ζ n u' (-β) (s + 4 • e + n • rep t) = 0 := sum_mul_finePart fun y => by
    refine (sum_congr rfl fun t _ => ?_).trans (h (e + q • y))
    rw [mul_comm (f t)]
    congr 3
    rw [hq]
    module
  simpa only [finePart_add hζ (show 2 * (2 * n) = 4 * n by omega), neg_dotProduct, neg_neg,
    mul_left_comm (f _), ← mul_assoc (ζ ^ (_ : ℤ)), ← sum_mul, mul_eq_zero, he, or_false] using this

variable {Y}

theorem cubic_comm {w : Level g (2 * (2 * n)) → k}
    (h : ∀ a b, Y (toLevel _ a) (toLevel _ b) = productSum (2 * n) w u' a b) (s b c : Fin g → ℤ) :
    cubic u' Y s b c = cubic u' Y s c b := by
  simp only [cubic, toLevel_add_shift_eq, h, productSum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ε _ => sum_congr rfl fun η _ => (mul_right_comm ..).trans ?_
  refine congr(w (toLevel _ $(?_)) * u' (toLevel _ $(?_)) * u' (toLevel _ $(?_))) <;> module

theorem sum_charSign_mul_correlation (χ : Level g 2) (f f' : Level g 2 → k) :
    ∑ δ, charSign χ δ * ∑ ε, f ε * f' (δ + ε) =
      (∑ ε, charSign χ ε * f ε) * ∑ δ, charSign χ δ * f' δ := by
  rw [sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ε _ => Fintype.sum_equiv (Equiv.addRight ε) _ _ fun δ => ?_
  rw [Equiv.coe_addRight, charSign_add_right]
  linear_combination -charSign χ δ * f ε * f' (δ + ε) * charSign_mul_self (R := k) χ ε

theorem block_mul_classPart (h : ∀ s b c, cubic u' Y s b c = cubic u' Y s c b) (κ χ : Level g 2)
    (s t t' : Level g (2 * (2 * n))) :
    block Y κ χ s t * classPart u' κ χ t' = block Y κ χ s t' * classPart u' κ χ t := by
  by_cases hp : parity s = κ ∧ parity t = κ ∧ parity t' = κ
  swap
  · simp only [not_and_or] at hp
    rcases hp with hp | hp | hp <;> simp [block_eq_zero, classPart_apply, hp]
  obtain ⟨hs, ht, ht'⟩ := hp
  rw [classPart_apply, classPart_apply, ite_eq_left ht, ite_eq_left ht',
    Nat.mul_div_cancel_left _ two_pos]
  obtain ⟨s, rfl⟩ := toLevel_surjective _ s
  rw [parity_toLevel (dvd_mul_right ..)] at hs
  subst hs
  have half (t : Level g (2 * (2 * n))) (ht : parity t = toLevel 2 s) :
      ∃ c, t = toLevel _ (s - 2 • c) := by
    obtain ⟨t, rfl⟩ := toLevel_surjective _ t
    rw [parity_toLevel (dvd_mul_right ..), toLevel_eq_iff] at ht
    obtain ⟨c, rfl⟩ := ht
    exact ⟨-c, by congr 1; module⟩
  obtain ⟨c, rfl⟩ := half t ht
  obtain ⟨b, rfl⟩ := half t' ht'
  have hblock (c) := block_toLevel χ Y (s - c) c
  simp only [sub_add_cancel, sub_sub, ← two_nsmul, Nat.mul_div_cancel_left _ two_pos] at hblock
  rw [hblock, hblock, ← sum_charSign_mul_correlation, mul_comm (∑ _, _), ← sum_charSign_mul_correlation]
  refine sum_congr rfl fun δ _ => congrArg _ ?_
  have e₁ : toLevel (2 * (2 * n)) (s - 2 • (b - n • rep δ)) =
      toLevel _ (s - 2 • b) + shift _ (2 * n) δ := by rw [toLevel_add_shift_eq]; congr 1; module
  have e₂ : toLevel (2 * n) (s - (b - n • rep δ)) = toLevel _ (s - b) + shift _ n δ := by
    rw [toLevel_add_shift_eq, sub_add]
  have e₃ : toLevel (2 * n) (b - n • rep δ) = toLevel _ b + shift _ n δ := by
    rw [toLevel_add_shift_eq]; exact toLevel_congr (-rep δ) (by module)
  simpa only [cubic, e₁, e₂, e₃, shift_add rfl, add_assoc, mul_comm (u' _)] using h s (b - n • rep δ) c

theorem exists_productSum_iff_quartic [IsAlgClosed k] (h2 : (2 : k) ≠ 0) (hn : 16 ∣ n)
    (hθ : IsNondegenerate θ) (hθu : Lifts u θ u) (hu : Lifts u' u u') :
    (∃ w, ∀ a b, Y (toLevel _ a) (toLevel _ b) = productSum (2 * n) w u' a b) ↔
      ∀ a b c d, quartic u Y a b c d = quartic u Y a c b d := by
  constructor
  · rintro ⟨w, hw⟩ a b c d
    have h₁ := quartic_eq Y hu (a + b + c + d) (b + d) (c + d) d
    simp only [cubic_comm hw _ (b + d), add_comm (b + d) (c + d), ← quartic_eq Y hu] at h₁
    convert h₁ using 2 <;> abel
  intro h
  have : NeZero ((4 : ℕ) : k) := ⟨by convert mul_ne_zero h2 h2; norm_num⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k 4
  have hc (s b c) : cubic u' Y s b c = cubic u' Y s c b := by
    simpa [sub_eq_zero] using eq_zero_of_sum_mul hζ hn hθ hθu hu
      (f := fun t => cubic u' Y (s + n • rep t) b c - cubic u' Y (s + n • rep t) c b)
      (s - 2 • (b + c)) (fun e => by
        simp only [sub_mul, sum_sub_distrib]
        rw [← quartic_eq Y hu, add_comm b c, ← quartic_eq Y hu, h, sub_right_comm s, sub_self]) 0
  choose t ht using isNondegenerate_iff.1 ((hθ.ascend (by omega) hθu).ascend (by omega) hu)
  obtain ⟨w, hw⟩ := exists_classPart_eq h2.isUnit
    (f := fun c χ s => block Y c χ s (t c χ) / classPart u' c χ (t c χ)) (by omega)
    (fun c χ s hs => by simp [block_eq_zero, hs]) (fun c χ η s => by
      rw [Nat.mul_div_cancel_left _ two_pos, block_add_shift (hn := dvd_mul_right ..), mul_div_assoc])
  refine ⟨w, (eq_productSum_iff (dvd_mul_right ..) h2.isUnit).2 fun c χ s t' => ?_⟩
  rw [hw, div_mul_eq_mul_div, eq_div_iff (ht c χ), block_mul_classPart hc]

end MainClauses.AnabelianReciprocity.ProP.Family.Tangent
